;;; primitive-inferences.scm -- the primitive inference kernel
;;;
;;; Each primitive inference takes a sequent node and zero or more extra
;;; arguments.  It either succeeds (posting new subgoal nodes and recording
;;; the inference) or returns #f (failure).
;;;
;;; Sequent assumptions are lists of <wff>; the assertion is a <wff>.
;;; Raw S-expression work is done on wff-formula extracts; results are
;;; re-wrapped with wff-child (inheriting theory from the parent wff).
;;;
;;; Formula arguments from the user (cmd-* layer) are raw S-expressions;
;;; lookups in assumptions compare against wff-formula of each entry.

;;; -----------------------------------------------------------------------
;;; Helper: get the graph from a sequent node

(define (sqn-dg sqn) (sequent-node-graph sqn))

;;; -----------------------------------------------------------------------
;;; Helper: find a wff in assumptions by raw-formula alpha-equivalence

(define (asms-find asms raw-formula)
  (let ((normalized (expand-destructuring-quantifiers raw-formula)))
    (find-first (lambda (a) (alpha-equiv? (wff-formula a) normalized)) asms)))

;;; -----------------------------------------------------------------------
;;; Helper: peel a leading chain of FORALL quantifiers (pure raw S-exprs).
;;;
;;; Returns (cons new-raw-goal list-of-newly-added-raw-bounds).
;;; For each FORALL in the chain:
;;;   - Introduces a fresh variable y for the bound variable x.
;;;   - If the substituted body is (IMPLIES (IN y A) inner), records
;;;     (IN y A) as a new bound and continues peeling inner.
;;;   - Otherwise (unbounded) just continues peeling the substituted body.
;;; Stops at the first non-FORALL head.

;;; ambient-avoids is a list of expressions whose free variables the
;;; eigenvariable y must NOT collide with -- typically the sequent's
;;; assumptions and goal.  Previously chosen y's accumulate in `added`
;;; and are also avoided so successive peels never reuse a name.
(define (peel-foralls-raw raw-goal added ambient-avoids)
  (if (and (pair? raw-goal) (eq? (car raw-goal) 'FORALL))
      (let* ((x     (quantifier-var raw-goal))
             (body  (quantifier-body raw-goal))
             ;; Keep the bound name x as the eigenvariable when that is sound,
             ;; instead of always minting x_<n>.  The only side condition for
             ;; forall-intro is that the eigenvariable not already be free in
             ;; the context -- here the assumptions/goal (ambient-avoids) or an
             ;; eigenvariable already introduced earlier in this same di
             ;; (added).  y=x is an IDENTITY substitution on body, so it can
             ;; never capture there; we therefore check x only against that
             ;; context, NOT against body (where x is of course free).  Only
             ;; when x genuinely clashes do we fall back to a fresh x_<n>.
             ;; This keeps variable names stable and predictable across di
             ;; (no gratuitous gensym drift) in the common no-conflict case.
             ;; A name that is a CONSTANT is no eigenvariable (KREPAIR, 2026-12-15):
             ;; it is renamed too.
             (avoids (append added ambient-avoids))
             (y     (if (or (constant-symbol? x)
                            (memq x (apply append (map free-vars avoids))))
                        (apply fresh-var x body raw-goal avoids)
                        x))
             (body* (subst-free x y body)))
        (if (and (pair? body*)
                 (eq? (car body*) 'IMPLIES)
                 (pair? (binary-left body*))
                 (eq? (car (binary-left body*)) 'IN)
                 (eq? (cadr (binary-left body*)) y))
            (peel-foralls-raw (binary-right body*)
                              (cons (binary-left body*) added)
                              ambient-avoids)
            (peel-foralls-raw body* added ambient-avoids)))
      (cons raw-goal added)))

;;; -----------------------------------------------------------------------
;;; DIRECT INFERENCE

(define (pi-direct-inference! sqn)
  (let* ((asms  (sequent-node-assumptions sqn))
         (goal  (sequent-node-assertion   sqn))
         (g     (wff-formula goal))
         (dg    (sqn-dg sqn)))
    (and (pair? g)
         (case (car g)

           ((AND)
            (dg-apply-rule! dg 'and-intro
              (list (make-sequent asms (wff-child goal (binary-left  g)))
                    (make-sequent asms (wff-child goal (binary-right g))))
              sqn))

           ((IMPLIES)
            (let ((p (binary-left g)) (q (binary-right g)))
              (dg-apply-rule! dg 'implies-intro
                (list (make-sequent (context-add-assumption asms (wff-child goal p))
                                    (wff-child goal q)))
                sqn)))

           ((IFF)
            (let ((p (binary-left g)) (q (binary-right g)))
              (dg-apply-rule! dg 'iff-intro
                (list (make-sequent (context-add-assumption asms (wff-child goal p))
                                    (wff-child goal q))
                      (make-sequent (context-add-assumption asms (wff-child goal q))
                                    (wff-child goal p)))
                sqn)))

           ((NOT)
            (let ((p (not-body g)))
              (dg-apply-rule! dg 'not-intro
                (list (make-sequent (context-add-assumption asms (wff-child goal p))
                                    (wff-child goal 'FALSITY)))
                sqn)))

           ((FORALL)
            ;; Eigenvariable y must avoid free vars of all asms (in addition
            ;; to the body, accumulated bounds — handled inside peel-foralls).
            (let* ((ambient   (map wff-formula asms))
                   (r         (peel-foralls-raw g '() ambient))
                   (new-g     (car r))
                   (new-bounds (cdr r))
                   (new-asms  (fold-left (lambda (acc raw-b)
                                           (context-add-assumption acc (wff-child goal raw-b)))
                                         asms
                                         new-bounds)))
              (dg-apply-rule! dg 'forall-intro
                (list (make-sequent new-asms (wff-child goal new-g)))
                sqn)))

           (else #f)))))

;;; -----------------------------------------------------------------------
;;; ANTECEDENT INFERENCE

(define (pi-antecedent-inference! sqn formula)
  ;; formula: raw S-expression identifying the assumption to decompose
  (let* ((asms  (sequent-node-assumptions sqn))
         (goal  (sequent-node-assertion   sqn))
         (dg    (sqn-dg sqn))
         (f     (asms-find asms formula)))
    (and f
         (let ((raw-f (wff-formula f)))
           (and (pair? raw-f)
                (case (car raw-f)

                  ((AND)
                   (let ((p (binary-left raw-f)) (q (binary-right raw-f)))
                     (dg-apply-rule! dg 'and-elim
                       (list (make-sequent
                              (context-add-assumption
                               (context-add-assumption
                                (context-remove-assumption asms f)
                                (wff-child f p))
                               (wff-child f q))
                              goal))
                       sqn)))

                  ((OR)
                   (let ((p (binary-left raw-f)) (q (binary-right raw-f))
                         (asms* (context-remove-assumption asms f)))
                     (dg-apply-rule! dg 'or-elim
                       (list (make-sequent (context-add-assumption asms* (wff-child f p)) goal)
                             (make-sequent (context-add-assumption asms* (wff-child f q)) goal))
                       sqn)))

                  ((NOT)
                   (let ((p (not-body raw-f)))
                     (if (context-contains? asms (wff-child f p))
                         (dg-apply-rule! dg 'not-elim '() sqn)
                         #f)))

                  ((FORSOME)
                   ;; Eigenvariable y must avoid free vars of OTHER assumptions
                   ;; and the goal -- otherwise it can collide with a name
                   ;; already in scope and let the user discharge against it.
                   (let* ((x    (quantifier-var  raw-f))
                          (body (quantifier-body raw-f))
                          (asms* (context-remove-assumption asms f))
                          (avoids (cons (wff-formula goal)
                                        (map wff-formula asms*)))
                          (y    (apply fresh-var x body avoids))
                          (inst (subst-free x y body)))
                     (dg-apply-rule! dg 'forsome-elim
                       (list (make-sequent (context-add-assumption asms* (wff-child f inst))
                                           goal))
                       sqn)))

                  ;; IFF-ELIM: from P <-> Q infer both directions.  The
                  ;; hypothesis dual of di's iff-intro on a goal.  Replaces
                  ;; the iff by (IMPLIES P Q) and (IMPLIES Q P), which lets a
                  ;; biconditional assumption (e.g. a conditional iff landed by
                  ;; `fact') be consumed by detach/backchain.  Sound: P<->Q
                  ;; entails (P=>Q) and (Q=>P).
                  ((IFF)
                   (let ((p (binary-left raw-f)) (q (binary-right raw-f)))
                     (dg-apply-rule! dg 'iff-elim
                       (list (make-sequent
                              (context-add-assumption
                               (context-add-assumption
                                (context-remove-assumption asms f)
                                (wff-child f (list 'IMPLIES p q)))
                               (wff-child f (list 'IMPLIES q p)))
                              goal))
                       sqn)))

                  (else #f)))))))

;;; -----------------------------------------------------------------------
;;; WEAKENING

(define (pi-weaken! sqn formula)
  ;; formula: raw S-expression
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (dg   (sqn-dg sqn))
         (f    (asms-find asms formula)))
    (if f
        (dg-apply-rule! dg 'weakening
          (list (make-sequent (context-remove-assumption asms f) goal))
          sqn)
        #f)))

;;; -----------------------------------------------------------------------
;;; CUT (lemma introduction)

(define (pi-cut! sqn lemma)
  ;; lemma: raw S-expression -- validate before wrapping so a malformed
  ;; lemma is rejected at the kernel boundary (was previously accepted and
  ;; would surface as confusing errors deep inside subsequent rules).
  (validate-wff! lemma)
  (let* ((asms      (sequent-node-assumptions sqn))
         (goal      (sequent-node-assertion   sqn))
         (dg        (sqn-dg sqn))
         (lemma-wff (wff-child goal lemma)))
    (dg-apply-rule! dg 'cut
      (list (make-sequent asms lemma-wff)
            (make-sequent (context-add-assumption asms lemma-wff) goal))
      sqn)))

;;; -----------------------------------------------------------------------
;;; UNIVERSAL INSTANTIATION

;;; DEFINEDNESS AUDIT (2026-09-18, measurement only, no rule changes).  LUTINS
;;; universal instantiation is  forall x. p,  t defined  |-  p[t]; VNB's
;;; forall-elim below takes the term with NO definedness obligation, so
;;; (forall a. a = a) instantiated at recip(0) closes recip(0) = recip(0)
;;; (rake batch P's finding).  Before changing the rule, COUNT: every
;;; instantiation whose term is neither syntactically defined
;;; (term-self-defined?) nor certified by a context assumption
;;; (asm-establishes-defined?) is tallied by head under *def-audit-hits*.
;;; load.scm prints the tally at the end when VNB_DEF_AUDIT is set.
(define *def-audit-hits*  (make-equal-hash-table))   ; head -> count
;;; The side sequents forall-elim OWES, newest first (a bounded list): the
;;; surface hook (interactive.scm vnb--run!) discharges exactly these and never
;;; a `(= t t)' goal a driver posted itself.
(define *pi-owed-nodes* '())
(define (pi--note-owed! nodes)
  (if (and (pair? nodes) (pair? (cdr nodes)))
      (set! *pi-owed-nodes*
            (let ((l (cons (cadr nodes) *pi-owed-nodes*)))
              (if (> (length l) 400) (list-head l 400) l))))
  nodes)
(define *def-audit-total* 0)
(define *def-audit-uncert* 0)
(define *def-audit-terms* '())
(define (def-audit-note! asms term)
  ;; Returns #t when the instantiation OWES the side sequent (= term term)
  ;; (LUTINS forall-elim, 2026-09-18): neither the syntactic test nor the
  ;; context certifies the term.  Also tallies, for VNB_DEF_AUDIT.
  (set! *def-audit-total* (+ *def-audit-total* 1))
  (if (pi--defined? asms term 0)
      #f
      (let ((k (if (pair? term) (car term) 'ATOM)))
        (set! *def-audit-uncert* (+ *def-audit-uncert* 1))
        (set! *def-audit-terms*
              (cons (cons term (map (lambda (a) (let ((f (wff-formula a)))
                                                  (if (pair? f) (car f) f)))
                                    asms))
                    *def-audit-terms*))
        (hash-table-set! *def-audit-hits* k
          (+ 1 (hash-table-ref/default *def-audit-hits* k 0)))
        #t)))


;;; FUNCTOIDS ARE OUTSIDE THE RANGE OF QUANTIFICATION (the user's decision, 2026-10-01;
;;; docs/image-axiom-inconsistency-2026-09-30.md, addendum).  An unguarded variable
;;; ranges over classes.  A functoid -- a registered functoid NAME standing bare, or a
;;; lambdoid record -- is not a class: no axiom gives `x in PHI' a truth value, and
;;; three axioms with an unguarded variable in function position (image-membership-iff,
;;; dom-membership, app-graph), read at a functoid, proved false statements, one of them
;;; FALSITY.  So forall-elim refuses such an instance here and in its checker
;;; (rule-checkers-logic.scm).  A functoid APPLIED, `(POWER X)', is a class term and is
;;; as legal as ever; so is a `vnb-lambda', which is a class of pairs.
;;; The registry is defined by structures.scm, which loads after this file and into the
;;; load's environment, not system-global-environment -- an `environment-bound?' test
;;; there says #f while the variable is in reach (the suite found it, 2026-10-01).  So the
;;; lookup is guarded by catching the unbound-variable condition, not by a test.
(define (pi--registry-ref name)
  (let ((e (call-with-current-continuation
             (lambda (k)
               (with-exception-handler (lambda (e) (k #f))
                 (lambda () (hash-table-ref/default *functoid-registry* name #f)))))))
    (if e (dg-note-read-def! name))       ; CERT-KEY-2: a definition a checker read
    e))

(define (pi--functoid-instance? t)
  (or (functoid? t)
      (and (symbol? t) (pi--registry-ref t) #t)))

(define (pi--refuse-functoid-instance! t)
  (if (pi--functoid-instance? t)
      (error "forall-elim: a functoid is outside the range of quantification; the instance must be a class term, not"
             (if (symbol? t) t 'a-lambdoid)))
  (pi--refuse-non-object! "forall-elim" t))

;;; AN INSTANCE IS AN OBJECT TERM (FREF, 2026-10-29; findings F-1 and F-2 of
;;; meta-report/functoid-argument.tex, both reproduced as FALSITY modulo 0 on the a320cb6f
;;; band).  The 2026-10-01 refusal above tested the functoid REGISTRY only.  A bare kernel
;;; operator (POWER, DOM), a bare structure accessor (CARR), a bare predicate or defined-
;;; function head is a well-formed term to `validate-wff!' and an atom to the definedness
;;; certificate, so `app-graph' instantiated at f := POWER gave POWER(ORD) == IOTA v.
;;; [ORD, v] in POWER, and tuple-members-are-sets with burali-forti gave FALSITY; the same
;;; at a forsome-intro witness, then at the eigenvariable.  An unguarded variable ranges
;;; over CLASSES; the head-only symbols name no class.
;;;
;;; THE RULE.  A term t is an OBJECT TERM when no symbol of t that stands OUTSIDE head
;;; position is HEAD-ONLY, and no lambdoid record stands outside head position.  Head
;;; position: the first element of an application, and the functoid of an
;;; (apply-functoid F ..).  Binder variables are not occurrences.  A symbol s is HEAD-ONLY
;;; when it is not bound where it stands, is not a class-name constant (NN ZZ ... ORD SET
;;; EMPTY-SET ...: *class-name-constants*), and
;;;   (a) s is a def-functoid name (*functoid-registry*), or
;;;   (b) s is a structure accessor (*accessor-index*), or
;;;   (c) s is any other registered constant head (*constant-registry*, any kind: kernel
;;;       operator, predicate, defined function, notation-only primitive) that the TRUSTED
;;;       BASE does not define as an object.
;;; Defined as an object: some installed statement of provenance `primitive' or
;;; `definitional' is  (= s u), (== s u), (= u s), (== u s)  or  (IN s C)  with s itself
;;; as that whole side.  This is the shape of every object-valued constant the census of
;;; the a320cb6f band found used bare (FREF-REPORT s.3): EPLUS, ETIMES, CAYLEY, CC-COORDS,
;;; CC-OF-PAIR, CC-MATRIX-REP, HOPF-QUOTIENT-MAP (a `==' with a VNB-LAMBDA or an LFT
;;; value), the def-constants PI, RR-MS, ZZ-RING, ... (an `='), CC-INF (`cc-inf-in-set').
;;; Numbers, unregistered symbols (variables, eigenvariables) and class names are objects.
;;; The checker (rule-checkers-logic.scm, chk-object-term?) decides the same relation with
;;; its own code.
(define (pi--safe-ref thunk)
  (call-with-current-continuation
    (lambda (k) (with-exception-handler (lambda (e) (k #f)) thunk))))

;;; s -> the name of the trusted statement that defines s as an object (memoised: the base
;;; only grows), or the theorem-table size at which no such statement was found.
(define *pi--object-def-memo* (make-strong-eqv-hash-table))
(after-undo! (lambda () (hash-table-clear! *pi--object-def-memo*) (pi-note-definition-change!)))

(define (pi--object-def-shape? f s)
  (and (pair? f) (= (length f) 3)
       (or (and (memq (car f) '(= ==)) (or (eq? (cadr f) s) (eq? (caddr f) s)))
           (and (eq? (car f) 'IN) (eq? (cadr f) s)))))

(define (pi--object-definition s)
  (let ((hit (hash-table-ref/default *pi--object-def-memo* s #f))
        (size (or (pi--safe-ref (lambda () (hash-table-size *theorem-table*))) 0)))
    (cond
      ((symbol? hit) hit)
      ((and (number? hit) (= hit size)) #f)
      ((not *pi-provenance-of*) #f)
      (else
       (let ((found
              (call-with-current-continuation
                (lambda (k)
                  (hash-table-walk *theorem-table*
                    (lambda (name f)
                      (if (and (pi--object-def-shape? f s)
                               (memq (*pi-provenance-of* name) '(primitive definitional)))
                          (k name))))
                  #f))))
         (hash-table-set! *pi--object-def-memo* s (or found size))
         found)))))

(define (pi--head-only-symbol? s)
  (and (symbol? s)
       (not (pi--safe-ref (lambda () (memq s *class-name-constants*))))
       (or (and (memq s *reserved-symbols*) #t)           ; a connective is no object (2026-12-15)
           (and (pi--safe-ref (lambda () (hash-table-ref/default *functoid-registry* s #f))) #t)
           (and (pi--safe-ref (lambda () (hash-table-ref/default *accessor-index* s #f))) #t)
           (and (constant-head? s)
                (not (pi--object-definition s))))))

;;; W2D patch 05 (in force since commit 71e8c663, 2026-11-13, as 05r): validate-wff! (wff.scm)
;;; refuses a head-only symbol at an argument position.  The formula being installed may
;;; name the symbol it defines (D7, 2026-11-15: *wff-head-only-exempt*, bound by install--grade!).
(set! *wff-head-only-hook* pi--head-only-symbol?)

;;; The first offending item of T (a head-only symbol, or the symbol `a-lambdoid'), or #f
;;; when T is an object term.
(define (pi--non-object-witness t)
  (define (bspec-vars b) (cond ((symbol? b) (list b))
                               ((and (pair? b) (eq? (car b) 'LIST)) (cdr b))
                               ((pair? b) b)
                               (else '())))
  (define (walk e bound)
    (cond
      ((functoid? e) 'a-lambdoid)
      ((symbol? e) (and (not (memq e bound)) (pi--head-only-symbol? e) e))
      ((not (pair? e)) #f)
      ((not (list? e)) #f)
      (else
       (let ((h (car e)))
         (cond
           ((and (memq h '(FORALL FORSOME IOTA COMP)) (= (length e) 3))
            ((if (memq h '(IOTA COMP)) walk-formula walk) (caddr e) (cons (cadr e) bound)))
           ((and (memq h '(SEP BIG-UNION VNB-LAMBDA)) (= (length e) 4))
            (or (walk (caddr e) bound)
                ((if (eq? h 'SEP) walk-formula walk)
                 (cadddr e) (append (bspec-vars (cadr e)) bound))))
           ((and (eq? h 'apply-functoid) (pair? (cdr e)))
            (or (head (cadr e) bound) (walk-all (cddr e) bound)))
           ((and (eq? h 'IF) (= (length e) 4))
            (or (walk-formula (cadr e) bound) (walk-all (cddr e) bound)))
           (else (or (head h bound) (walk-all (cdr e) bound))))))))
  ;; a formula that a term holds (the condition of IOTA, COMP, SEP, the test of IF): there
  ;; TRUTH and FALSITY are formulas, not arguments (2026-12-15)
  (define (walk-formula f bound)
    (cond ((memq f '(TRUTH FALSITY)) #f)
          ((and (pair? f) (list? f) (memq (car f) '(NOT AND OR IMPLIES IFF)))
           (let loop ((gs (cdr f)))
             (and (pair? gs) (or (walk-formula (car gs) bound) (loop (cdr gs))))))
          ((and (pair? f) (list? f) (memq (car f) '(FORALL FORSOME)) (= (length f) 3))
           (walk-formula (caddr f) (cons (cadr f) bound)))
          (else (walk f bound))))
  (define (walk-all es bound)
    (and (pair? es) (or (walk (car es) bound) (walk-all (cdr es) bound))))
  (define (head h bound)               ; a head: any symbol; a record, read through
    (cond ((symbol? h) #f)
          ((functoid? h)
           (let ((bv (map car (functoid-bindings h))))
             (or (walk-all (map cdr (functoid-bindings h)) bound)
                 (walk (functoid-body h) (append bv bound)))))
          (else (walk h bound))))
  (walk t '()))

(define (pi--object-term? t) (not (pi--non-object-witness t)))

(define (pi--refuse-non-object! tag t)
  (let ((w (pi--non-object-witness t)))
    (if w
        (error (string-append tag ": the instance must be an OBJECT term (a class); it holds, outside head position, the head-only symbol")
               w))))

(define (pi-instantiate! sqn forall-formula term)
  ;; forall-formula: raw S-expression
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (dg   (sqn-dg sqn))
         (f    (asms-find asms forall-formula)))
    (and f
         (let ((raw-f (wff-formula f)))
           (and (pair? raw-f) (eq? (car raw-f) 'FORALL)
                (let* ((x    (quantifier-var  raw-f))
                       (body (quantifier-body raw-f))
                       (inst (begin (pi--refuse-functoid-instance! term)
                                    (subst-free x term body))))
                  ;; Re-validate the substituted body: catches the case where
                  ;; `term` is malformed and would yield a junk new wff.
                  (validate-wff! inst)
                  ;; LUTINS universal instantiation (2026-09-18):  forall x. p,
                  ;; t defined  |-  p[t].  When the context does not certify the
                  ;; term, the rule OWES the side sequent (= t t); the main
                  ;; child comes first, as lambda-beta posts its obligations.
                  (pi--note-owed!
                   (dg-apply-rule! dg 'forall-elim
                     (cons (make-sequent (context-add-assumption asms (wff-child f inst)) goal)
                           (if (def-audit-note! asms term)
                               (list (make-sequent asms (wff-child goal (list '= term term))))
                               '()))
                     sqn))))))))

;;; pi-spec!: instantiate a registered theorem THM-NAME at TERMS (positionally,
;;; one per leading FORALL), landing the fully-instantiated body as an
;;; assumption.  It chains theorem-assumption + forall-elim over the LIVE wff
;;; OBJECTS it builds rather than re-finding each intermediate via asms-find/
;;; alpha-equiv?.  subst-free is capture-avoiding, so a term that mentions the
;;; theorem's own bound-variable names is handled (the binders get renamed; the
;;; terms still apply positionally).  NB: asms-find/alpha-equiv? DO handle
;;; VNB-LAMBDA-bearing formulas (tested), and (fact ...) instantiates such
;;; theorems correctly too -- this is a more direct mechanism, not a fix for a
;;; defect in the alpha-equivalence path.
(define (pi-spec! sqn thm-name terms)
  ;; Refuse a functoid instance BEFORE anything lands (2026-10-01): the loop below
  ;; refuses too, but by then `theorem-assumption' has landed the universal, and a
  ;; refused `fact' left the theorem in context (the suite's builder control found it
  ;; on the first exam band).  A refused instantiation must leave no step behind.
  (for-each pi--refuse-functoid-instance! terms)
  (let ((S (hash-table-ref/default *theorem-table* thm-name #f)))
    (and S
      (let* ((goal  (sequent-node-assertion sqn))
             (dg    (sqn-dg sqn))
             (S-wff (wff-child goal S))
             (sqn1  (car (dg-apply-rule! dg 'theorem-assumption
                          (list (make-sequent
                                 (context-add-assumption (sequent-node-assumptions sqn) S-wff)
                                 goal))
                          sqn))))
        (let loop ((cur sqn1) (uwff S-wff) (ts terms))
          (if (null? ts)
              (list cur)
              (let ((raw (wff-formula uwff)))
                (if (and (pair? raw) (eq? (car raw) 'FORALL))
                    (let* ((x     (quantifier-var  raw))
                           (body  (quantifier-body raw))
                           (inst  (begin (pi--refuse-functoid-instance! (car ts))
                                         (subst-free x (car ts) body)))
                           (child (wff-child uwff inst)))
                      (validate-wff! inst)
                      ;; the same owed side sequent as pi-instantiate! (2026-09-18)
                      (loop (car (pi--note-owed!
                                  (dg-apply-rule! dg 'forall-elim
                                   (cons (make-sequent
                                          (context-add-assumption (sequent-node-assumptions cur) child)
                                          goal)
                                         (if (def-audit-note! (sequent-node-assumptions cur) (car ts))
                                             (list (make-sequent (sequent-node-assumptions cur)
                                                                 (wff-child goal (list '= (car ts) (car ts)))))
                                             '()))
                                   cur)))
                            child (cdr ts)))
                    (error "spec: more terms than leading universals in" thm-name)))))))))

;;; -----------------------------------------------------------------------
;;; EXISTENTIAL INTRODUCTION

;;; Does proving the formula SUB prove TERM defined?  Yes when a top-level conjunct
;;; of SUB is a strict atom IN, =, <=, < with TERM outside every binder: an atom
;;; with an undefined argument is false (LUTINS), and a conjunct is proven with SUB.
(define (pi--body-certifies? sub term)
  (any (lambda (c) (pi--atom-certifies? c term 0))
       (pi--and-conjuncts sub)))

(define (pi-exists-witness! sqn term)
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (g    (wff-formula goal))
         (dg   (sqn-dg sqn)))
    (and (pair? g) (eq? (car g) 'FORSOME)
         (let* ((x    (quantifier-var  g))
                (body (quantifier-body g))
                (sub  (begin (pi--refuse-non-object! "forsome-intro" term)   ; FREF, 2026-10-29
                             (subst-free x term body))))
           (validate-wff! sub)  ; reject malformed witness terms early
           ;; LUTINS existential introduction (2026-10-08, the META session's finding, the
           ;; user's decision): p[t] |- forsome x. p needs t DEFINED.  Without it, with u a
           ;; non-denoting IOTA, NOT(u = u) is provable and `ew u' gave FORSOME y. NOT(y = y).
           ;; As forall-elim: when the context does not certify t, the rule OWES (= t t), the
           ;; main child first; the owed-leaf hook discharges what it can.
           ;; The witness is also defined when the instance itself, once proven, says so: a
           ;; top-level conjunct of SUB that is a strict atom (IN = <= <) holding TERM outside
           ;; binders (`pi--body-certifies?').
           (pi--note-owed!
            (dg-apply-rule! dg 'forsome-intro
              (cons (make-sequent asms (wff-child goal sub))
                    (if (and (memq x (free-vars body))
                             (not (pi--body-certifies? sub term))
                             (def-audit-note! asms term))
                        (list (make-sequent asms (wff-child goal (list '= term term))))
                        '()))
              sqn))))))

;;; -----------------------------------------------------------------------
;;; ASSUMPTION (axiom discharge)

(define (pi-assumption! sqn)
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (g    (wff-formula goal))
         (dg   (sqn-dg sqn)))
    (if (or (eq? g 'TRUTH)
            (context-contains? asms goal))
        (dg-apply-rule! dg 'assumption '() sqn)
        #f)))

;;; -----------------------------------------------------------------------
;;; OR INTRODUCTION

(define (pi-or-intro-left! sqn)
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (g    (wff-formula goal))
         (dg   (sqn-dg sqn)))
    (and (pair? g) (eq? (car g) 'OR)
         (dg-apply-rule! dg 'or-intro-left
           (list (make-sequent asms (wff-child goal (binary-left g))))
           sqn))))

(define (pi-or-intro-right! sqn)
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (g    (wff-formula goal))
         (dg   (sqn-dg sqn)))
    (and (pair? g) (eq? (car g) 'OR)
         (dg-apply-rule! dg 'or-intro-right
           (list (make-sequent asms (wff-child goal (binary-right g))))
           sqn))))

;;; TRUTH INTRODUCTION -- RETIRED 2026-11-18 (the user's decision 2026-11-17): pi-truth! had no
;;; caller, so its checker could never fire; `assumption''s checker already accepts a TRUTH goal.
;;; The rule tag and its checker went with it, as contraposition's did on 2026-10-08.  The META
;;; core calculus keeps its own rule CR-TRUTH-INTRO (structure-library/meta-core.scm).

;;; -----------------------------------------------------------------------
;;; BACKCHAIN

(define (pi-backchain! sqn implies-formula)
  ;; implies-formula: raw S-expression
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (g    (wff-formula goal))
         (dg   (sqn-dg sqn))
         (f    (asms-find asms implies-formula)))
    (and f
         (let ((raw-f (wff-formula f)))
           (and (pair? raw-f) (eq? (car raw-f) 'IMPLIES)
                (alpha-equiv? (binary-right raw-f) g)
                (dg-apply-rule! dg 'backchain
                  (list (make-sequent asms (wff-child f (binary-left raw-f))))
                  sqn))))))

;;; -----------------------------------------------------------------------
;;; DETACH  (forward modus ponens)
;;;
;;; From an in-context (IMPLIES A B) whose antecedent A is ALSO in context,
;;; add B to the context.  Sound: A and A=>B entail B, so the new assumption
;;; is derivable and adding it preserves the sequent's validity.  The forward
;;; dual of BACKCHAIN -- it grows the CONTEXT (forward) rather than the goal
;;; (backward), which is what assembling from `IS-X(s) => law' theorems needs.
(define (pi-detach! sqn implies-formula)
  ;; implies-formula: raw S-expression of the in-context implication
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (dg   (sqn-dg sqn))
         (f    (asms-find asms implies-formula)))
    (and f
         (let ((raw-f (wff-formula f)))
           (and (pair? raw-f) (eq? (car raw-f) 'IMPLIES)
                (context-contains? asms (wff-child f (binary-left raw-f)))
                (dg-apply-rule! dg 'detach
                  (list (make-sequent
                         (context-add-assumption asms (wff-child f (binary-right raw-f)))
                         goal))
                  sqn))))))

;;; CONTRAPOSITION -- RETIRED 2026-10-08 (the META session's recommendation, the user's
;;; decision): pi-contraposit! had no caller, so its checker could never fire.  The rule tag
;;; and its checker went with it.

;;; -----------------------------------------------------------------------
;;; EQUALITY SUBSTITUTION  (Leibniz / indiscernibility of identicals)
;;;
;;; The substitution schema  s = t  /\  P[t]  =>  P[s]  for an arbitrary
;;; formula context P.  Realised as a primitive inference because P ranges
;;; over all contexts (it cannot be a first-order axiom).  To prove a goal
;;; P[s] when  s = t  is among the assumptions, the rule rewrites every
;;; occurrence of s to t, leaving the single subgoal P[t].
;;;
;;; Sound for VNB's partial equality: s = t already entails s = s and
;;; t = t (both defined), so substituting t for s never replaces a defined
;;; term by a possibly-undefined one.

;;; replace-term: structurally replace every occurrence of the term `old`
;;; in `expr` with `new`.  When `old` is a symbol this is the
;;; capture-avoiding free-variable substitution subst-free.  For a compound
;;; `old`, a capture guard skips any binder whose bound variable is free in
;;; `old` or `new` (such a subtree cannot be rewritten without renaming).

(define (replace-term old new expr)
  (if (symbol? old)
      (subst-free old new expr)
      (let* ((danger  (append (free-vars old) (free-vars new)))
             (captures? (lambda (bvars)
                          (not (null? (filter (lambda (bv) (memq bv danger))
                                              bvars))))))
        (let walk ((e expr))
          (cond
            ((alpha-equiv? e old) new)
            ((functoid? e)
             (if (captures? (map car (functoid-bindings e)))
                 e
                 (make-functoid
                  (functoid-kind e)
                  (map (lambda (b) (cons (car b) (walk (cdr b))))
                       (functoid-bindings e))
                  (walk (functoid-body e)))))
            ((not (pair? e)) e)
            (else
             (case (car e)
               ((FORALL FORSOME IOTA COMP)
                (if (memq (cadr e) danger)
                    e
                    (list (car e) (cadr e) (walk (caddr e)))))
               ((SEP BIG-UNION)
                (if (memq (cadr e) danger)
                    e
                    (list (car e) (cadr e) (walk (caddr e)) (walk (cadddr e)))))
               ((VNB-LAMBDA)
                ;; (VNB-LAMBDA bspec A body): A is outside the binder, so it is
                ;; walked even when the bound vars capture -- mirrors SEP/BIG-UNION.
                (if (captures? (vnb-lambda-bvars (cadr e)))
                    (list 'VNB-LAMBDA (cadr e) (walk (caddr e)) (cadddr e))
                    (list 'VNB-LAMBDA (cadr e) (walk (caddr e)) (walk (cadddr e)))))
               ;; NTH: no special case -- the index is walked like any other
               ;; argument, so eq-subst can rewrite a term occurring there.
               ;; See free-vars (expressions.scm).  (2026-08-04)
               ;;
               ;; The HEAD is walked too (2026-09-16).  Until then this branch
               ;; was (cons (car e) (map walk (cdr e))): a compound head --
               ;; ((VADD md) x y), an applied VNB-LAMBDA, ((f (g r)) r) -- was
               ;; never visited, so a rewrite of a term occurring only there
               ;; was a no-op, and one occurring both there and in an argument
               ;; rewrote the argument ALONE, silently.  Substituting equals
               ;; for equals in an operator term is ordinary Leibniz
               ;; substitution (subst-free already does it for variables);
               ;; the binder cases above still guard capture when the head is
               ;; itself a binder.  A symbol head is returned unchanged:
               ;; `old' is compound here, so the alpha-equiv? test above
               ;; cannot match a symbol.  Probe:
               ;; scratchpad/mx/subst-head-probe.scm (before/after logs beside it).
               (else
                (cons (walk (car e)) (map walk (cdr e)))))))))))

;; The capture guard above is only as good as this list (expressions.scm:
;; declare-binder-walker!): a binder missing from it is a binder eq-subst would
;; rewrite straight through.
(declare-binder-walker! 'replace-term
                        '(FORALL FORSOME IOTA COMP SEP BIG-UNION VNB-LAMBDA))

;;; pi-eq-subst!: eq-formula is a raw (= s t) OR (== s t).  The (quasi-)equality
;;; must appear in the assumptions in either orientation and under either head;
;;; the goal is rewritten s -> t.  Quasi-equal terms are interchangeable (a
;;; congruence: same definedness, equal where defined), so == licenses the
;;; substitution exactly as = does -- needed since the partial-op recursion/
;;; bridge facts are now stated with ==.
(define (pi-eq-subst! sqn eq-formula)
  (and (pair? eq-formula) (memq (car eq-formula) '(= ==))
       (let* ((asms (sequent-node-assumptions sqn))
              (goal (sequent-node-assertion   sqn))
              (dg   (sqn-dg sqn))
              (s    (binary-left  eq-formula))
              (t    (binary-right eq-formula)))
         (and (or (asms-find asms `(= ,s ,t))
                  (asms-find asms `(= ,t ,s))
                  (asms-find asms `(== ,s ,t))
                  (asms-find asms `(== ,t ,s)))
              (let* ((g     (wff-formula goal))
                     (new-g (replace-term s t g)))
                (and (not (alpha-equiv? new-g g))
                     (begin
                       (validate-wff! new-g)
                       (dg-apply-rule! dg 'eq-subst
                         (list (make-sequent asms (wff-child goal new-g)))
                         sqn))))))))

;;; -----------------------------------------------------------------------
;;; CONDITIONAL TERM REDUCTION  --  (IF p a b)
;;;
;;; (IF p a b) is the term equal to a when the wff p holds, b otherwise.
;;; Its defining equations are schematic in p (a wff), and VNB has no
;;; quantification over wffs, so they cannot be plain axioms.  They are
;;; kernel rules instead, each cut-shaped:
;;;
;;;   pi-if-true!  spawns p       as a subgoal; the other branch gains the
;;;                assumption (= (IF p a b) a).
;;;   pi-if-false! spawns (NOT p) as a subgoal; the other branch gains the
;;;                assumption (= (IF p a b) b).
;;;
;;; Soundness: in every model, p => IF(p,a,b) = a and (NOT p) => IF(p,a,b)
;;; = b, so once the condition is proved the equation is a valid assumption.

(define (pi--if-equation asms if-term branch)
  (if (pi--defined? asms branch 0)
      (make-= if-term branch)
      (list '== if-term branch)))

(define (pi-if-true! sqn if-term)
  ;; if-term: a raw (IF p a b).
  (or (and (pair? if-term) (eq? (car if-term) 'IF) (= (length if-term) 4))
      (error "pi-if-true!: not an IF term" if-term))
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (dg   (sqn-dg sqn))
         (p    (cadr  if-term))
         (a    (caddr if-term))
         ;; (2026-10-08, the META session's finding, the user's decision): the strict
         ;; (= (IF p a b) a) certified a as DEFINED (a term in a true = hypothesis), and at a
         ;; non-denoting a, IOTA z. (z in NN and FALSITY), iota-e then gave FALSITY.  So the
         ;; equation is STRICT only when the context already certifies a (pi--defined?), and
         ;; is the QUASI-equation (== (IF p a b) a), which asserts no denotation, otherwise.
         ;; `subst' takes == as =.
         (eqn  (pi--if-equation asms if-term a)))
    (validate-wff! p)
    (validate-wff! eqn)
    (dg-apply-rule! dg 'if-true
      (list (make-sequent asms (wff-child goal p))
            (make-sequent (context-add-assumption asms (wff-child goal eqn))
                          goal))
      sqn)))

(define (pi-if-false! sqn if-term)
  ;; if-term: a raw (IF p a b).
  (or (and (pair? if-term) (eq? (car if-term) 'IF) (= (length if-term) 4))
      (error "pi-if-false!: not an IF term" if-term))
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (dg   (sqn-dg sqn))
         (p    (cadr   if-term))
         (b    (cadddr if-term))
         (notp (make-not p))
         (eqn  (pi--if-equation asms if-term b)))  ; as in pi-if-true!
    (validate-wff! notp)
    (validate-wff! eqn)
    (dg-apply-rule! dg 'if-false
      (list (make-sequent asms (wff-child goal notp))
            (make-sequent (context-add-assumption asms (wff-child goal eqn))
                          goal))
      sqn)))

;;; -----------------------------------------------------------------------
;;; REFLEXIVITY

;;; Class constructors that are TOTAL over classes (defined on ANY arguments,
;;; set or not -- library.scm): so a tree built from them over defined args is
;;; defined.  Conservative whitelist; extend only with genuinely-total ops.
;; POWERARITY (2026-11-22, the user; META CENSUS finding): POWER is total only as the POWER SET,
;; POWER(A), with one argument.  Case folding makes the exponentiation `power' (x^n, two
;; arguments) the same symbol; x^n is partial (power-typing-nonneg: x in CC, n in NN), so the
;; total-term clause must not certify it.  A two-argument POWER is certified from the context.
;; HEADARITY (2026-11-23, the user; META THREAD finding B): a head is total only at the
;; arities its axioms are about.  The heads below are certified by this clause at exactly
;; the listed numbers of arguments; a head not listed keeps its old reading (UNION and
;; INTERSECTION n-ary, CARTESIAN and TUPLES checked by make-wff).  SQN at another arity falls
;; through to `pi--functoid-instance', which checks the arity itself.
(define *pi-total-head-arities*
  '((POWER 1) (COMPLEMENT-IN 2) (IMAGE 2) (ORD-SEGMENT 1) (INJECTION 2) (BIJECTION 2)
    (MATRIX 1) (MAKE-SET 1) (PARTIAL-FUN 1 2) (DOM 1) (RES 2) (SQN 1)
    ;; succ and succ_ORD: no other door checks their arity (make-wff, parser)
    (succ 1) (succ_ORD 1)))
(define (pi--total-head? t)
  (and (pair? t) (symbol? (car t)) (memq (car t) *total-term-heads*) (list? t)
       (let ((a (assq (car t) *pi-total-head-arities*)))
         (or (not a) (and (memv (- (length t) 1) (cdr a)) #t)))))

(define *total-term-heads*
  '(UNION INTERSECTION COMPLEMENT-IN CARTESIAN
    ;; LIST, PAIR and SINGLETON LEFT this list on 2026-10-01 (the user, notes-54): a
    ;; list is an object only when its components are SETS -- [0, SET] is as
    ;; undefined as {SET} -- so they are certified by `pi--sets-defined?' below.
    ;; 2026-09-18 (the user's policy, docs/definedness-instantiation-2026-09-18.md
    ;; section 4a): a CLASS TERM denotes whenever its arguments do.  These are
    ;; the primitive comprehension constructors; the binder forms SEP / COMP /
    ;; BIG-UNION and every functoid whose body is built from them are handled
    ;; by `term-self-defined?' below.  NOT here, and never: CHOICE, IOTA,
    ;; function application, and the IOTA-bodied constructors (MATOF and its
    ;; family) -- CHOICE([]) may or may not denote, and nothing may assume it.
    POWER IMAGE TUPLES FUN succ succ_ORD
    ORD-SEGMENT INJECTION BIJECTION MATRIX MAKE-SET PARTIAL-FUN DOM RES SQN))

;;; The registered body / parameters of a def-functoid (structures.scm's
;;; *functoid-registry* holds (params body path)), or #f.  Read at call time;
;;; the registry is defined by a later file.
;;; A found entry is noted as read (dg-note-read-def!, a no-op outside a checker
;;; run; CERT-KEY-2, 2026-10-18).
(define (pi--functoid-body name)
  (let ((e (hash-table-ref/default *functoid-registry* name #f)))
    (if e (dg-note-read-def! name))
    (and e (pair? e) (pair? (cdr e)) (cadr e))))
(define (pi--functoid-params name)
  (let ((e (hash-table-ref/default *functoid-registry* name #f)))
    (if e (dg-note-read-def! name))
    (and e (pair? e) (car e))))

;;; Is a functoid BODY, read with its parameters as variables, a class term
;;; that denotes whenever those parameters do?  Total heads, the binder forms
;;; (whose DOMAIN must be so), and nested functoids (their own body and their
;;; actual arguments), to a fixed depth.  Anything else -- IOTA, CHOICE,
;;; MATOF, an application -- is not.
(define (pi--body-shape-total? body depth)
  (cond
    ((> depth 8) #f)
    ((not (pair? body)) #t)
    ((memq (car body) '(SEP BIG-UNION VNB-LAMBDA))
     (and (= (length body) 4) (pi--binder-predicative? body)      ; NBGSEP
          (pi--body-shape-total? (caddr body) depth)))
    ;; W1 (METACORE finding 1): a COMP body is total only with a PREDICATIVE condition (NBG)
    ((eq? (car body) 'COMP)
     (and (= (length body) 3) (not (pi--comp-unconfined-binder (caddr body)))))
    ((pi--total-head? body)                                         ; POWERARITY
     (every (lambda (a) (pi--body-shape-total? a depth)) (cdr body)))
    ((and (symbol? (car body)) (pi--functoid-body (car body)))
     => (lambda (b)
          (and (every (lambda (a) (pi--body-shape-total? a depth)) (cdr body))
               (pi--body-shape-total? b (+ depth 1)))))
    (else #f)))

;;; arith-eval-term raises on some symbolic shapes ((^ 2 k): "The object #f,
;;; passed as an argument to exact?" -- found 2026-09-18 by the definedness
;;; audit); a certificate test must never raise, so guard it.
(define (pi--arith-number? t)
  (call-with-current-continuation
   (lambda (k)
     (with-exception-handler
      (lambda (e) (k #f))
      (lambda () (let ((v (arith-eval-term t))) (and v (number? v) #t)))))))

;;; Is t SYNTACTICALLY GUARANTEED defined?  SOUND: returns #t only for
;;; certainly-defined t, so closing (= t t) by reflexivity stays sound under
;;; the partial-equality reading ((= t t) IS the definedness predicate).
;;;   - an atom: a variable ranges over defined classes; a numeral/constant is
;;;     defined;
;;;   - a ground arithmetic term that arith-eval reduces to a number;
;;;   - a total class-constructor applied to defined args.
;;; A PARTIAL operation (+ * - / on non-ground args, function application
;;; f(x), IOTA, structure ops, set-builders) is NOT certified -- definedness
;;; there needs a proof (e.g. via (IN t S)), so reflexivity refuses.  This is
;;; what rejects the unsound (= (+ bongo bongo) (+ bongo bongo)).  When t is
;;; genuinely undefined or its definedness is not established, use (qrfl):
;;; (== t t) holds unconditionally.
(define (term-self-defined? t)
  (cond
    ((not (pair? t)) #t)
    ((pi--arith-number? t) #t)
    ((and (pi--total-head? t)                                       ; POWERARITY
          (every term-self-defined? (cdr t))) #t)
    ;; the binder comprehensions denote when their DOMAIN does (4a); COMP when its condition is predicative
    ((and (memq (car t) '(SEP BIG-UNION)) (= (length t) 4))
     (and (pi--binder-predicative? t) (term-self-defined? (caddr t))))     ; NBGSEP
    ;; W1 (METACORE finding 1): COMP denotes only with a PREDICATIVE condition (NBG), as SEP above
    ((eq? (car t) 'COMP)
     (and (= (length t) 3) (not (pi--comp-unconfined-binder (caddr t)))))
    ;; a def-functoid whose body is a class term of that kind, on defined args
    ((and (symbol? (car t)) (pi--functoid-body (car t)))
     => (lambda (b)
          (and (every term-self-defined? (cdr t))
               (pi--body-shape-total? b 0))))
    ;; A VNB-LAMBDA DENOTES WHENEVER ITS DOMAIN DOES (2026-08-30, the user's
    ;; call).  (VNB-LAMBDA bind-spec A body) is the set of ordered pairs
    ;; {(x, body) : x in A} -- its GRAPH -- so it is an object as soon as A is
    ;; one, and the BODY's definedness is irrelevant: where the body is
    ;; undefined the graph simply has no pair there.  A lambda whose body is
    ;; nowhere defined is the EMPTY function, which is a perfectly good object
    ;; and merely fails to be total.
    ;;
    ;; DEFINEDNESS IS NOT SETHOOD, and that is what makes this safe.  Measured:
    ;; `ORD = ORD' closes while `ORD in SET' does not -- a proper class is a
    ;; defined term that is not a set.  So a lambda over a proper-class domain
    ;; denotes a proper CLASS; it is defined, and it is still in no FUN, because
    ;; membership there goes through `lam-t', which demands `A in SET' and
    ;; pointwise typing and is untouched by this clause.  The standing
    ;; must-not-prove entry `lam x in ORD. x  is in FUN(ORD,ORD)' therefore
    ;; still refuses.
    ;;
    ;; WHY IT WAS NEEDED.  Nothing in the theory characterised VNB-LAMBDA at all
    ;; -- zero installed formulas mention it, and its whole meaning came from
    ;; the two kernel rules lam-t and lam-b.  So the only route to "this lambda
    ;; is an object" ran through membership in a FUN, i.e. through TOTALITY, and
    ;; a tuple with a lambda in it could not be shown defined even when every
    ;; component provably was.  That blocked every `law "scal(s) = <closed
    ;; tuple>"' pinning law -- which is how it surfaced: the RR normed-vector-
    ;; space witness discharged 20 of its 21 obligations and stuck on
    ;; `scal(s) = scal(s)'.  The proper fix is to say what a lambda IS; this is
    ;; the definedness half of that, and the companion graph axiom
    ;;     z in VNB-LAMBDA(x, A, body)  iff  forsome x in A. z = LIST(x, body)
    ;; is the other half and is NOT added here (it wants `declare-named-only!',
    ;; being a bare IN-characterisation that would fire on every goal).
    ;; NBGSEP (2026-10-25): only a PREDICATIVE body -- the graph of an
    ;; impredicative one is not an NBG class.
    ((and (eq? (car t) 'VNB-LAMBDA) (= (length t) 4))
     (and (pi--binder-predicative? t) (term-self-defined? (caddr t))))
    (else #f)))

;;; Does some assumption WITNESS that t is defined?  (IN t S) gives t in a
;;; class, hence defined; a strict (= t _)/(= _ t) asserts t defined too.  (A
;;; == fact does NOT -- both sides may be undefined.)  Sound basis for closing
;;; (= t t) when t is defined in context though not syntactically (e.g. a
;;; function application f(x) that an earlier step typed via fun-apply-type).
(define (asm-establishes-defined? asms t)
  (or (let loop ((as asms))
        (and (pair? as)
             (let ((f (wff-formula (car as))))
               (if (and (pair? f)
                        (or (and (eq? (car f) 'IN) (= (length f) 3)
                                 (alpha-equiv? (cadr f) t))
                            (and (eq? (car f) '=) (= (length f) 3)
                                 (or (alpha-equiv? (cadr f) t)
                                     (alpha-equiv? (caddr f) t)))))
                   #t
                   (loop (cdr as))))))
      (pi--accessor-certified? asms t)))

;;; Policy 4b (2026-09-18): a STRUCTURE HYPOTHESIS certifies its accessors.
;;; (ACC s) with `IS-X s' in the context, where ACC is a slot of the declared
;;; structure X, denotes: the predicate's defining IFF types every slot.  Also
;;; (ACC (V r)) where V is a view functoid whose body is a LIST of accessor
;;; applications: the k-th component, at the actual argument, must itself be
;;; certified (recursively, through the same two tests).
;;; Which predicate belongs to which structure is read from *declared-structures* (2026-12-16).
(define (pi--accessor-certified? asms t)
  (and (pair? t) (= (length t) 2) (symbol? (car t))
       (let ((acc (car t)) (arg (cadr t)))
         (or
          (let loop ((as asms))
            (and (pair? as)
                 (let ((f (wff-formula (car as))))
                   (or (and (pair? f) (= (length f) 2) (symbol? (car f))
                            (alpha-equiv? (cadr f) arg)
                            (let ((sd (declared-structure-shape (car f) 'predicate)))
                              (and sd (memq acc (structure-slot-names sd)) #t)))
                       (loop (cdr as))))))
          (and (pair? arg) (symbol? (car arg))
               (let ((body (pi--functoid-body (car arg)))
                     (params (pi--functoid-params (car arg)))
                     (ix (hash-table-ref/default *accessor-index* acc #f)))
                 (and body ix (pair? body) (eq? (car body) 'LIST)
                      (list? params) (= (length params) 1) (= (length (cdr arg)) 1)
                      (integer? (car ix)) (<= 1 (car ix) (length (cdr body)))
                      (let ((comp (list-ref (cdr body) (- (car ix) 1))))
                        (and (pair? comp) (= (length comp) 2) (symbol? (car comp))
                             (eq? (cadr comp) (car params))
                             ;; THE WHOLE INSTANTIATED LIST must denote (K2-END, 2026-10-22): ACC(V(r)) is
                             ;; NTH(k, [c1(r) .. cn(r)]) (the accessor macete, V's unfold), and a list denotes
                             ;; only when every entry is a set (the list doctrine of 2026-10-01), as the
                             ;; NTH-of-a-literal clause of pi--defined? reads it (R4).  The k-th entry alone
                             ;; certified CARR(V(r)) for V(p) = [CARR(p), IOTA z. FALSITY], and the strict walk
                             ;; through V's body then the description: FALSITY modulo 0.
                             (pi--sets-defined? asms (pi--functoid-instance arg) 0))))))))))


;;; ---------------------------------------------------------------------
;;; THE DEFINEDNESS CERTIFICATE, v2 (2026-09-18).  One recursive test that
;;; sees the CONTEXT at every node, per docs/definedness-instantiation-
;;; 2026-09-18.md sections 4a/4b: an atom; a ground number; a term the context
;;; types (IN t X) or equates (= t _); a total constructor on certified
;;; arguments; a comprehension whose domain is certified; NTH k of a LIST (or of
;;; a functoid whose body is one); arithmetic on number-typed arguments (the
;;; number systems are closed under + - * min max abs succ); an accessor of a
;;; structure the context has (IS-X s, or s in X, through the definitional
;;; parent chain); an applied structure OPERATION on arguments typed in its
;;; declared domain; an application of a function the context types (IN f
;;; (FUN D _)) at arguments typed in D; and a functoid whose body, at the
;;; actual arguments, is certified.  NOT certified, ever: CHOICE, IOTA, an
;;; untyped application, the IOTA-bodied constructors.
;;; `every' in this tree is 2-ary (deduction-graphs.scm); a two-list walk
(define (pi--every2 pred l1 l2)
  (or (null? l1) (null? l2)
      (and (pred (car l1) (car l2)) (pi--every2 pred (cdr l1) (cdr l2)))))
(define *pi-number-classes* '(RR ZZ NN QQ CC))
(define *pi-arith-total-heads* '(+ - * min max abs succ))   ; `^' until 2026-12-17: no statement says what it is

(define (pi--in-context? asms a X)
  (let loop ((as asms))
    (and (pair? as)
         (let ((f (wff-formula (car as))))
           (or (and (pair? f) (eq? (car f) 'IN) (= (length f) 3)
                    (alpha-equiv? (cadr f) a) (alpha-equiv? (caddr f) X))
               (loop (cdr as)))))))

(define (pi--number-typed? asms a)
  (or (pi--arith-number? a)
      (let loop ((as asms))
        (and (pair? as)
             (let ((f (wff-formula (car as))))
               (or (and (pair? f) (= (length f) 3) (eq? (car f) 'IN)
                        (memq (caddr f) *pi-number-classes*)
                        (alpha-equiv? (cadr f) a))
                   (and (pair? f) (= (length f) 2) (eq? (car f) 'POS-RR)
                        (alpha-equiv? (cadr f) a))
                   (loop (cdr as))))))))

;;; NESTED ARITHMETIC (2026-10-09, the user's decision "Yes (b) and (c) together"; META round 3).
;;; The clause above certifies an arithmetic term whose ARGUMENTS the context types in a number
;;; class; `a*a + b*b' with a, b in RR was not certified, because its arguments are products, not
;;; typed atoms.  `pi--number-class' returns the number class a term certainly lies in, or #f,
;;; recursively:  NN < ZZ < QQ < RR < CC  is a chain, every class of it is closed under  + * ,
;;; ZZ and above under  - , and
;;;   a numeral                     its class (NN, ZZ or QQ);
;;;   t typed  t in X  (X a number class), or POS-RR t       X, resp. RR;
;;;   + , *                         the join of the arguments' classes;
;;;   - (unary or binary)           the join with ZZ;
;;;   abs                           the argument's class, when that is at most RR;
;;;   min , max                     the join, only when every argument is at most RR;
;;;   succ                          NN, only for an NN argument;
;;;   x ^ n                         x's class, only for n in NN (the head `^'; see POWER);
;;;   POWER(x, n)  (parsed x ^ n)   RR for x at most RR, CC for x in CC, only for n in NN
;;;                                 (power-closed-at / power-typing-nonneg; W1P 2026-11-07).
;;; Every case returns a class the term is a MEMBER of, so the term denotes.  Nothing else
;;; (no recip, no /, no application) is a number by this test.
(define *pi-number-chain* '(NN ZZ QQ RR CC))
(define (pi--class-rank c) (let ((m (memq c *pi-number-chain*))) (and m (- 5 (length m)))))
(define (pi--class-join a b)
  (and a b (if (>= (pi--class-rank a) (pi--class-rank b)) a b)))
(define (pi--numeral-class t)
  (let ((v (call-with-current-continuation
            (lambda (k)
              (with-exception-handler (lambda (e) (k #f))
                (lambda () (arith-eval-term t)))))))
    (cond ((not (and v (exact-rational? v))) #f)
          ((and (exact-integer? v) (>= v 0)) 'NN)
          ((exact-integer? v) 'ZZ)
          (else 'QQ))))
(define (pi--typed-number-class asms a)
  (let loop ((as asms) (best #f))
    (if (null? as)
        best
        (let* ((f (wff-formula (car as)))
               (c (cond ((and (pair? f) (= (length f) 3) (eq? (car f) 'IN)
                              (memq (caddr f) *pi-number-chain*) (alpha-equiv? (cadr f) a))
                         (caddr f))
                        ((and (pair? f) (= (length f) 2) (eq? (car f) 'POS-RR)
                              (alpha-equiv? (cadr f) a))
                         'RR)
                        (else #f))))
          (loop (cdr as)
                (cond ((not c) best)
                      ((not best) c)
                      ((< (pi--class-rank c) (pi--class-rank best)) c)
                      (else best)))))))
(define (pi--number-class asms t depth)
  (or (and (not (pair? t)) (pi--numeral-class t))
      (pi--typed-number-class asms t)
      (and (pair? t) (symbol? (car t)) (< depth 12) (arith-shape-ok? t)
           (let ((cs (map (lambda (a) (pi--number-class asms a (+ depth 1))) (cdr t)))
                 (n  (length (cdr t))))
             (and (pair? cs)
                  (every (lambda (c) c) cs)
                  (case (car t)
                    ((+ *)     (and (>= n 2) (fold-left pi--class-join (car cs) (cdr cs))))
                    ((-)       (and (<= 1 n 2) (fold-left pi--class-join 'ZZ cs)))
                    ((abs)     (and (= n 1) (not (eq? (car cs) 'CC)) (car cs)))     ; rr-abs-def speaks of RR only
                    ((min max) (and (= n 2)
                                    (every (lambda (c) (<= (pi--class-rank c) 3)) cs)
                                    (pi--class-join (car cs) (cadr cs))))
                    ((succ)    (and (= n 1) (eq? (car cs) 'NN) 'NN))
                    ;; W1P (2026-11-07, the user's decision): the parser stores x ^ n as
                    ;; (POWER x n), so the `^' row above never met a parsed term.  A
                    ;; TWO-argument POWER with n in NN: RR for x at most RR (licence:
                    ;; power-closed-at, x in RR and n in NN => x ^ n in RR, proven), CC for
                    ;; x in CC (licence: power-typing-nonneg, primitive).  The one-argument
                    ;; POWER(A), the power set, is no number: n = 1 falls to #f.
                    ((POWER)   (and (= n 2) (eq? (cadr cs) 'NN)
                                    (if (eq? (car cs) 'CC) 'CC 'RR)))
                    (else #f)))))
      (and (pair? t) (pi--numeral-class t))))

;;; The shape of the structure whose predicate, or whose class, the symbol IS; or #f.  Read from the
;;; one table that declare-structure writes (structures.scm, *declared-structures*), by the exact
;;; symbol.  Until 2026-12-16 the structure was found by taking "IS-" off the name; a variable and a
;;; predicate of the user's own could have such a name.
(define (pi--structure-pred-for h) (declared-structure-shape h 'predicate))
(define (pi--structure-class-for h) (declared-structure-shape h 'class))

;;; The structure-def some hypothesis IS-X s / s in X gives for the term s.
(define (pi--structure-hyp asms s)
  (let loop ((as asms))
    (and (pair? as)
         (let ((f (wff-formula (car as))))
           (or (and (pair? f) (= (length f) 2) (symbol? (car f))
                    (alpha-equiv? (cadr f) s)
                    (pi--structure-pred-for (car f)))
               (and (pair? f) (= (length f) 3) (eq? (car f) 'IN) (symbol? (caddr f))
                    (alpha-equiv? (cadr f) s)
                    (pi--structure-class-for (caddr f)))
               (loop (cdr as)))))))

;;; The domain D of a slot, or one factor of it, read at the structure S; or #f, and then it certifies
;;; nothing.  The name of a slot means (ACC s).  Anything else must be a CLOSED class (RR, NN, ...): no
;;; free variable and no name of a slot in it.  In the declaration `s' is the structure itself, so the
;;; domain (NTH 1 s) of one structure was read here at the variable s of the user's context, another
;;; thing (2026-12-17; FALSITY followed).
(define (pi--slot-domain-term sd s d)
  (let ((slots (structure-slot-names sd)))
    (cond ((and (symbol? d) (memq d slots)) (list d s))
          ((and (every constant-symbol? (free-vars d))
                (let no-slot? ((e d))
                  (if (pair? e) (and (no-slot? (car e)) (no-slot? (cdr e))) (not (memq e slots)))))
           d)
          (else #f))))
(define (pi--in-slot-domain? asms a sd s d)
  (let ((c (pi--slot-domain-term sd s d))) (and c (pi--in-context? asms a c))))

(define (pi--functoid-instance t)
  (let ((body (pi--functoid-body (car t))) (params (pi--functoid-params (car t))))
    (and body (list? params) (= (length params) (length (cdr t)))
         (every symbol? params)
         (subst-free* (map cons params (cdr t)) body))))

(define (pi--fun-typed-app? asms f args)
  (let loop ((as asms))
    (and (pair? as)
         (let ((h (wff-formula (car as))))
           (or (and (pair? h) (eq? (car h) 'IN) (= (length h) 3)
                    (alpha-equiv? (cadr h) f)
                    (pair? (caddr h)) (eq? (car (caddr h)) 'FUN) (pair? (cdr (caddr h)))
                    (let ((D (cadr (caddr h))))
                      (cond ((= (length args) 1) (pi--in-context? asms (car args) D))
                            ((and (pair? D) (eq? (car D) 'CARTESIAN)
                                  (= (length (cdr D)) (length args)))
                             (pi--every2 (lambda (a d) (pi--in-context? asms a d)) args (cdr D)))
                            (else (pi--in-context? asms (cons 'LIST args) D)))))
               (loop (cdr as)))))))

(define (pi--class-of-tuples? X depth)
  (cond
    ((> depth 8) #f)
    ((not (pair? X)) #f)
    ((eq? (car X) 'TUPLES) #t)
    ((eq? (car X) 'MATRIX) #t)          ; primitive: TUPLES(TUPLES X) with equal rows
    ((and (eq? (car X) 'SEP) (= (length X) 4)) (pi--class-of-tuples? (caddr X) depth))
    ((and (symbol? (car X)) (pi--functoid-instance X))
     => (lambda (b) (pi--class-of-tuples? b (+ depth 1))))
    (else #f)))
(define (pi--typed-in-tuples? asms t)
  (let loop ((as asms))
    (and (pair? as)
         (let ((f (wff-formula (car as))))
           (or (and (pair? f) (eq? (car f) 'IN) (= (length f) 3)
                    (alpha-equiv? (cadr f) t)
                    (pi--class-of-tuples? (caddr f) 0))
               (loop (cdr as)))))))

;;; STRICTNESS (2026-09-18): IN, =, <=, < are strict relations and every total
;;; constructor is strict in its arguments (the manual: "undefinedness
;;; propagates through all operations"), so a term occurring OUTSIDE any binder
;;; in a true atomic hypothesis of those shapes denotes.  `f in FUN(NN, PTS s)'
;;; certifies PTS(s); `t(j) subset t(k)' does not (SUBSET is not primitive here).
(define (pi--subterm-outside-binders? t e)
  (pi--sob-walk t e 0))
;;; A DEF-FUNCTOID APPLICATION IS WALKED THROUGH ITS INSTANTIATED BODY (2026-10-13, repair R4-F,
;;; the user's decision on META-5 finding 0.1).  A functoid unfolding is schematic: F(a) == body[a]
;;; holds at every argument, denoting or not (2026-10-01), so F(a) denoting says only that body[a]
;;; denotes, and that certifies a exactly where the BODY puts its parameter outside binders.
;;; BALL(s, u, 1) in SET had certified u, whose only occurrence in BALL's body is the SEP
;;; condition; `rfl' then took u = u for a non-denoting IOTA, and `iota-e' gave FALSITY modulo 0.
;;; A registered head that does not instantiate (arity) certifies nothing below it; DEPTH bounds
;;; nested functoid bodies (8, as `pi--defined?').
(define (pi--sob-walk t e depth)
  (cond
    ((alpha-equiv? e t) #t)
    ((not (pair? e)) #f)
    ((memq (car e) '(FORALL FORSOME IOTA COMP)) #f)
    ;; IF is NOT strict (2026-10-08, the META session): IF(p, a, b) denotes when the
    ;; branch p selects does, so neither branch nor anything in p is certified by it.
    ;; IF(TRUTH, 0, u) = 0 had certified a non-denoting IOTA u, and FALSITY followed.
    ((eq? (car e) 'IF) #f)
    ((and (memq (car e) '(SEP BIG-UNION VNB-LAMBDA)) (= (length e) 4))
     (pi--sob-walk t (caddr e) depth))      ; only the DOMAIN is outside
    ((and (symbol? (car e)) (pi--registry-ref (car e)))
     (and (< depth 8)
          (let ((b (pi--functoid-instance e)))
            (and b (pi--sob-walk t b (+ depth 1))))))
    ;; AN APPLIED ANONYMOUS RECORD IS WALKED THROUGH ITS CONTRACTION (2026-10-21, repair KREC; the
    ;; user's decision on the META-FUN report s.1.2), exactly as R4-F walks a def-functoid head:
    ;; functoid-beta gives R(v) == body[v] at every v, so R(v) denoting certifies v only where the
    ;; body holds its parameter outside binders.  R0 = lambdoid(y). 0: R0(u) in NN had certified a
    ;; non-denoting IOTA u.  A record of the wrong arity certifies nothing below it.
    ((and (eq? (car e) 'apply-functoid) (pair? (cdr e)) (functoid? (cadr e)))
     (and (< depth 8)
          (let ((ftd (cadr e)) (args (cddr e)))
            (and (= (length (functoid-bindings ftd)) (length args))
                 (pi--sob-walk t
                               (subst-free* (map cons (map car (functoid-bindings ftd)) args)
                                            (functoid-body ftd))
                               (+ depth 1))))))
    ;; A TOTAL HEAD AT A WRONG ARITY CERTIFIES NOTHING BELOW IT (2026-11-23, the user's decision on
    ;; META's K2R5 note M2).  The core's STRICT-STEP requires HEAD-AR, so a strict step through such a
    ;; term would be read by the kernel outside the core.  Same arity table as pi--total-head?.
    ((and (symbol? (car e)) (assq (car e) *pi-total-head-arities*)
          (not (and (list? e)
                    (memv (- (length e) 1) (cdr (assq (car e) *pi-total-head-arities*))))))
     #f)
    ;; every position, the HEAD included: application is strict in its operator
    (else (any (lambda (x) (pi--sob-walk t x depth)) e))))
(declare-binder-walker! 'pi--sob-walk
                        '(FORALL FORSOME IOTA COMP SEP BIG-UNION VNB-LAMBDA))

(define (pi--strict-hyp-certifies? asms t)
  (let loop ((as asms))
    (and (pair? as)
         (or (pi--atom-certifies? (wff-formula (car as)) t 0)
             (loop (cdr as))))))

;;; THE MEMBERSHIP CLAUSE (2026-10-13, repair R4-F, the user's decision).  A TRUE atom F certifies T
;;; when F is a strict atom IN, =, <=, < holding T outside binders (above), or when F is a membership
;;; y IN S with S a SEP -- or a def-functoid whose instantiated body is a SEP, through nested functoids
;;; -- SEP x D P: then P[x := y] holds (capture-avoiding `subst-free'), and each of its top-level
;;; conjuncts is itself a true atom, read by the same test.  So x in OOINT(x - e, x + e) certifies
;;; x - e (the conjunct x - e < x is strict); a term under a binder, an IF branch, a disjunct or an
;;; implication of the condition certifies nothing.  DEPTH bounds the nesting (8).
(define (pi--sep-form S depth)
  (cond ((> depth 8) #f)
        ;; NBGSEP: an impredicative SEP is not read (elimination is refused on it)
        ((and (pair? S) (eq? (car S) 'SEP) (= (length S) 4) (symbol? (cadr S)))
         (and (pi--binder-predicative? S) S))
        ((and (pair? S) (symbol? (car S)) (pi--registry-ref (car S)))
         (let ((b (pi--functoid-instance S)))
           (and b (pi--sep-form b (+ depth 1)))))
        (else #f)))
(define (pi--atom-certifies? f t depth)
  (and (pair? f) (memq (car f) '(IN = <= <)) (= (length f) 3)
       (or (pi--subterm-outside-binders? t (cadr f))
           (pi--subterm-outside-binders? t (caddr f))
           (and (eq? (car f) 'IN) (< depth 8)
                (let ((s (pi--sep-form (caddr f) 0)))
                  (and s
                       (any (lambda (c) (pi--atom-certifies? c t (+ depth 1)))
                            (pi--and-conjuncts (subst-free (cadr s) (cadr f) (cadddr s))))))))
       #t))

;;; A def-predicate HYPOTHESIS certifies what its defining body's conjuncts
;;; certify (2026-09-18, rake repair D4: IS-ANTIDERIVABLE(s(k), a, b) has
;;; `s(k) in FUN(RR,RR)' one unfold and one FORSOME down; IS-NOETHERIAN(m) has
;;; IS-MODULE(m), which types VEC(m)).  The defining IFF is the theorem-table
;;; entry under the predicate's own name (def-predicate, structures.scm).
(define *pi-connectives* '(IN = <= < NOT AND OR IMPLIES IFF FORALL FORSOME TRUTH FALSITY))
(define (pi--and-conjuncts b)
  (if (and (pair? b) (eq? (car b) 'AND) (= (length b) 3))
      (append (pi--and-conjuncts (cadr b)) (pi--and-conjuncts (caddr b)))
      (list b)))
;;; TWO GUARDS (2026-09-20, audit 13-E; both defects were live on the band).
;;; (1) The body's leading FORSOMEs are stripped, and the witness used to come
;;; back FREE under its binder's own name: with `odd(n)' in the context, the
;;; conjunct `k in ZZ' of odd's body certified `2 * k' for the CONTEXT's k, an
;;; unrelated and untyped variable, and `rfl' closed `2 * k = 2 * k'.  Each
;;; stripped binder is now replaced by a fresh uninterned symbol, which no term
;;; of the context can contain; a conjunct about the parameters certifies as
;;; before.  (2) The entry is read from the theorem table BY NAME: an ASSERTED
;;; statement under a predicate's name certified, and the proof billed nothing.
;;; Only a definitional, primitive or proven entry is read.
;;; `provenance-of' (macetes.scm) loads after this file; macetes.scm stores it in
;;; the hook below.  While the hook is unset nothing is certified by this route.
(define *pi-provenance-of* #f)
(define (pi--pred-def-trusted? name)
  (and *pi-provenance-of*
       (memq (*pi-provenance-of* name) '(definitional primitive proven))
       #t))
(define (pi--pred-def-conjuncts f)
  (let ((def (and (pi--pred-def-trusted? (car f))
                  (hash-table-ref/default *theorem-table* (car f) #f))))
    (if def (dg-note-read-def! (car f)))        ; a definition the certificate read (CERT-KEY-2)
    (and def (pair? def)
         ;; the arguments go to the variables of the LEFT SIDE, in its order, which need not be the
         ;; order of the universals (2026-12-16)
         (let loop ((e def) (vs '()))
           (cond ((and (pair? e) (eq? (car e) 'FORALL) (= (length e) 3) (symbol? (cadr e)))
                  (loop (caddr e) (cons (cadr e) vs)))
                 ((and (pair? e) (eq? (car e) 'IFF)
                       (pair? (cadr e)) (eq? (car (cadr e)) (car f))
                       (= (length (cadr e)) (length f))
                       (pi--via-distinct-vars? (cdr (cadr e)) vs))
                  (let strip ((b (subst-free* (map cons (cdr (cadr e)) (cdr f)) (caddr e))))
                    (if (and (pair? b) (eq? (car b) 'FORSOME) (= (length b) 3))
                        (if (symbol? (cadr b))
                            (strip (subst-free* (list (cons (cadr b) (generate-uninterned-symbol)))
                                                (caddr b)))
                            '())            ; a binder that is not a plain variable: certify nothing
                        (pi--and-conjuncts b))))
                 (else #f))))))
(define (pi--raw-conjuncts-certify? cs t depth)
  (any (lambda (c)
         (and (pair? c) (symbol? (car c))
              (or (pi--atom-certifies? c t 0)
                  (and (= (length c) 2) (pi--structure-pred-for (car c))
                       (or (alpha-equiv? (cadr c) t)
                           (and (pair? t) (= (length t) 2) (symbol? (car t))
                                (alpha-equiv? (cadr c) (cadr t))
                                (memq (car t) (structure-slot-names (pi--structure-pred-for (car c))))
                                #t)))
                  (and (< depth 3) (not (memq (car c) *pi-connectives*))
                       (let ((cs2 (pi--pred-def-conjuncts c)))
                         (and cs2 (pi--raw-conjuncts-certify? cs2 t (+ depth 1))))))))
       cs))
(define (pi--via-pred-hyps? asms t)
  (let loop ((as asms))
    (and (pair? as)
         (let ((f (wff-formula (car as))))
           (or (and (pair? f) (symbol? (car f)) (not (memq (car f) *pi-connectives*))
                    (let ((cs (pi--pred-def-conjuncts f)))
                      (and cs (pi--raw-conjuncts-certify? cs t 0))))
               (loop (cdr as)))))))

(define *pi-set-component-heads* '(LIST PAIR SINGLETON))

;;; A LIST / PAIR / SINGLETON denotes exactly when every component is a SET
;;; (the user's doctrine, notes-54, 2026-10-01: "[e1, ..., en] is defined iff all
;;; e1, ..., en are sets"; {SET} is well-formed and denotes nothing).  A
;;; component is a set when it is certified defined AND the negative value
;;; certificate of the beta licence cannot see it denoting a proper class
;;; (`pi--value-may-be-class?': a bare untyped variable, SET, ORD, POWER of a
;;; possibly-proper class, ... MAY be proper and so does not certify; since BVAL,
;;; 2026-10-23, so does every head that test has no row for -- DOM(lambda x in
;;; ORD. x) and MATRIX(SET) used to certify [DOM(..)] and [MATRIX(SET)]).
(define (pi--sets-defined? asms t depth)
  (every (lambda (a)
           (and (pi--defined? asms a depth)
                (not (pi--value-may-be-class? asms a))))
         (cdr t)))

(define (pi--defined? asms t depth)
  (cond
    ((> depth 8) #f)
    ;; an atom denotes -- unless it is a HEAD-ONLY symbol (W2D patch 05, in force since 71e8c663): `POWER = POWER' must
    ;; not close by rfl.  A verdict (the clauses below assume a pair).
    ((not (pair? t)) (not (pi--head-only-symbol? t)))
    ((pi--arith-number? t) #t)
    ((asm-establishes-defined? asms t) #t)
    ((pi--strict-hyp-certifies? asms t) #t)
    ;; a structure hypothesis ON the term (IS-METRIC-SPACE (ms n)) certifies it:
    ;; the predicate's IFF types the tuple's every slot, so the tuple denotes
    ((pi--structure-hyp asms t) #t)
    ;; a list, pair or singleton: every component a SET (notes-54, 2026-10-01)
    ((and (symbol? (car t)) (memq (car t) *pi-set-component-heads*))
     (pi--sets-defined? asms t depth))
    ((pi--total-head? t)                                            ; POWERARITY
     (every (lambda (a) (pi--defined? asms a depth)) (cdr t)))
    ;; a set-building binder over a defined domain denotes -- when its condition /
    ;; body is PREDICATIVE (NBGSEP, 2026-10-25): NBG has the class {x in A | p}
    ;; only for a p that quantifies over sets
    ((and (memq (car t) '(SEP BIG-UNION VNB-LAMBDA)) (= (length t) 4)
          (pi--binder-predicative? t))
     (pi--defined? asms (caddr t) depth))
    ;; W1 (METACORE finding 1): a COMP is certified only with a PREDICATIVE condition (an impredicative {x | p} is no NBG class)
    ((eq? (car t) 'COMP)
     (and (= (length t) 3) (not (pi--comp-unconfined-binder (caddr t)))))
    ;; NTH of a literal list denotes when the LIST does (2026-10-12, R4): NTH is strict, and a
    ;; list denotes only when every component is a set (the list doctrine, 2026-10-01).  The
    ;; clause used to certify the selected component alone, so `rfl' proved
    ;; NTH(1, [0, SET]) = NTH(1, [0, SET]) and that strict hypothesis certified [0, SET].  A TEST,
    ;; so that a list it cannot certify falls through to the clauses below.
    ((and (eq? (car t) 'NTH) (= (length t) 3) (exact-integer? (cadr t))
          (pair? (caddr t)) (eq? (car (caddr t)) 'LIST)
          (<= 1 (cadr t) (length (cdr (caddr t))))
          (pi--sets-defined? asms (caddr t) depth)) #t)
    ;; the two functoid clauses are TESTS, not `=>' clauses (2026-10-08): with `=>'
    ;; an uncertified body ended the cond with #f, so the clauses below -- the
    ;; predicate hypotheses among them -- were never tried on a functoid term
    ;; (IS-DIFF-ON(.., CC-SERIES-LIMIT(..)) in context did not certify the limit)
    ((and (eq? (car t) 'NTH) (= (length t) 3) (exact-integer? (cadr t))
          (pair? (caddr t)) (symbol? (car (caddr t)))
          (let ((b (pi--functoid-instance (caddr t))))
            (and b (pi--defined? asms (list 'NTH (cadr t) b) (+ depth 1))))) #t)
    ((and (memq (car t) '(+ * -)) (arith-shape-ok? t)                  ; abs, min, max, succ: by the class, below
          (every (lambda (a) (pi--number-typed? asms a)) (cdr t))) #t)
    ;; nested arithmetic over certified numbers (2026-10-09, the user's decision)
    ((and (symbol? (car t)) (memq (car t) *pi-arith-total-heads*)
          (pi--number-class asms t 0)) #t)
    ;; POWERARITY (2026-11-22): x ^ n, the TWO-argument POWER, is defined when n is typed in NN and
    ;; x in a number class -- pi--number-class's POWER row (licences power-typing-nonneg,
    ;; power-closed-at).  It is no longer certified by the total-term clause above.
    ((and (eq? (car t) 'POWER) (= (length t) 3)
          (pi--number-class asms t 0)) #t)
    ;; LENGTH t for a t the context types in a class of TUPLES (through SEP
    ;; domains and functoid bodies: MAT -> MATRIX -> TUPLES)
    ((and (eq? (car t) 'LENGTH) (= (length t) 2)
          (pi--typed-in-tuples? asms (cadr t))) #t)
    ;; accessor (ACC s) under a structure hypothesis on s
    ((and (symbol? (car t)) (= (length t) 2)
          (let ((sd (pi--structure-hyp asms (cadr t))))
            (and sd (memq (car t) (structure-slot-names sd)) #t))) #t)
    ;; applied structure operation ((ACC s) a1 ... an) on arguments in its domain
    ((and (pair? (car t)) (= (length (car t)) 2) (symbol? (car (car t)))
          (let* ((acc (car (car t))) (s (cadr (car t)))
                 (sd (pi--structure-hyp asms s))
                 (spec (and sd (assq acc (structure-def-slots sd)))))
            (and spec (memq (cadr spec) '(op family-fun)) (pair? (cddr spec))
                 (let ((dom (caddr spec)) (args (cdr t)))
                   ;; a product is read factor by factor for TWO or more arguments only: the members of
                   ;; CARTESIAN(A) are the lists [a], and one argument must be such a list (2026-12-17)
                   (cond ((and (pair? dom) (eq? (car dom) 'CARTESIAN) (> (length args) 1)
                               (= (length (cdr dom)) (length args)))
                          (pi--every2 (lambda (a d) (pi--in-slot-domain? asms a sd s d))
                                      args (cdr dom)))
                         ((= (length args) 1)
                          (pi--in-slot-domain? asms (car args) sd s dom))
                         (else #f)))))) #t)
    ;; an application of a function the context types
    ((and (pair? (cdr t)) (pi--fun-typed-app? asms (car t) (cdr t))) #t)
    ;; a functoid: certified arguments and a certified instantiated body
    ((and (symbol? (car t))
          (let ((b (pi--functoid-instance t)))
            (and b (pi--defined? asms b (+ depth 1))))) #t)
    ;; last, since it unfolds every predicate hypothesis in the context
    ((pi--via-pred-hyps? asms t) #t)
    (else #f)))

(define (pi-reflexivity! sqn)
  (let* ((goal (sequent-node-assertion sqn))
         (g    (wff-formula goal))
         (dg   (sqn-dg sqn)))
    (if (or (eq? g 'TRUTH)
            (and (pair? g) (eq? (car g) '=)
                 (alpha-equiv? (cadr g) (caddr g))
                 ;; definedness guard: t = t only when t is defined -- either
                 ;; SYNTACTICALLY (variable/ground/total-op tree) or witnessed
                 ;; by a context assumption (IN t _)/(= t _).
                 (pi--defined? (sequent-node-assumptions sqn) (cadr g) 0)))
        (dg-apply-rule! dg 'reflexivity '() sqn)
        #f)))

;;; QUASI-REFLEXIVITY

(define (pi-quasi-reflexivity! sqn)
  (let* ((goal (sequent-node-assertion sqn))
         (g    (wff-formula goal))
         (dg   (sqn-dg sqn)))
    (if (and (pair? g) (eq? (car g) '==)
             (alpha-equiv? (cadr g) (caddr g)))
        (dg-apply-rule! dg 'quasi-reflexivity '() sqn)
        #f)))

;;; PROOF BY CONTRADICTION

(define (pi-proof-by-contradiction! sqn)
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (g    (wff-formula goal))
         (dg   (sqn-dg sqn)))
    (dg-apply-rule! dg 'proof-by-contradiction
      (list (make-sequent (context-add-assumption asms (wff-child goal (make-not g)))
                          (wff-child goal 'FALSITY)))
      sqn)))

;;; THEOREM ASSUMPTION
;;;
;;; The kernel takes a theorem NAME and looks up the formula in the global
;;; *theorem-table* itself; this is the soundness boundary.  An earlier
;;; version accepted an arbitrary raw S-expression, which let a caller
;;; bypassing the cmd-* layer introduce (NOT TRUTH) and derive FALSITY.
(define (pi-theorem-assumption! sqn theorem-name)
  (let* ((asms    (sequent-node-assumptions sqn))
         (goal    (sequent-node-assertion   sqn))
         (dg      (sqn-dg sqn))
         (formula (hash-table-ref/default *theorem-table* theorem-name #f)))
    (if formula
        (dg-apply-rule! dg 'theorem-assumption
          (list (make-sequent
                 (context-add-assumption asms (wff-child goal formula))
                 goal))
          sqn)
        #f)))

;;; -----------------------------------------------------------------------
;;; CARTESIAN PRODUCT MEMBERSHIP

(define (pi-cartesian-intro! sqn)
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (g    (wff-formula goal))
         (dg   (sqn-dg sqn)))
    (and (pair? g) (eq? (car g) 'IN)
         (let ((tuple (cadr g)) (prod (caddr g)))
           (and (pair? tuple) (eq? (car tuple) 'LIST)
                (pair? prod)  (eq? (car prod)  'CARTESIAN)
                (let ((elems (cdr tuple)) (sets (cdr prod)))
                  (and (= (length elems) (length sets))
                       (dg-apply-rule! dg 'cartesian-intro
                         (map (lambda (elem sset)
                                (make-sequent asms (wff-child goal `(IN ,elem ,sset))))
                              elems sets)
                         sqn))))))))

(define (pi-cartesian-elim! sqn membership-formula k)
  ;; membership-formula: raw S-expression
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (dg   (sqn-dg sqn))
         (f    (asms-find asms membership-formula)))
    (and f
         (let ((raw-f (wff-formula f)))
           (and (pair? raw-f) (eq? (car raw-f) 'IN)
                (let ((tuple (cadr raw-f)) (prod (caddr raw-f)))
                  (and (pair? tuple) (eq? (car tuple) 'LIST)
                       (pair? prod)  (eq? (car prod)  'CARTESIAN)
                       (let ((elems (cdr tuple)) (sets (cdr prod)))
                         ;; Length must match: a tuple of length n in a
                         ;; CARTESIAN product of length m != n is malformed
                         ;; in this kernel.  Refuse rather than risk
                         ;; list-ref errors or vacuous discharge.
                         (and (= (length elems) (length sets))
                              (integer? k) (>= k 1) (<= k (length elems))
                              (let ((elem-k (list-ref elems (- k 1)))
                                    (set-k  (list-ref sets  (- k 1))))
                                (dg-apply-rule! dg `(cartesian-elim ,k)
                                  (list (make-sequent
                                          (context-add-assumption asms (wff-child f `(IN ,elem-k ,set-k)))
                                          goal))
                                  sqn)))))))))))

;;; TUPLES INTRO / ELIM

(define (pi-tuples-intro! sqn)
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (g    (wff-formula goal))
         (dg   (sqn-dg sqn)))
    (and (pair? g) (eq? (car g) 'IN)
         (let ((tuple       (cadr g))
               (tuples-expr (caddr g)))
           (and (pair? tuple)       (eq? (car tuple)       'LIST)
                (pair? tuples-expr) (eq? (car tuples-expr) 'TUPLES)
                (= (length tuples-expr) 2)
                (let* ((elems (cdr tuple))
                       (A     (cadr tuples-expr))
                       ;; K1FIX (2026-11-19, the user's decision): TUPLES is strict in A, so the
                       ;; conclusion certifies A.  With a component, its hypothesis (IN e1 A) certifies A;
                       ;; the EMPTY tuple has no hypothesis, and the rule OWES  Gamma => A = A  unless
                       ;; the certificate accepts A in Gamma (as forall-elim owes t = t).  Unowed, the
                       ;; kernel proved FALSITY modulo 0 at A a non-denoting IOTA (K1ARG K1-1, K1REPRO).
                       (owe? (and (null? elems) (not (pi--defined? asms A 0))))
                       (nodes (dg-apply-rule! dg 'tuples-intro
                                (append
                                 (map (lambda (elem)
                                        (make-sequent asms (wff-child goal `(IN ,elem ,A))))
                                      elems)
                                 (if owe? (list (make-sequent asms (wff-child goal (list '= A A)))) '()))
                                sqn)))
                  (if (and owe? (pair? nodes)) (pi--note-owed-tail! nodes 1))
                  nodes))))))

;;; K1FIX: the LAST K nodes of a rule's children are owed definedness sequents; they join
;;; *pi-owed-nodes*, the owed-leaf hook's work list (pi--note-owed-all! notes all but the first).
(define (pi--note-owed-tail! nodes k)
  (let ((n (length nodes)))
    (for-each (lambda (nd)
                (set! *pi-owed-nodes*
                      (let ((l (cons nd *pi-owed-nodes*)))
                        (if (> (length l) 400) (list-head l 400) l))))
              (list-tail nodes (max 0 (- n k))))
    nodes))

(define (pi-tuples-elim! sqn membership-formula k)
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (dg   (sqn-dg sqn))
         (f    (asms-find asms membership-formula)))
    (and f
         (let ((raw-f (wff-formula f)))
           (and (pair? raw-f) (eq? (car raw-f) 'IN)
                (let ((tuple       (cadr raw-f))
                      (tuples-expr (caddr raw-f)))
                  (and (pair? tuple)       (eq? (car tuple)       'LIST)
                       (pair? tuples-expr) (eq? (car tuples-expr) 'TUPLES)
                       (= (length tuples-expr) 2)
                       (let ((elems (cdr tuple))
                             (A     (cadr tuples-expr)))
                         (and (integer? k) (>= k 1) (<= k (length elems))
                              (let ((elem-k (list-ref elems (- k 1))))
                                (dg-apply-rule! dg `(tuples-elim ,k)
                                  (list (make-sequent
                                          (context-add-assumption asms
                                            (wff-child f `(IN ,elem-k ,A)))
                                          goal))
                                  sqn)))))))))))

;;; NTH REDUCTION

;;; LIST DEFINEDNESS IN THE LIST REDUCTIONS (2026-10-12, repair R4; the user's decision of
;;; 2026-10-12: "Yes for list-definedness kernel change to nth-reduce, length-reduce and
;;; tuple-equality-decompose").  The list doctrine (the user, 2026-10-01): a literal list
;;; [a1, ..., an] DENOTES exactly when every ai is a SET, and is then a set.  NTH and LENGTH are
;;; strict: NTH(k, L) and LENGTH(L) denote only when L does.  So the contraction
;;;     NTH(k, [a1..an]) -> ak        LENGTH([a1..an]) -> n
;;; is an equivalence of the formula only where the list denotes.  Until this date the two rules
;;; contracted whatever the components, and the kernel proved  NTH(1, [0, SET]) = 0  modulo 0,
;;; whose strict left side then certified [0, SET] (META-4 report, s.5.4).
;;;
;;; THE RULE NOW.  A redex is contracted when its list L is certified by `pi--defined?' in the
;;; LOCAL context of the position, or else the rule OWES the side sequent  Gamma |- L = L  (Gamma
;;; the conclusion's context), exactly as `forall-elim' owes  t = t  and as a theorem macete owes
;;; t = t  for its match (macetes.scm, `rw--owed-definedness').  One owed sequent per distinct list.
;;;
;;; UNDER A BINDER (the decision R4 was asked to make and document).  The local context is the
;;; conclusion's context with every formula that mentions a variable bound on the path dropped
;;; (it speaks of the outer variable), extended by the antecedent of an IMPLIES for the consequent
;;; (so the guard of `forall x. x in A implies ...' reaches the body), and by `x in A' inside the
;;; body of a term binder over A (SEP, BIG-UNION, VNB-LAMBDA: `pi--binder-domain-scope').  A
;;; redex whose list is not certified there is contracted on an owed sequent ONLY IF the list mentions no variable bound on
;;; the path: the owed sequent is stated in the conclusion's context, where such a variable would be
;;; free, and either unprovable or -- worse -- closed by an outer variable of the same name (the
;;; capture of the META session's finding 0b).  Such a redex is LEFT STANDING and the walk goes on
;;; into its arguments.  This is the reading round 3 gave the macete door (`rw--mentions-path-bvar?')
;;; and it keeps the rule sound: every contraction made is licensed where it sits, or rests on an owed
;;; premise about the same term as it denotes at the root.  The cost is completeness only: such a
;;; redex is reduced after the binder has been peeled and the components typed.
;;;
;;; The walk is the old one (top-down, every position, the head included; a contracted redex is
;;; replaced by its component AS IT STANDS, not re-reduced), with the context threaded.
;;; `reduce-nth-in-expr' / `reduce-length-in-expr' are kept, unchanged, as PURE functions: drivers
;;; (dk-nth-h!, strand files) use them to compute the form they expect; the kernel no longer calls
;;; them.

(define (pi--nth-redex? e)
  (and (pair? e) (eq? (car e) 'NTH) (pair? (cdr e)) (pair? (cddr e))
       (integer? (cadr e))
       (pair? (caddr e)) (eq? (car (caddr e)) 'LIST)))

(define (pi--nth-contract e)
  (let ((k (cadr e)) (args (cdr (caddr e))))
    (if (and (>= k 1) (<= k (length args)))
        (list-ref args (- k 1))
        (error "nth-reduce: index out of range" k (length args)))))

(define (pi--length-redex? e)
  (and (pair? e) (eq? (car e) 'LENGTH) (pair? (cdr e))
       (pair? (cadr e)) (eq? (car (cadr e)) 'LIST)))

(define (pi--length-contract e) (length (cdr (cadr e))))

;;; The list a redex contracts: NTH's second argument, LENGTH's only one.
(define (pi--redex-list e)
  (if (eq? (car e) 'NTH) (caddr e) (cadr e)))

;;; THE DOMAIN OF A TERM BINDER (added after kgo3).  Inside the body of (SEP x A p), (BIG-UNION x A b)
;;; or (VNB-LAMBDA x A b) the body matters only for x in A, so `x in A' holds where the body's redexes
;;; sit (for (VNB-LAMBDA (LIST x y) (CARTESIAN A B) b): x in A, y in B).  A membership whose class
;;; mentions a variable the binder binds is not added (it would speak of the inner variable).  The
;;; memberships the lambda-beta checker calls the binder's SCOPE (rcs--binder-scope), the same reading.
(define (pi--binder-domain-scope bs A)
  (let ((fs (cond ((symbol? bs) (list (list 'IN bs A)))
                  ((and (pair? bs) (eq? (car bs) 'LIST)
                        (pair? A) (eq? (car A) 'CARTESIAN)
                        (= (length (cdr bs)) (length (cdr A))))
                   (map (lambda (v d) (list 'IN v d)) (cdr bs) (cdr A)))
                  (#t '())))
        (vs (cond ((symbol? bs) (list bs))
                  ((and (pair? bs) (eq? (car bs) 'LIST)) (cdr bs))
                  (#t '()))))
    (if (repeated-name vs)                  ; not a binder: it grants nothing (2026-12-16)
        '()
        (filter (lambda (f)
                  (let ((fv (free-vars (caddr f))))
                    (not (any (lambda (v) (memq v fv)) vs))))
                fs))))

;;; Returns (NEW-EXPR . OWED), OWED the distinct lists whose  L = L  is owed, in order of first use.
(define (pi--reduce-lists expr redex? contract asms)
  (let ((root (map wff-formula asms))
        (owed '()))
    (define (mentions-any? vs e)
      (and (pair? vs)
           (let ((fvs (free-vars e)))
             (let loop ((vs vs))
               (and (pair? vs) (or (and (memq (car vs) fvs) #t) (loop (cdr vs))))))))
    (define (drop-shadowed vs ctx)
      (if (null? vs) ctx (filter (lambda (f) (not (mentions-any? vs f))) ctx)))
    (define (certified? L ctx)
      (pi--defined? (if (eq? ctx root)
                        asms
                        (map (lambda (f) (%%make-concrete-wff f #f #f)) ctx))
                    L 0))
    (define (walk e ctx bvs)
      (cond
        ((not (pair? e)) e)
        ((redex? e)
         (let ((L (pi--redex-list e)))
           (cond ((certified? L ctx) (contract e))
                 ((not (mentions-any? bvs L))
                  (if (not (member L owed)) (set! owed (cons L owed)))
                  (contract e))
                 (else (map (lambda (x) (walk x ctx bvs)) e)))))
        ((and (memq (car e) '(FORALL FORSOME IOTA COMP)) (= (length e) 3) (symbol? (cadr e)))
         (let ((vs (list (cadr e))))
           (list (car e) (cadr e) (walk (caddr e) (drop-shadowed vs ctx) (append vs bvs)))))
        ((and (memq (car e) '(SEP BIG-UNION)) (= (length e) 4) (symbol? (cadr e)))
         (let ((vs (list (cadr e))))
           (list (car e) (cadr e) (walk (caddr e) ctx bvs)
                 (walk (cadddr e)
                       (append (pi--binder-domain-scope (cadr e) (caddr e))
                               (drop-shadowed vs ctx))
                       (append vs bvs)))))
        ((and (eq? (car e) 'VNB-LAMBDA) (= (length e) 4))
         (let ((vs (vnb-lambda-bvars (cadr e))))
           (list (car e) (cadr e) (walk (caddr e) ctx bvs)
                 (walk (cadddr e)
                       (append (pi--binder-domain-scope (cadr e) (caddr e))
                               (drop-shadowed vs ctx))
                       (append vs bvs)))))
        ((and (eq? (car e) 'IMPLIES) (= (length e) 3))
         (list 'IMPLIES (walk (cadr e) ctx bvs)
               (walk (caddr e) (append (pi--and-conjuncts (cadr e)) ctx) bvs)))
        (else (map (lambda (x) (walk x ctx bvs)) e))))
    (let ((new (walk expr root '())))
      (cons new (reverse owed)))))
(declare-binder-walker! 'pi--reduce-lists
                        '(FORALL FORSOME IOTA COMP SEP BIG-UNION VNB-LAMBDA))

;;; The owed sequents join *pi-owed-nodes* (the owed-leaf hook's work list), all of them.
(define (pi--note-owed-all! nodes)
  (if (pair? nodes)
      (for-each (lambda (n)
                  (set! *pi-owed-nodes*
                        (let ((l (cons n *pi-owed-nodes*)))
                          (if (> (length l) 400) (list-head l 400) l))))
                (cdr nodes)))
  nodes)

(define (pi--apply-list-reduction! sqn tag redex? contract)
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (g    (wff-formula goal))
         (dg   (sqn-dg sqn))
         (r    (pi--reduce-lists g redex? contract asms))
         (new-g (car r)))
    (if (alpha-equiv? new-g g)
        #f
        (pi--note-owed-all!
         (dg-apply-rule! dg tag
           (cons (make-sequent asms (wff-child goal new-g))
                 (map (lambda (L) (make-sequent asms (wff-child goal (list '= L L))))
                      (cdr r)))
           sqn)))))

(define (pi-nth-reduce! sqn)
  (pi--apply-list-reduction! sqn 'nth-reduce pi--nth-redex? pi--nth-contract))

;;; The PURE full reduction, as before 2026-10-12 (no context, no obligation).  Not a kernel
;;; rule: kept for drivers that compute the form they expect (see above).
(define (reduce-nth-in-expr expr)
  (cond
    ((not (pair? expr)) expr)
    ((and (eq? (car expr) 'NTH)
          (integer? (cadr expr))
          (pair? (caddr expr))
          (eq? (car (caddr expr)) 'LIST))
     (let ((k    (cadr expr))
           (args (cdr (caddr expr))))
       (if (and (>= k 1) (<= k (length args)))
           (list-ref args (- k 1))
           (error "nth-reduce: index out of range" k (length args)))))
    (else
     (cons (reduce-nth-in-expr (car expr))
           (map reduce-nth-in-expr (cdr expr))))))

;;; -----------------------------------------------------------------------
;;; LENGTH REDUCTION -- the dual of NTH reduction.
;;;
;;; (LENGTH (LIST t_1 ... t_n))  ->  n
;;;
;;; LENGTH is STRICT (2026-10-12, R4; the user's ruling of 2026-10-01 on list definedness):
;;; LENGTH(L) denotes only when L does, and a literal list denotes exactly when every component
;;; is a set.  So LENGTH([SET]) does not denote and is not 1, and the contraction is licensed
;;; only where the list is certified, or on the owed sequent  L = L  -- the same discipline as
;;; NTH reduction above (`pi--reduce-lists').  (The comment that stood here until 2026-10-12
;;; argued the opposite, "LENGTH counts slots, not values"; the user has ruled.)
;;; `reduce-length-in-expr' below is the PURE full reduction, kept for drivers; the kernel rule
;;; is `pi-length-reduce!'.
(define (reduce-length-in-expr expr)
  (cond
    ((not (pair? expr)) expr)
    ((and (eq? (car expr) 'LENGTH)
          (pair? (cadr expr))
          (eq? (car (cadr expr)) 'LIST))
     (length (cdr (cadr expr))))
    (else
     (cons (reduce-length-in-expr (car expr))
           (map reduce-length-in-expr (cdr expr))))))

(define (pi-length-reduce! sqn)
  (pi--apply-list-reduction! sqn 'length-reduce pi--length-redex? pi--length-contract))

;;; -----------------------------------------------------------------------
;;; FUNCTOID BETA REDUCTION
;;;
;;; (apply-functoid <functoid> v1 v2 ...) reduces by substituting each
;;; binding variable with the corresponding argument.

(define (pi-functoid-beta! sqn)
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (g    (wff-formula goal))
         (dg   (sqn-dg sqn)))
    (let ((new-g (reduce-functoid-in-expr g)))
      (if (alpha-equiv? new-g g)
          #f
          (dg-apply-rule! dg 'functoid-beta
            (list (make-sequent asms (wff-child goal new-g)))
            sqn)))))

(define (reduce-functoid-in-expr expr)
  (cond
    ((functoid? expr) expr)
    ((not (pair? expr)) expr)
    ;; (apply-functoid <functoid> v1 v2 ...) -> body[x1:=v1, x2:=v2, ...]
    ((and (eq? (car expr) 'apply-functoid)
          (>= (length expr) 3)
          (functoid? (cadr expr)))
     ;; Beta reduction must be PARALLEL substitution: with sequential subst,
     ;; reducing f = (lambda (x y) (LIST x y)) on args (y 0) would give
     ;; (LIST 0 0) instead of (LIST y 0).  Make it parallel by first
     ;; renaming every bvar to a globally-fresh name (chosen to avoid the
     ;; body and ALL args), then substituting fresh -> arg in any order.
     (let* ((ftd      (cadr expr))
            (bindings (functoid-bindings ftd))
            (args     (cddr expr))
            (body     (functoid-body ftd)))
       (if (not (= (length bindings) (length args)))
           expr  ; arity mismatch: leave alone
           (let* ((bvars        (map car bindings))
                  (avoids       (cons body args))
                  (fresh-names  (map (lambda (bv)
                                       (apply fresh-var bv avoids))
                                     bvars))
                  (body-renamed (fold-left
                                 (lambda (b pair)
                                   (subst-free (car pair) (cdr pair) b))
                                 body
                                 (map cons bvars fresh-names)))
                  (reduced      (fold-left
                                 (lambda (b pair)
                                   (subst-free (car pair)
                                               (reduce-functoid-in-expr (cdr pair))
                                               b))
                                 body-renamed
                                 (map cons fresh-names args))))
             (reduce-functoid-in-expr reduced)))))
    ;; Recurse into sub-expressions
    (else
     (cons (car expr)
           (map reduce-functoid-in-expr (cdr expr))))))

;;; -----------------------------------------------------------------------
;;; UNION MEMBERSHIP

(define (pi-union-intro! sqn k)
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (g    (wff-formula goal))
         (dg   (sqn-dg sqn)))
    (and (pair? g) (eq? (car g) 'IN)
         (let ((x (cadr g)) (prod (caddr g)))
           (and (pair? prod) (eq? (car prod) 'UNION)
                (let ((sets (cdr prod)))
                  (and (integer? k) (>= k 1) (<= k (length sets))
                       ;; K1FIX (2026-11-19, the user's decision): UNION is strict in EVERY entry,
                       ;; and the conclusion certifies them all; the hypothesis (IN x S_k) certifies
                       ;; S_k only.  The rule OWES  Gamma => S_j = S_j  for every other entry S_j
                       ;; the certificate does not accept in Gamma (one per distinct entry, in order).
                       ;; Unowed, the kernel proved FALSITY modulo 0 (K1ARG K1-2, K1REPRO).
                       (let* ((sk (list-ref sets (- k 1)))
                              (owed (let loop ((ss sets) (acc '()))
                                      (cond ((null? ss) (reverse acc))
                                            ((or (alpha-equiv? (car ss) sk)
                                                 (any (lambda (a) (alpha-equiv? a (car ss))) acc)
                                                 (pi--defined? asms (car ss) 0))
                                             (loop (cdr ss) acc))
                                            (#t (loop (cdr ss) (cons (car ss) acc))))))
                              (nodes (dg-apply-rule! dg `(union-intro ,k)
                                       (cons (make-sequent asms (wff-child goal `(IN ,x ,sk)))
                                             (map (lambda (s) (make-sequent asms (wff-child goal (list '= s s))))
                                                  owed))
                                       sqn)))
                         (if (and (pair? owed) (pair? nodes)) (pi--note-owed-tail! nodes (length owed)))
                         nodes))))))))

(define (pi-union-elim! sqn membership-formula)
  ;; membership-formula: raw S-expression
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (dg   (sqn-dg sqn))
         (f    (asms-find asms membership-formula)))
    (and f
         (let ((raw-f (wff-formula f)))
           (and (pair? raw-f) (eq? (car raw-f) 'IN)
                (let ((x (cadr raw-f)) (prod (caddr raw-f)))
                  (and (pair? prod) (eq? (car prod) 'UNION)
                       (let* ((sets    (cdr prod))
                              (asms*   (context-remove-assumption asms f))
                              (branches (map (lambda (sset)
                                              (make-sequent
                                               (context-add-assumption asms* (wff-child f `(IN ,x ,sset)))
                                               goal))
                                            sets)))
                         (dg-apply-rule! dg 'union-elim branches sqn)))))))))

;;; -----------------------------------------------------------------------
;;; TRANSFINITE INDUCTION
;;;
;;; Strong (complete) induction form.
;;; Goal:    (FORALL var (IMPLIES (IN var ORD) P))
;;; Subgoal: (FORALL var (IMPLIES (AND (IN var ORD)
;;;                                    (FORALL beta (IMPLIES (ORD-LT beta var) P[var:=beta])))
;;;                                P))

(define (pi-tfi! sqn)
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (g    (wff-formula goal))
         (dg   (sqn-dg sqn)))
    (and (pair? g) (eq? (car g) 'FORALL)
         (let ((var  (quantifier-var  g))
               (body (quantifier-body g)))
           (and (pair? body) (eq? (car body) 'IMPLIES)
                (let ((hyp (binary-left  body))
                      (P   (binary-right body)))
                  (and (pair? hyp)
                       (eq? (car  hyp) 'IN)
                       (symbol? (cadr hyp))
                       (eq? (cadr  hyp) var)
                       (eq? (caddr hyp) 'ORD)
                       (let* ((avoids (cons var (cons (wff-formula goal)
                                                      (map wff-formula asms))))
                              (beta   (apply fresh-var 'beta P avoids))
                              (P-beta (subst-free var beta P))
                              (IH     `(FORALL ,beta (IMPLIES (ORD-LT ,beta ,var) ,P-beta)))
                              (new-g  `(FORALL ,var (IMPLIES (AND (IN ,var ORD) ,IH) ,P))))
                         (dg-apply-rule! dg 'transfinite-induction
                           (list (make-sequent asms (wff-child goal new-g)))
                           sqn)))))))))

;;; Three-case transfinite induction.
;;; Goal:    (FORALL var (IMPLIES (IN var ORD) P))
;;; Subgoals:
;;;   (1) P[var := 0]                                                (base)
;;;   (2) (FORALL var (IMPLIES (AND (IN var ORD) P) P[var := (succ_ORD var)]))  (successor)
;;;   (3) (FORALL var (IMPLIES (AND (LIMIT-ORD var)                  (limit)
;;;                                 (FORALL beta (IMPLIES (ORD-LT beta var) P[var:=beta])))
;;;                             P))

(define (pi-tfi3! sqn)
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (g    (wff-formula goal))
         (dg   (sqn-dg sqn)))
    (and (pair? g) (eq? (car g) 'FORALL)
         (let ((var  (quantifier-var  g))
               (body (quantifier-body g)))
           (and (pair? body) (eq? (car body) 'IMPLIES)
                (let ((hyp (binary-left  body))
                      (P   (binary-right body)))
                  (and (pair? hyp)
                       (eq? (car  hyp) 'IN)
                       (symbol? (cadr hyp))
                       (eq? (cadr  hyp) var)
                       (eq? (caddr hyp) 'ORD)
                       (let* ((avoids    (cons var (cons (wff-formula goal)
                                                          (map wff-formula asms))))
                              (beta      (apply fresh-var 'beta P avoids))
                              (P-zero    (subst-free var 0 P))
                              (P-succ    (subst-free var `(succ_ORD ,var) P))
                              (P-beta    (subst-free var beta P))
                              (IH-limit  `(FORALL ,beta (IMPLIES (ORD-LT ,beta ,var) ,P-beta)))
                              (base-goal P-zero)
                              (succ-goal `(FORALL ,var (IMPLIES (AND (IN ,var ORD) ,P) ,P-succ)))
                              (lim-goal  `(FORALL ,var (IMPLIES
                                                          (AND (LIMIT-ORD ,var) ,IH-limit)
                                                          ,P))))
                         (dg-apply-rule! dg 'transfinite-induction-3cases
                           (list (make-sequent asms (wff-child goal base-goal))
                                 (make-sequent asms (wff-child goal succ-goal))
                                 (make-sequent asms (wff-child goal lim-goal)))
                           sqn)))))))))

;;; -----------------------------------------------------------------------
;;; NN INDUCTION
;;;
;;; Goal must be (FORALL n (IMPLIES (IN n NN) body)).
;;; Splits into two subgoals:
;;;   base: body[n := 0]
;;;   step: (FORALL n (IMPLIES (IN n NN) (IMPLIES body body[n := (succ n)])))

(define (pi-nn-induction! sqn)
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (g    (wff-formula goal))
         (dg   (sqn-dg sqn)))
    (and (pair? g) (eq? (car g) 'FORALL)
         (let* ((n    (quantifier-var  g))
                (body (quantifier-body g)))
           (and (pair? body) (eq? (car body) 'IMPLIES)
                (let ((ante  (binary-left  body))
                      (inner (binary-right body)))
                  (and (pair? ante) (= (length ante) 3)
                       (eq? (car ante) 'IN)
                       (eq? (cadr ante) n)
                       (eq? (caddr ante) 'NN)
                       (let* ((base-g  (subst-free n 0 inner))
                              (inner-s (subst-free n `(succ ,n) inner))
                              (step-g  `(FORALL ,n
                                           (IMPLIES (IN ,n NN)
                                                    (IMPLIES ,inner ,inner-s)))))
                         (dg-apply-rule! dg 'nn-induction
                           (list (make-sequent asms (wff-child goal base-g))
                                 (make-sequent asms (wff-child goal step-g)))
                           sqn)))))))))

;;; -----------------------------------------------------------------------
;;; INTERSECTION MEMBERSHIP

(define (pi-intersection-intro! sqn)
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (g    (wff-formula goal))
         (dg   (sqn-dg sqn)))
    (and (pair? g) (eq? (car g) 'IN)
         (let ((x (cadr g)) (prod (caddr g)))
           (and (pair? prod) (eq? (car prod) 'INTERSECTION)
                (let ((sets (cdr prod)))
                  (dg-apply-rule! dg 'intersection-intro
                    (map (lambda (sset) (make-sequent asms (wff-child goal `(IN ,x ,sset)))) sets)
                    sqn)))))))

(define (pi-intersection-elim! sqn membership-formula k)
  ;; membership-formula: raw S-expression
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (dg   (sqn-dg sqn))
         (f    (asms-find asms membership-formula)))
    (and f
         (let ((raw-f (wff-formula f)))
           (and (pair? raw-f) (eq? (car raw-f) 'IN)
                (let ((x (cadr raw-f)) (prod (caddr raw-f)))
                  (and (pair? prod) (eq? (car prod) 'INTERSECTION)
                       (let ((sets (cdr prod)))
                         (and (integer? k) (>= k 1) (<= k (length sets))
                              (dg-apply-rule! dg `(intersection-elim ,k)
                                (list (make-sequent
                                        (context-add-assumption asms (wff-child f `(IN ,x ,(list-ref sets (- k 1)))))
                                        goal))
                                sqn))))))))))

;;; -----------------------------------------------------------------------
;;; D-7: SEPARATION (SEP), COMPREHENSION (COMP), IOTA, VNB-LAMBDA
;;;
;;; These constructors carry a SCHEMA in the body formula `p`/`body`, which
;;; cannot be expressed cleanly as a first-order axiom (the body would need
;;; to be a higher-order variable).  We characterise them at the kernel
;;; level instead.  See REVIEW.md D-7.

;;; -----------------------------------------------------------------------
;;; SEPARATION: SEP(x, A, p) = { x in A | p }
;;;
;;; pi-sep-sethood!:  goal (IN (SEP x A p) SET)  =>  subgoal (IN A SET)
;;; pi-sep-mem-intro!: goal (IN y (SEP x A p))   =>  subgoals (IN y A) and p[x:=y]
;;; pi-sep-mem-elim!: assumption (IN y (SEP x A p)) =>  context gains
;;;                   (IN y A) and p[x:=y]; assumption is removed.

(define (pi-sep-sethood! sqn)
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (g    (wff-formula goal))
         (dg   (sqn-dg sqn)))
    (and (pair? g) (eq? (car g) 'IN) (eq? (caddr g) 'SET)
         (let ((subj (cadr g)))
           (and (pair? subj) (eq? (car subj) 'SEP) (= (length subj) 4)
                (let ((A (caddr subj)))
                  (pi--refuse-impredicative-binder! "sep-sethood" subj)
                  (dg-apply-rule! dg 'sep-sethood
                    (list (make-sequent asms (wff-child goal `(IN ,A SET))))
                    sqn)))))))

(define (pi-sep-mem-intro! sqn)
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (g    (wff-formula goal))
         (dg   (sqn-dg sqn)))
    (and (pair? g) (eq? (car g) 'IN)
         (let ((y (cadr g)) (subj (caddr g)))
           (and (pair? subj) (eq? (car subj) 'SEP) (= (length subj) 4)
                (let ((x (cadr subj)) (A (caddr subj)) (p (cadddr subj)))
                  (pi--refuse-impredicative-binder! "sep-mem-intro" subj)
                  (dg-apply-rule! dg 'sep-mem-intro
                    (list (make-sequent asms (wff-child goal `(IN ,y ,A)))
                          (make-sequent asms (wff-child goal (subst-free x y p))))
                    sqn)))))))

(define (pi-sep-mem-elim! sqn membership-formula)
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (dg   (sqn-dg sqn))
         (f    (asms-find asms membership-formula)))
    (and f
         (let ((raw-f (wff-formula f)))
           (and (pair? raw-f) (eq? (car raw-f) 'IN)
                (let ((y (cadr raw-f)) (subj (caddr raw-f)))
                  (and (pair? subj) (eq? (car subj) 'SEP) (= (length subj) 4)
                       (pi--refuse-impredicative-binder! "sep-mem-elim" subj)
                       (let* ((x (cadr subj)) (A (caddr subj)) (p (cadddr subj))
                              (asms*  (context-remove-assumption asms f))
                              (asms** (context-add-assumption asms* (wff-child f `(IN ,y ,A))))
                              (asms***(context-add-assumption asms** (wff-child f (subst-free x y p)))))
                         (dg-apply-rule! dg 'sep-mem-elim
                           (list (make-sequent asms*** goal))
                           sqn)))))))))

;;; -----------------------------------------------------------------------
;;; COMPREHENSION: COMP(x, p) = { x | p }
;;;
;;; Members of any class are sets, so y in COMP(x,p) iff y in SET and p[x:=y].
;;;
;;; pi-comp-mem-intro!: goal (IN y (COMP x p))  =>  subgoals (IN y SET) and p[x:=y]
;;; pi-comp-mem-elim!:  assumption (IN y (COMP x p)) =>  context gains
;;;                     (IN y SET) and p[x:=y]; assumption is removed.
;;;
;;; NBG COMPREHENSION (the user's decision (i), 2026-10-15).  Both rules REFUSE,
;;; with an error naming the binder, a COMP whose condition p quantifies beyond
;;; sets: VNB is von Neumann-Bernays, whose class comprehension is PREDICATIVE
;;; (until 2026-10-15 every COMP was accepted, which is Morse-Kelley).  Every
;;; binder in p, at any depth, must be CONFINED to sets:
;;;   FORALL v B   B is (IMPLIES A _) with (IN v C) among A's conjuncts;
;;;   FORSOME v B  (IN v C) is among B's conjuncts;
;;;   SEP, BIG-UNION, VNB-LAMBDA, and a functoid's bindings, bind over the members
;;;                of a domain; a nested COMP's own variable is a set (comp-mem);
;;;   IOTA         REFUSED: an IOTA in the condition hides a quantifier over every
;;;                class (the description's uniqueness clause).
;;; A member of anything is a set, so a confined variable ranges over sets.  The
;;; test is syntactic and conservative, and is the notion of proof-debt.scm's
;;; comp-predicativity-audit with IOTA added; the checker (rule-checkers-schema.scm,
;;; rcs--comp-unconfined-binder) states it again independently.  A free class
;;; PARAMETER of p is fine.
;;;
;;; NBGSEP (the user's decision (ii), 2026-10-24: version-X is NBG with global
;;; choice; the proposal's option (b), approved the same day).  Two clauses are
;;; added to the ONE relation, so COMP and the set-building binders share it:
;;;   (b)1 A DEFERRED guard confines.  FORALL v is confined when (IN v C) is a
;;;        conjunct of SOME antecedent along its implicational spine -- the body
;;;        read through further FORALLs (not rebinding v) and IMPLIES consequents:
;;;        `forall a. forall b. (a in P) => (b in Q) => ..'.  FORSOME v is
;;;        confined when (IN v C) is a leaf of its conjunctive spine -- the body
;;;        read through further FORSOMEs (not rebinding v) and AND:
;;;        `forsome a. forsome b. (a in P and b in Q and ..)'.  Sound: if v is a
;;;        proper class, (IN v C) is false at every value of the other variables,
;;;        so the universal's instance is vacuously true and the existential's
;;;        instance false; restricting v to sets changes nothing (the formula is
;;;        prenex-equivalent to the confined form).
;;;   (b)2 IOTA v B is confined when (IN v C) is a top-level conjunct of B: then
;;;        B(w) implies w in C, so the uniqueness clause `forall w. B(w) => w = v'
;;;        is equivalent to its restriction to sets.  B itself is then walked.
;;; A PREDICATE guard (POS-RR(eps) => ..) is NOT confining.
;;;
;;; The set-building binders SEP(x, A, p), BIG-UNION(z, A, b), VNB-LAMBDA(bs, A, b)
;;; are tested on their condition / body by the same walk
;;; (`pi--binder-unconfined-binder', below): sep-sethood, sep-mem-intro and -elim,
;;; big-union-sethood, -mem-intro and -elim and lambda-type REFUSE an impredicative
;;; one; lambda-beta leaves its redex standing; the definedness certificates do not
;;; certify it and the value test reads it as a possible proper class.

;;; VIAGAP (2026-10-29; the brief VIAGAP.md, item 1 of the user's approval of the
;;; same day).  The relation reads through DEFINED HEADS and widens the notion of a
;;; GUARD.  The design and its soundness argument: VIAGAP-REPORT.md s.1.
;;;   (H) A defined head -- a def-functoid, a symbol with a definitional / primitive
;;;       defining IFF `forall p1..pn. H(p1..pn) <=> D' (any name), a constant with a
;;;       definitional / primitive equation `H = t' / `H == t', a head whose defining
;;;       command gave axioms that APPLY it (2026-12-15: a recursion, a function equation,
;;;       a def-operator; hypotheses and right side both count) -- is predicative when
;;;       EVERY definiens is (memoised; a head met while its own verdict is computed
;;;       is an offender, CYCLE).  A condition naming a head that is not predicative
;;;       is not predicative; the offender is (VIA H inner).
;;;   (G) A formula g is a GUARD of v when
;;;       G1 g = (IN v C);
;;;       G2 g = (P .. v ..) with v at a CONFINING position of P: one whose definiens
;;;          has a guard of the parameter on its conjunctive spine (AND, FORSOME not
;;;          rebinding it, OR when both disjuncts do), or one a PRIMITIVE axiom
;;;          forall x. P(x) => .. (IN x_i C) .. puts in a class (least fixed point);
;;;       G3 g = (IN s C) with v a LIST COMPONENT of s;
;;;       G4 g = (= s t) with v a list component of s or t, or v = s and t a LIST
;;;          TERM, or v = t and s a list term.
;;;       A list term is (LIST ..) or F(..) with F a def-functoid whose body is a
;;;       list term; v is a list component of (LIST a..) when some a_i is v or has
;;;       v as a list component, and of F(a..) when it is so of some a_j at a
;;;       position whose parameter is a list component of F's body.
;;;   FORALL v B is confined by a guard among the antecedents of B's implicational
;;;   spine, or among the AND-leaves of A when the spine ends in (NOT A); FORSOME v B
;;;   by a guard among the leaves of B's conjunctive spine (OR when both disjuncts
;;;   give one); IOTA v B by a guard among B's AND-leaves.
;;; Sound because each guard forces v to be a set (members are sets; IN and = are
;;; strict; a denoting LIST has set components and is a set; definitions are
;;; abbreviations), so every confined quantifier relativises to sets and the
;;; expanded condition is predicative.  Proven and asserted formulas are never read.

;;; ---- the definientia index (rebuilt when the definitions change) -----------
;;; macetes.scm's register-provenance! calls pi-note-definition-change! when a
;;; formula enters or leaves the definitional / primitive tiers.
(define *pi-via-generation* 0)
(define (pi-note-definition-change!) (set! *pi-via-generation* (+ *pi-via-generation* 1)))
(define pi--via-index (make-strong-eqv-hash-table))     ; head -> ((name kind params . D) ..)
(define pi--via-closure (make-strong-eqv-hash-table))   ; head -> ((name arity . positions) ..)
(define pi--via-index-key #f)
(define pi--via-memo-key #f)
(define pi--via-head-memo (make-strong-eqv-hash-table))
(define pi--via-conf-memo (make-strong-eqv-hash-table))
(define pi--via-lpos-memo (make-strong-eqv-hash-table))
(define pi--via-lterm-memo (make-strong-eqv-hash-table))

(define *pi-via-logical*
  '(AND OR NOT IMPLIES IFF FORALL FORSOME IOTA IN = == < <= SEP COMP BIG-UNION VNB-LAMBDA
    LIST IF TRUTH FALSITY))

(define (pi--via-strip-foralls f)
  (let loop ((f f) (vs '()))
    (if (and (pair? f) (eq? (car f) 'FORALL) (= (length f) 3) (symbol? (cadr f)))
        (loop (caddr f) (cons (cadr f) vs))
        (cons vs f))))

(define (pi--via-distinct-vars? ps vs)
  (let loop ((ps ps) (seen '()))
    (cond ((null? ps) (= (length seen) (length vs)))
          ((not (and (symbol? (car ps)) (memq (car ps) vs) (not (memq (car ps) seen)))) #f)
          (#t (loop (cdr ps) (cons (car ps) seen))))))

(define (structure-class-membership? l vs)               ; (IN s K), K a declared structure, s the only universal
  (and (pair? l) (eq? (car l) 'IN) (= (length l) 3) (equal? vs (list (cadr l))) (symbol? (caddr l))
       (declared-structure-shape (caddr l) 'class) #t))

(define (pi--via-trusted? name)
  (and *pi-provenance-of* (memq (*pi-provenance-of* name) '(definitional primitive)) #t))

;;; What the axiom F says of the head H that it applies, or #f when it does not apply H: the
;;; hypotheses and the core under the leading universals.  A call of H itself is the recursive
;;; value and no offence: (H a ..) becomes (IF a ..), which keeps the arguments in view and
;;; guards nothing (a LIST would make each a_i look confined).  A bare H stays, as a CYCLE.
(define (pi--via-equation-body h f)
  (define applied? #f)
  (define (mask e)
    (cond ((not (pair? e)) e)
          ((and (eq? (car e) h) (list? e))
           (set! applied? #t) (cons 'IF (map mask (cdr e))))
          (#t (cons (mask (car e)) (mask (cdr e))))))
  (let peel ((f f) (parts '()))
    (cond ((and (pair? f) (eq? (car f) 'FORALL) (= (length f) 3) (symbol? (cadr f)))
           (peel (caddr f) parts))
          ((and (pair? f) (eq? (car f) 'IMPLIES) (= (length f) 3))
           (peel (caddr f) (cons (mask (cadr f)) parts)))
          (#t (let ((core (mask f)))
                (and applied? (cons 'AND (reverse (cons core parts)))))))))

;;; The library's definitions, the def-operator ones included: ((head axiom-name ..) ..).
(define (pi--via-recorded-definitions)
  (define (safe thunk)
    (call-with-current-continuation
      (lambda (k) (with-exception-handler (lambda (c) (k '())) thunk))))
  (append (safe (lambda () (map (lambda (e) (cons (car e) (map car (cdr e)))) (library-definitions *library*))))
          (safe (lambda () (map (lambda (p) (list (car p) (cdr p))) *defined-operators*)))))

(define (pi--via-rebuild-index!)
  (set! pi--via-index (make-strong-eqv-hash-table))
  (set! pi--via-closure (make-strong-eqv-hash-table))
  (if *pi-provenance-of*
      (hash-table-walk *theorem-table*
        (lambda (name f)
          ;; a `-rev' companion restates its forward definition backwards; it is not a
          ;; definition of its left-hand head (F-W1-1: is-subspace-rev made a cycle
          ;; IS-SUBMODULE -> IS-SUBSPACE -> IS-SUBMODULE)
          (if (and (pair? f) (pi--via-trusted? name) (not (rev-companion-source name)))
              (let* ((sv (pi--via-strip-foralls f)) (vs (car sv)) (m (cdr sv)))
                (cond
                 ;; a defining IFF  forall p.. (IFF (H p..) D)
                 ((and (pair? m) (eq? (car m) 'IFF) (= (length m) 3)
                       (pair? (cadr m)) (symbol? (car (cadr m)))
                       (not (memq (car (cadr m)) *pi-via-logical*))
                       (pi--via-distinct-vars? (cdr (cadr m)) vs))
                  (hash-table-update!/default pi--via-index (car (cadr m))
                    (lambda (l) (cons (cons name (cons 'pred (cons (cdr (cadr m)) (caddr m)))) l)) '()))
                 ;; the class of a structure:  s in K  says what IS-K(s) says (2026-12-16)
                 ((and (pair? m) (eq? (car m) 'IFF) (= (length m) 3) (structure-class-membership? (cadr m) vs))
                  (hash-table-update!/default pi--via-index (caddr (cadr m))
                    (lambda (l) (cons (cons name (cons 'const (cons '() (caddr m)))) l)) '()))
                 ;; a PRIMITIVE closure axiom  forall x.. (IMPLIES (P x..) G), (IN x_i C) in G
                 ((and (eq? (*pi-provenance-of* name) 'primitive)
                       (pair? m) (eq? (car m) 'IMPLIES) (= (length m) 3)
                       (pair? (cadr m)) (symbol? (car (cadr m)))
                       (not (memq (car (cadr m)) *pi-via-logical*))
                       (pi--via-distinct-vars? (cdr (cadr m)) vs))
                  (let ((leaves (pi--and-conjuncts (caddr m))))
                    (let loop ((i 1) (ps (cdr (cadr m))) (pos '()))
                      (if (pair? ps)
                          (loop (+ i 1) (cdr ps)
                                (if (pi--via-some (lambda (c) (and (pair? c) (eq? (car c) 'IN) (= (length c) 3)
                                                                   (eq? (cadr c) (car ps))))
                                                  leaves)
                                    (cons i pos) pos))
                          (if (pair? pos)
                              (hash-table-update!/default pi--via-closure (car (cadr m))
                                (lambda (l) (cons (cons name (cons (length (cdr (cadr m))) pos)) l)) '()))))))
                 (#t #f)))))))
  ;; a constant's defining equation  (= H t) / (== H t), as def-constant records it in
  ;; library-definitions (an equation merely stamped definitional, such as
  ;; RR = PTS(RR-MS), is a fact about a primitive constant, not its definition)
  (for-each
   (lambda (entry)
     (if (and (symbol? (car entry)) (not (memq (car entry) *pi-via-logical*)))
         (for-each
          (lambda (ax)
            (let* ((f (hash-table-ref/default *theorem-table* ax #f))
                   (d (cond ((not (and (pair? f) (pi--via-trusted? ax))) #f)
                            ((assq ax (hash-table-ref/default pi--via-index (car entry) '())) #f)  ; a defining IFF, read above
                            ((and (memq (car f) '(= ==)) (= (length f) 3) (eq? (cadr f) (car entry)))
                             (cons 'const (cons '() (caddr f))))
                            ((pi--via-equation-body (car entry) f)
                             => (lambda (body) (cons 'eqn (cons '() body))))
                            (#t #f))))
              (if d (hash-table-update!/default pi--via-index (car entry)
                      (lambda (l) (cons (cons ax d) l)) '()))))
          (cdr entry))))
   (pi--via-recorded-definitions)))

(define (pi--via-some p xs)
  (cond ((not (pair? xs)) #f) ((p (car xs)) #t) (#t (pi--via-some p (cdr xs)))))

;;; Bring the index and the memos up to date (called once per walk).
(define (pi--via-refresh!)
  (let ((ikey (list *pi-via-generation* (hash-table-size *functoid-registry*) (and *pi-provenance-of* #t))))
    (if (not (equal? ikey pi--via-index-key))
        (begin (pi--via-rebuild-index!) (set! pi--via-index-key ikey)))
    (let ((mkey (cons ikey (hash-table-size *theorem-table*))))
      (if (not (equal? mkey pi--via-memo-key))
          (begin (set! pi--via-head-memo (make-strong-eqv-hash-table))
                 (set! pi--via-conf-memo (make-strong-eqv-hash-table))
                 (set! pi--via-lpos-memo (make-strong-eqv-hash-table))
                 (set! pi--via-lterm-memo (make-strong-eqv-hash-table))
                 (set! pi--via-memo-key mkey))))))

;;; The definientia of H: ((kind params . D) ..).  An index entry counts only while
;;; the theorem table still holds that very formula under its name.
(define (pi--via-functoid-entry h)
  (let ((e (hash-table-ref/default *functoid-registry* h #f)))
    (and e (pair? e) (list? (car e)) (pair? (cdr e)) e)))
(define (pi--via-definientia h)
  (append
   (let ((e (pi--via-functoid-entry h)))
     (if e (list (cons 'term (cons (car e) (cadr e)))) '()))
   (let loop ((es (hash-table-ref/default pi--via-index h '())) (acc '()))
     (if (null? es) acc
         (loop (cdr es)
               (if (hash-table-ref/default *theorem-table* (car (car es)) #f)
                   (cons (cdr (car es)) acc)
                   acc))))))

(define (pi--via-defined-head? h)
  (and (symbol? h) (not (memq h *pi-via-logical*))
       (or (pi--via-functoid-entry h) (pair? (hash-table-ref/default pi--via-index h '()))
           (lost-definition? h))
       #t))

;;; LIST terms and components (G3, G4).
(define (pi--via-list-term? t)
  (and (pair? t)
       (or (eq? (car t) 'LIST)
           (and (symbol? (car t))
                (let ((m (hash-table-ref/default pi--via-lterm-memo (car t) 'none)))
                  (if (not (eq? m 'none)) m
                      (begin (hash-table-set! pi--via-lterm-memo (car t) #f)
                             (let* ((e (pi--via-functoid-entry (car t)))
                                    (r (and e (pi--via-list-term? (cadr e)) #t)))
                               (hash-table-set! pi--via-lterm-memo (car t) r)
                               r))))))))
(define (pi--via-lpos f)                 ; positions of def-functoid F listed in its body
  (let ((m (hash-table-ref/default pi--via-lpos-memo f 'none)))
    (if (not (eq? m 'none)) m
        (begin (hash-table-set! pi--via-lpos-memo f '())
               (let* ((e (pi--via-functoid-entry f))
                      (r (if e
                             (let loop ((i 1) (ps (car e)) (acc '()))
                               (if (null? ps) acc
                                   (loop (+ i 1) (cdr ps)
                                         (if (pi--via-list-component? (car ps) (cadr e)) (cons i acc) acc))))
                             '())))
                 (hash-table-set! pi--via-lpos-memo f r)
                 r)))))
(define (pi--via-list-component? v t)
  (and (pair? t) (list? t)
       (cond ((eq? (car t) 'LIST)
              (pi--via-some (lambda (a) (or (eq? a v) (pi--via-list-component? v a))) (cdr t)))
             ((and (symbol? (car t)) (pi--via-functoid-entry (car t)))
              (let ((pos (pi--via-lpos (car t))))
                (let loop ((i 1) (as (cdr t)))
                  (and (pair? as)
                       (or (and (memv i pos) (or (eq? (car as) v) (pi--via-list-component? v (car as))))
                           (loop (+ i 1) (cdr as)))))))
             (#t #f))))

;;; CONF(P): the confining positions of P, as (arity . positions) pairs.
(define (pi--via-conf p)
  (let ((m (hash-table-ref/default pi--via-conf-memo p 'none)))
    (if (not (eq? m 'none)) m
        (begin
          (hash-table-set! pi--via-conf-memo p '())       ; in progress: confines nothing
          (let ((acc (map cdr (hash-table-ref/default pi--via-closure p '()))))
            (for-each
             (lambda (d)
               (if (eq? (car d) 'pred)
                   (let ((ps (cadr d)) (body (cddr d)))
                     (let loop ((i 1) (qs ps) (pos '()))
                       (if (pair? qs)
                           (loop (+ i 1) (cdr qs)
                                 (if (pi--via-spine-guards? (car qs) body) (cons i pos) pos))
                           (if (pair? pos) (set! acc (cons (cons (length ps) pos) acc))))))))
             (pi--via-definientia p))
            (hash-table-set! pi--via-conf-memo p acc)
            acc)))))

;;; Is the formula C a guard of the variable V (G1-G4)?
(define (pi--via-guard-of? v c)
  (and (pair? c) (list? c)
       (cond ((eq? (car c) 'IN)
              (and (= (length c) 3)
                   (or (eq? (cadr c) v) (pi--via-list-component? v (cadr c)))))
             ((eq? (car c) '=)
              (and (= (length c) 3)
                   (or (pi--via-list-component? v (cadr c)) (pi--via-list-component? v (caddr c))
                       (and (eq? (cadr c) v) (pi--via-list-term? (caddr c)))
                       (and (eq? (caddr c) v) (pi--via-list-term? (cadr c))))))
             ((and (symbol? (car c)) (not (memq (car c) *pi-via-logical*)))
              (let ((n (length (cdr c))) (confs (pi--via-conf (car c))))
                (let loop ((i 1) (as (cdr c)))
                  (and (pair? as)
                       (or (and (eq? (car as) v)
                                (pi--via-some (lambda (ap) (and (= (car ap) n) (memv i (cdr ap)) #t)) confs))
                           (loop (+ i 1) (cdr as)))))))
             (#t #f))))

;;; The conjunctive spine of B for V: AND, FORSOME not rebinding V, OR when both sides qualify.
(define (pi--via-spine-guards? v b)
  (cond ((and (pair? b) (eq? (car b) 'FORSOME) (= (length b) 3) (symbol? (cadr b)) (not (eq? (cadr b) v)))
         (pi--via-spine-guards? v (caddr b)))
        ((and (pair? b) (eq? (car b) 'AND) (= (length b) 3))
         (or (pi--via-spine-guards? v (cadr b)) (pi--via-spine-guards? v (caddr b))))
        ((and (pair? b) (eq? (car b) 'OR) (= (length b) 3))
         (and (pi--via-spine-guards? v (cadr b)) (pi--via-spine-guards? v (caddr b))))
        (#t (pi--via-guard-of? v b))))

;;; The head verdict: #f when H is predicative, else its offender.
(define (pi--via-head-offender h)
  (let ((m (hash-table-ref/default pi--via-head-memo h 'none)))
    (if (not (eq? m 'none)) m
        (begin
          (hash-table-set! pi--via-head-memo h (list 'CYCLE h))
          (let ((r (if (lost-definition? h) (list 'CYCLE h) (let loop ((ds (pi--via-definientia h)))
                     (cond ((null? ds) #f)
                           ((pi--comp-walk (cddr (car ds))) => (lambda (b) b))
                           (#t (loop (cdr ds))))))))
            (hash-table-set! pi--via-head-memo h r)
            r)))))

;;; The first binder of P that is not confined to sets, or #f.
;;; The verdict on a condition object is cached by eq? (weakly) until the definitions
;;; or the theorem table change: the kernel asks again and again about the same term.
(define pi--via-term-cache (make-key-weak-eqv-hash-table))
(define pi--via-term-cache-key #f)
(define (pi--comp-unconfined-binder p)
  (pi--via-refresh!)
  (if (not (eq? pi--via-term-cache-key pi--via-memo-key))
      (begin (set! pi--via-term-cache (make-key-weak-eqv-hash-table))
             (set! pi--via-term-cache-key pi--via-memo-key)))
  (if (pair? p)
      (let ((hit (hash-table-ref/default pi--via-term-cache p 'none)))
        (if (not (eq? hit 'none))
            hit
            (let ((r (pi--comp-walk p)))
              (hash-table-set! pi--via-term-cache p r)
              r)))
      (pi--comp-walk p)))

(define (pi--comp-walk p)
  (define (guard-leaf? v f)
    (pi--via-some (lambda (c) (pi--via-guard-of? v c)) (pi--and-conjuncts f)))
  (define (binder3? head e)
    (and (pair? e) (eq? (car e) head) (= (length e) 3) (symbol? (cadr e))))
  ;; (b)1, universal: some antecedent on the spine of B guards v; or the spine ends in (NOT A)
  (define (forall-spine-guards? v b)
    (cond ((and (binder3? 'FORALL b) (not (eq? (cadr b) v)))
           (forall-spine-guards? v (caddr b)))
          ((and (pair? b) (eq? (car b) 'IMPLIES) (= (length b) 3))
           (or (guard-leaf? v (cadr b))
               (forall-spine-guards? v (caddr b))))
          ((and (pair? b) (eq? (car b) 'NOT) (= (length b) 2))
           (guard-leaf? v (cadr b)))
          (#t #f)))
  (define (confined? q)
    (let ((v (cadr q)) (body (caddr q)))
      (and (symbol? v)
           (case (car q)
             ((FORALL) (forall-spine-guards? v body))
             ((FORSOME) (pi--via-spine-guards? v body))     ; (b)1, existential
             ((IOTA) (guard-leaf? v body))                  ; (b)2
             (else #f)))))
  (define (walk-list xs)
    (cond ((not (pair? xs)) #f)
          ((walk (car xs)) => (lambda (b) b))
          (#t (walk-list (cdr xs)))))
  (define (via h)
    (let ((b (pi--via-head-offender h)))
      (and b (list 'VIA h b))))
  (define (walk e)
    (cond ((functoid? e)
           (or (walk-list (map cdr (functoid-bindings e)))
               (walk (functoid-body e))))
          ((symbol? e) (and (pi--via-defined-head? e) (via e)))
          ((not (pair? e)) #f)
          ((and (memq (car e) '(FORALL FORSOME IOTA)) (= (length e) 3))
           (if (confined? e) (walk (caddr e)) e))
          ((eq? (car e) 'IOTA) e)
          ((and (symbol? (car e)) (pi--via-defined-head? (car e)))
           (or (via (car e)) (walk-list (cdr e))))
          (#t (walk-list e))))
  (walk p))

;;; A readable description of an offender returned by the walk.
(define (pi--offender-description b)
  (cond ((and (pair? b) (eq? (car b) 'VIA))
         (string-append "the defined head " (symbol->string (cadr b))
                        ", whose definition has " (pi--offender-description (caddr b))))
        ((and (pair? b) (eq? (car b) 'CYCLE))
         (string-append "a definitional cycle through " (symbol->string (cadr b))))
        ((and (pair? b) (eq? (car b) 'IOTA) (not (and (= (length b) 3) (symbol? (cadr b)))))
         "an IOTA")
        ((and (pair? b) (memq (car b) '(FORALL FORSOME IOTA)))
         (string-append "an unconfined " (symbol->string (car b)) " " (expression->string (cadr b))))
        (#t (expression->string b))))

;;; NBGSEP: the condition / body of a set-building binder term T -- the p of
;;; (SEP x A p), the b of (BIG-UNION z A b) and of (VNB-LAMBDA bs A b) -- or #f
;;; when T is not such a term.  The domain A is outside the binder: its own
;;; existence is what `A in SET' (or the certificate's recursion) establishes.
(define (pi--set-binder-body t)
  (and (pair? t) (memq (car t) '(SEP BIG-UNION VNB-LAMBDA)) (= (length t) 4)
       (cadddr t)))

;;; The first binder of T's condition / body not confined to sets, or #f (also
;;; #f for a term that is not a set-building binder).
(define (pi--binder-unconfined-binder t)
  (let ((b (pi--set-binder-body t)))
    (and b (pi--comp-unconfined-binder b))))

(define (pi--binder-predicative? t) (not (pi--binder-unconfined-binder t)))

(define (pi--refuse-impredicative-binder! tag t)
  (let ((b (pi--binder-unconfined-binder t)))
    (if b
        (error (string-append tag ": NBG refuses this " (symbol->string (car t))
                              " -- its " (if (eq? (car t) 'SEP) "condition" "body")
                              " has a binder not confined to sets, "
                              (pi--offender-description b))
               b)
        #t)))

;; A new binder head must be taught to this walker (binder-walker-audit).
(declare-binder-walker! 'pi--comp-unconfined-binder
                        '(FORALL FORSOME IOTA COMP SEP BIG-UNION VNB-LAMBDA))

(define (pi--refuse-impredicative-comp! tag subj)
  (let ((b (pi--comp-unconfined-binder (caddr subj))))
    (if b
        (error (string-append tag ": NBG comprehension refuses this COMP -- its condition has a binder not confined to sets, "
                              (pi--offender-description b))
               b)
        #t)))

(define (pi-comp-mem-intro! sqn)
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (g    (wff-formula goal))
         (dg   (sqn-dg sqn)))
    (and (pair? g) (eq? (car g) 'IN)
         (let ((y (cadr g)) (subj (caddr g)))
           (and (pair? subj) (eq? (car subj) 'COMP) (= (length subj) 3)
                (let ((x (cadr subj)) (p (caddr subj)))
                  (pi--refuse-impredicative-comp! "comp-mem-intro" subj)
                  (dg-apply-rule! dg 'comp-mem-intro
                    (list (make-sequent asms (wff-child goal `(IN ,y SET)))
                          (make-sequent asms (wff-child goal (subst-free x y p))))
                    sqn)))))))

(define (pi-comp-mem-elim! sqn membership-formula)
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (dg   (sqn-dg sqn))
         (f    (asms-find asms membership-formula)))
    (and f
         (let ((raw-f (wff-formula f)))
           (and (pair? raw-f) (eq? (car raw-f) 'IN)
                (let ((y (cadr raw-f)) (subj (caddr raw-f)))
                  (and (pair? subj) (eq? (car subj) 'COMP) (= (length subj) 3)
                       (pi--refuse-impredicative-comp! "comp-mem-elim" subj)
                       (let* ((x (cadr subj)) (p (caddr subj))
                              (asms*  (context-remove-assumption asms f))
                              (asms** (context-add-assumption asms* (wff-child f `(IN ,y SET))))
                              (asms***(context-add-assumption asms** (wff-child f (subst-free x y p)))))
                         (dg-apply-rule! dg 'comp-mem-elim
                           (list (make-sequent asms*** goal))
                           sqn)))))))))

;;; -----------------------------------------------------------------------
;;; BIG-UNION: union over a family of sets.
;;;
;;; (BIG-UNION z A body) = union_{z in A} body  =  { x : exists z in A. x in body }
;;;
;;; The body is a class schema (z free in body), so as with SEP/COMP this
;;; cannot be a clean first-order axiom and lives at the kernel level.
;;;
;;; pi-big-union-sethood!:  goal (IN (BIG-UNION z A body) SET)
;;;                         =>  subgoals (IN A SET)
;;;                                  and (FORALL z (IMPLIES (IN z A) (IN body SET)))
;;; pi-big-union-mem-intro! sqn w:  goal (IN x (BIG-UNION z A body))
;;;                         =>  subgoals (IN w A) and (IN x body[z := w])
;;; pi-big-union-mem-elim! sqn f:  assumption (IN x (BIG-UNION z A body))
;;;                         =>  eigenvariable e; gains (IN e A) and
;;;                             (IN x body[z := e]); assumption removed.

(define (pi-big-union-sethood! sqn)
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (g    (wff-formula goal))
         (dg   (sqn-dg sqn)))
    (and (pair? g) (eq? (car g) 'IN) (eq? (caddr g) 'SET)
         (let ((subj (cadr g)))
           (and (pair? subj) (eq? (car subj) 'BIG-UNION) (= (length subj) 4)
                (let* ((z    (cadr subj))
                       (A    (caddr subj))
                       (body (cadddr subj))
                       ;; Rename z to a fresh name to avoid clashing with anything
                       ;; in A, the assumptions, or the goal.
                       (avoids (cons body (cons A (cons (wff-formula goal)
                                                        (map wff-formula asms)))))
                       (z*    (apply fresh-var z avoids))
                       (body* (subst-free z z* body))
                       (sethood `(FORALL ,z* (IMPLIES (IN ,z* ,A) (IN ,body* SET)))))
                  (pi--refuse-impredicative-binder! "big-union-sethood" subj)
                  (dg-apply-rule! dg 'big-union-sethood
                    (list (make-sequent asms (wff-child goal `(IN ,A SET)))
                          (make-sequent asms (wff-child goal sethood)))
                    sqn)))))))

(define (pi-big-union-mem-intro! sqn witness)
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (g    (wff-formula goal))
         (dg   (sqn-dg sqn)))
    (and (pair? g) (eq? (car g) 'IN)
         (let ((x (cadr g)) (subj (caddr g)))
           (and (pair? subj) (eq? (car subj) 'BIG-UNION) (= (length subj) 4)
                (let* ((z    (cadr subj))
                       (A    (caddr subj))
                       (body (cadddr subj))
                       (body-w (begin (pi--refuse-non-object! "big-union-mem-intro" witness)   ; FREF
                                      (subst-free z witness body)))
                       (mem-x  `(IN ,x ,body-w)))
                  (validate-wff! mem-x)   ; reject malformed witness early
                  (pi--refuse-impredicative-binder! "big-union-mem-intro" subj)
                  (dg-apply-rule! dg 'big-union-mem-intro
                    (list (make-sequent asms (wff-child goal `(IN ,witness ,A)))
                          (make-sequent asms (wff-child goal mem-x)))
                    sqn)))))))

(define (pi-big-union-mem-elim! sqn membership-formula)
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (dg   (sqn-dg sqn))
         (f    (asms-find asms membership-formula)))
    (and f
         (let ((raw-f (wff-formula f)))
           (and (pair? raw-f) (eq? (car raw-f) 'IN)
                (let ((x (cadr raw-f)) (subj (caddr raw-f)))
                  (and (pair? subj) (eq? (car subj) 'BIG-UNION) (= (length subj) 4)
                       (pi--refuse-impredicative-binder! "big-union-mem-elim" subj)
                       (let* ((z    (cadr subj))
                              (A    (caddr subj))
                              (body (cadddr subj))
                              (asms* (context-remove-assumption asms f))
                              ;; Eigenvariable must avoid other assumptions, goal,
                              ;; A, body, x.
                              (avoids (cons (wff-formula goal)
                                            (cons A (cons body (cons x
                                              (map wff-formula asms*))))))
                              (e     (apply fresh-var z avoids))
                              (body-e (subst-free z e body))
                              (asms**  (context-add-assumption asms* (wff-child f `(IN ,e ,A))))
                              (asms*** (context-add-assumption asms** (wff-child f `(IN ,x ,body-e)))))
                         (dg-apply-rule! dg 'big-union-mem-elim
                           (list (make-sequent asms*** goal))
                           sqn)))))))))

;;; -----------------------------------------------------------------------
;;; IOTA: definite description (IOTA x p) = the unique x with p(x).
;;;
;;; pi-iota-def! takes an IOTA term as input and posts two subgoals:
;;;   (1) FORSOME-UNIQUE x p  --  the existence-and-uniqueness obligation,
;;;       written explicitly as (FORSOME x (AND p (FORALL y (IMPLIES p[x:=y] (= x y)))))
;;;   (2) the original goal with the defining property p[x := (IOTA x p)]
;;;       added as an assumption, so the user can use it.

(define (pi-iota-def! sqn iota-term)
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (dg   (sqn-dg sqn)))
    (and (pair? iota-term) (eq? (car iota-term) 'IOTA) (= (length iota-term) 3)
         (symbol? (cadr iota-term))
         (let* ((x (cadr iota-term))
                (p (caddr iota-term))
                (avoids (cons (wff-formula goal)
                              (cons iota-term (map wff-formula asms))))
                (y      (apply fresh-var x p avoids))
                (p-y    (subst-free x y p))
                (uniq   `(FORALL ,y (IMPLIES ,p-y (= ,x ,y))))
                (exuniq `(FORSOME ,x (AND ,p ,uniq)))
                (defprop (subst-free x iota-term p)))
           (validate-wff! exuniq)
           (validate-wff! defprop)
           (dg-apply-rule! dg 'iota-def
             (list (make-sequent asms (wff-child goal exuniq))
                   (make-sequent (context-add-assumption asms (wff-child goal defprop))
                                 goal))
             sqn)))))

;;; -----------------------------------------------------------------------
;;; IOTA, THE OTHER DIRECTION: a description that DENOTES satisfies its
;;; property.  (pi-iota-in-elim!, tactic `iota-e'.)
;;;
;;;     context establishes (IOTA x p) defined
;;;     ---------------------------------------
;;;     context gains  p[x := (IOTA x p)]
;;;
;;; ADDED 2026-09-15 ON THE USER'S DECISION.  It enlarges the trusted base, so
;;; the argument is written here rather than assumed.
;;;
;;; WHY IT WAS MISSING AND WHAT IT COST.  `iota-def' above runs ONE way: post
;;; the existence-and-uniqueness obligation, then grant the defining property.
;;; Nothing let a proof go the other way -- from "this description denotes" to
;;; "so it satisfies its property".  That gap blocked the vector Taylor arc:
;;; TAYLOR-DIFFERENTIABLE-V's continuity conjunct says every NTH-DERIV-V is a
;;; total map into VEC(m), i.e. that the IOTA `DERIV-V(m, f^(k-1), x)' DENOTES
;;; everywhere, which IS the differentiability `gof-nth-deriv' needs -- and the
;;; kernel could not use it.
;;;
;;; WHY IT IS SOUND, on VNB's own reading of partiality.  `=' is the definedness
;;; predicate and atomic formulas are STRICT, so a true `(IN t X)' entails that
;;; t denotes.  The kernel already commits to exactly that: pi-reflexivity!
;;; closes `t = t' when the context carries `(IN t _)' or `(= t _)', by
;;; asm-establishes-defined? (:627).  So this rule adds no new reading of
;;; definedness -- it REUSES that predicate, which is why it calls it rather
;;; than testing the assumption shape itself; the two cannot drift apart.
;;; Given that (IOTA x p) denotes, it denotes THE unique x satisfying p -- that
;;; is what a definite description means, and it is the same semantics
;;; `iota-def' already relies on when it grants defprop after existence and
;;; uniqueness are proved.  The difference is only in what discharges the
;;; obligation: there a proof, here the context.
;;;
;;; WHAT IT DOES NOT LICENSE: nothing about an IOTA the context says nothing
;;; about.  With no definedness witness the rule declines (returns #f) -- it
;;; never assumes denotation, which is the whole point of a partial logic.
(define (pi-iota-in-elim! sqn iota-term)
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (dg   (sqn-dg sqn)))
    (and (pair? iota-term) (eq? (car iota-term) 'IOTA) (= (length iota-term) 3)
         (symbol? (cadr iota-term))
         ;; the ONLY premise: the context says this description denotes.
         (asm-establishes-defined? asms iota-term)
         (let* ((x       (cadr iota-term))
                (p       (caddr iota-term))
                (defprop (subst-free x iota-term p)))
           (validate-wff! defprop)
           (dg-apply-rule! dg 'iota-in-elim
             (list (make-sequent (context-add-assumption asms (wff-child goal defprop))
                                 goal))
             sqn)))))

;;; -----------------------------------------------------------------------
;;; VNB-LAMBDA: typing and beta reduction (symbolic form).
;;;
;;; pi-lambda-type!: goal (IN (VNB-LAMBDA <bind-spec> A body) (FUN A B))
;;;                  =>  TWO subgoals:
;;;                        (IN A SET)
;;;                        (FORALL x (IMPLIES (IN x A) (IN body B)))
;;;
;;; UNSOUND UNTIL 2026-08-02, in two independent ways, both now closed.
;;;
;;; (1) The lambda did not carry a domain, so the rule's A was free to vary over
;;;     one and the same term: the subgoal `forall x in A. body in B' is a
;;;     tautology for the identity, so (VNB-LAMBDA x x) was certified into
;;;     FUN(A,A) for EVERY A.  fun-domain-apply-def says a member of FUN(A) is
;;;     defined EXACTLY on A, so two domains for one term is a contradiction:
;;;     taking A = NN and A = EMPTY-SET proved (IN 0 EMPTY-SET) modulo 0.
;;;     Closed by requiring the term to DECLARE its domain and matching it
;;;     against the FUN's -- the same discipline SEP and BIG-UNION already had.
;;;
;;; (2) Membership in FUN(A,B) implies sethood (membership-implies-sethood), and
;;;     a class function on a proper-class domain is a proper class.  The rule
;;;     had no sethood obligation, so it certified (VNB-LAMBDA x ORD x) into
;;;     FUN(ORD,ORD) with ORD a proper class (burali-forti).  Closed by the
;;;     (IN A SET) subgoal.  NOTE this half is NOT fixed by (1): the domain
;;;     being declared says nothing about its being a set.
;;;
;;; The typing subgoal comes FIRST so the focus lands where the pre-existing
;;; drivers expect it; the sethood subgoal is the one they must now also close
;;; (rr-is-set / nn-is-set are primitive, interval-in-set is a PSS support).
;;; See docs/lambda-domain.md.
;;;
;;;   Multi-binder shape (VNB-LAMBDA (LIST x1 ... xn) A body):
;;;     A is then the CARTESIAN product and B the codomain; still not handled
;;;     here.  Carrying the domain is what makes that case tractable at all --
;;;     it is the blocker on IS-METRIC-SPACE(RR-MS), whose DIST is a two-binder
;;;     lambda -- but it is deliberately left for a separate change.
;;;
;;; pi-lambda-beta!: rewrite ((VNB-LAMBDA <bind-spec> body) arg ...) anywhere
;;;                  in the goal to body[bvars := args] (parallel substitution).

;;; The pointwise typing subgoal for a binder spec.  ONE subgoal either way:
;;;
;;;   single binder   forall x. x in A => body in B
;;;   binder LIST     forall x_1 ... x_n. x_1 in A_1 => ... => x_n in A_n
;;;                                       => body in B
;;;
;;; MULTI-BINDER, added 2026-08-14.  The rule required `(symbol? (cadr subj))',
;;; so a lambda of two variables could be written and could not be typed --
;;; while `pi--binder-scope' in this same file already reads a binder list
;;; componentwise against a CARTESIAN domain, and `reduce-lambda-in-expr' already
;;; beta-reduces such a lambda applied to n arguments.  The reading was decided;
;;; only the typing rule had not been told.  So this is not a new commitment:
;;; it makes lambda-type agree with lambda-beta, which is the condition under
;;; which the two rules are about the same object.
;;;
;;; The domain must be CARTESIAN of exactly n factors.  That is what makes the
;;; componentwise quantification equivalent to quantifying over the product: an
;;; element of CARTESIAN(A_1..A_n) IS a tuple of members (cartesian-decompose),
;;; and `apply-tupling-n' (axioms.scm) equates (f a_1 .. a_n) with (f [a_1..a_n]),
;;; so the function this term denotes on the product is exactly the one whose
;;; value at a tuple is the body.  A binder list against a non-CARTESIAN domain,
;;; or a length mismatch, is REFUSED rather than guessed at.
(define (pi--lambda-type-subgoal bind-spec A body B avoid-base)
  (cond
    ((symbol? bind-spec)
     (let* ((x*    (apply fresh-var bind-spec avoid-base))
            (body* (subst-free bind-spec x* body)))
       `(FORALL ,x* (IMPLIES (IN ,x* ,A) (IN ,body* ,B)))))
    ((and (pair? bind-spec) (eq? (car bind-spec) 'LIST)
          (pair? A) (eq? (car A) 'CARTESIAN)
          (= (length (cdr bind-spec)) (length (cdr A)))
          (pair? (cdr bind-spec)))
     (let ((doms (cdr A)))
       ;; freshen the binders left to right, substituting as we go, then wrap
       ;; the typed body in one guarded FORALL per component
       ;; NB `bod', not `b': MIT folds symbols, so a loop variable named `b'
       ;; IS the parameter `B' -- the codomain -- and the innermost subgoal came
       ;; out as (IN body body).  The case-fold trap, inside a patch to the file
       ;; whose header warns about it.
       (let loop ((vs (cdr bind-spec)) (fresh '()) (bod body))
         (if (null? vs)
             (let build ((fs (reverse fresh)) (ds doms))
               (if (null? fs)
                   `(IN ,bod ,B)
                   `(FORALL ,(car fs)
                      (IMPLIES (IN ,(car fs) ,(car ds))
                               ,(build (cdr fs) (cdr ds))))))
             (let* ((v*   (apply fresh-var (car vs) (append fresh avoid-base)))
                    (bod* (subst-free (car vs) v* bod)))
               (loop (cdr vs) (cons v* fresh) bod*))))))
    (else #f)))

(define (pi-lambda-type! sqn)
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (g    (wff-formula goal))
         (dg   (sqn-dg sqn)))
    (and (pair? g) (eq? (car g) 'IN)
         (let ((subj (cadr g)) (cls (caddr g)))
           (and (pair? subj) (eq? (car subj) 'VNB-LAMBDA) (= (length subj) 4)
                (pair? cls) (eq? (car cls) 'FUN) (= (length cls) 3)
                ;; THE SOUNDNESS CONDITION: the domain the term declares must be
                ;; the domain the FUN claims.  Without it one term types into
                ;; FUN(A,B) for every A -- see the header.
                (alpha-equiv? (caddr subj) (cadr cls))
                (let* ((A    (cadr cls))
                       (body (cadddr subj))
                       (B    (caddr cls))
                       (avoids (cons body (cons A (cons B (map wff-formula asms)))))
                       (sub-goal (pi--lambda-type-subgoal (cadr subj) A body B avoids))
                       (set-goal `(IN ,A SET)))
                  (pi--refuse-impredicative-binder! "lambda-type" subj)
                  ;; K1FIX (2026-11-19, the user's decision): FUN is strict in its CODOMAIN, and the
                  ;; conclusion certifies B; nothing else does (over an empty domain the typing
                  ;; subgoal holds for every B).  The rule OWES  Gamma => B = B  unless the
                  ;; certificate accepts B in Gamma.  Unowed, the kernel proved FALSITY modulo 0 at
                  ;; A = EMPTY-SET, B a non-denoting IOTA (K1FIX K1-4).
                  (and sub-goal
                       (let* ((owe? (not (pi--defined? asms B 0)))
                              (nodes (dg-apply-rule! dg 'lambda-type
                                       (append
                                        (list (make-sequent asms (wff-child goal sub-goal))
                                              (make-sequent asms (wff-child goal set-goal)))
                                        (if owe? (list (make-sequent asms (wff-child goal (list '= B B)))) '()))
                                       sqn)))
                         (if (and owe? (pair? nodes)) (pi--note-owed-tail! nodes 1))
                         nodes))))))))

(define (pi-lambda-beta! sqn)
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (g    (wff-formula goal))
         (dg   (sqn-dg sqn)))
    (let* ((owed '())
           (new-g (reduce-lambda-in-expr/guard
                    g (lambda (args A scope bvars value)
                        (pi--beta-decide! asms args A scope bvars value
                                          (lambda (ob) (set! owed (cons ob owed))))))))
      (if (alpha-equiv? new-g g)
          #f
          ;; Main subgoal plus one (IN u A) obligation per redex whose licence
          ;; was not evident -- sep-mem-intro's discipline, not a refusal.
          (dg-apply-rule! dg 'lambda-beta
            (cons (make-sequent asms (wff-child goal new-g))
                  (map (lambda (o) (make-sequent asms (wff-child goal o)))
                       (reverse owed)))
            sqn)))))

;;; pi-lambda-beta-hyp!: the same reduction, on a cited ASSUMPTION.
;;;
;;; `mac' has `mac-h'; `lam-b' had nothing, and the gap is not cosmetic.  A `fact'
;;; that instantiates a theorem's function variable at a lambda LANDS the applied
;;; lambda in the context -- union-of-opens-open at the identity family g := \x.x
;;; lands IS-OPEN(md, BIG-UNION(i, fam, (\x.x)(i))) -- and with only a goal-side
;;; beta the proof must detour: cut the beta-equation, lam-b IT, subst it into the
;;; goal.  (metric-top-proof.scm did exactly that.)  Here the assumption is simply
;;; reduced in place.
;;;
;;; Sound for the same reason lambda-beta is: the new assumption is beta-equal to
;;; the old one, so the context is unchanged as a set of propositions.  It cites
;;; nothing, so it adds no debt (proof-debt bills the *citing* verbs).
(define (pi-lambda-beta-hyp! sqn hyp-formula)
  (let* ((asms (sequent-node-assumptions sqn))
         (goal (sequent-node-assertion   sqn))
         (dg   (sqn-dg sqn))
         (f    (asms-find asms hyp-formula)))
    (and f
         (let* ((h     (wff-formula f))
                (owed '())
                (new-h (reduce-lambda-in-expr/guard
                         h (lambda (args A scope bvars value)
                        (pi--beta-decide! asms args A scope bvars value
                                          (lambda (ob) (set! owed (cons ob owed))))))))
           (and (not (alpha-equiv? new-h h))
                (dg-apply-rule! dg 'lambda-beta-hyp
                  (cons (make-sequent
                          (context-add-assumption
                            (context-remove-assumption asms f)
                            (wff-child f new-h))
                          goal)
                        (map (lambda (o) (make-sequent asms (wff-child f o)))
                             (reverse owed)))
                  sqn))))))

;;; pi--beta-licensed?: may this redex fire?
;;;
;;; (VNB-LAMBDA x A b) is the function with domain A, so (lam u) is DEFINED only
;;; for u in A -- fun-domain-apply-def says exactly that once the lambda is typed.
;;; Reducing off-domain therefore proves defined a term the theory calls
;;; undefined: with A = EMPTY-SET it gives (= ((VNB-LAMBDA x EMPTY-SET 0) 0) 0)
;;; modulo 0, against empty-set-has-no-members.  That is the 2026-08-02 lambda
;;; unsoundness surviving in the APPLICATION rule after it was closed in the
;;; TYPING rule.  So beta must see the membership.  (scratchpad/lambda-beta-guard.scm)
;;;
;;; A licence is EVIDENT when the membership is in the context or in the scope
;;; the walker threaded down (enclosing guarded universals, and the domain of
;;; any enclosing VNB-LAMBDA / SEP / BIG-UNION binder).  Evident licences leave
;;; the leaf structure exactly as it was, so a licensed reduction costs nothing.
;;;
;;; ENFORCING since 2026-08-03.  When the licence is not evident the redex still
;;; FIRES -- refusing is a dead end for a driver, an obligation is a path -- but
;;; it OWES (IN u A) as an extra subgoal, sep-mem-intro's discipline.  So an
;;; off-domain reduction no longer proves anything: the exploit shape
;;;   (= ((VNB-LAMBDA x EMPTY-SET 0) 0) 0)     [the 2026-08-02 unsoundness,
;;;                                             surviving in the APPLICATION
;;;                                             rule after the TYPING rule was
;;;                                             closed by carrying the domain]
;;; now owes (IN 0 EMPTY-SET), which is the false thing itself, and the leaf
;;; stays open.  Control: scratchpad/beta-guard-control.scm, three cases --
;;; unlicensed owes, licensed does not, exploit owes.  Run it after touching
;;; this code: a guard that never fires is indistinguishable from a clean tree.
;;;
;;; #f restores the old REPORT mode -- fires and merely prints the redex.  It is
;;; unsound, and it exists only because it was how the worklist was collected:
;;; a whole load yields the whole list, where an enforcing guard yields the
;;; first entry and a broken proof.  Use it to survey, never to ship.  The
;;; survey it produced ran 39 -> 0 on 2026-08-03; the "it stalls the load"
;;; note that stood here was a symptom of those 39, not a property of
;;; enforcement -- with nothing unlicensed, nothing is emitted and the load is
;;; the same 47 s it always was.
(define *lambda-beta-emit-obligations?* #t)   ; sound; see the note above

;;; The obligation a redex owes when its licence is not evident: (IN u A), or
;;; (IN (LIST u1..un) A) for the multi-binder form.
;;; THE VALUE OF A CONTRACTION MUST BE A SET (2026-10-01; docs/image-axiom-inconsistency-
;;; 2026-09-30.md, addendum).  (VNB-LAMBDA x A b) is a class of pairs <x, b(x)>, and a
;;; pair with a proper class in it is not an object: where b(x) is a proper class the
;;; lambda has no point, and its application there is undefined.  The licence used to
;;; check the ARGUMENT's membership in A and nothing about the value, so
;;; (vnb-lambda(x_, nn, SET))(0) reduced to SET and `rfl' closed `SET = SET' -- a false
;;; equation of an undefined term, and the first step of the SET-in-SET derivation.
;;; Now a contraction is licensed when the argument is in the domain (as before) AND the
;;; value is certified a set; each half that is not certified is OWED as an obligation
;;; leaf, `(IN arg A)' / `(IN value SET)', posted in the parent's context; a redex whose
;;; obligation would name a variable bound where it sits is left standing.  Both
;;; obligations are decided BEFORE either is emitted, so a refused redex leaves no
;;; orphan obligation behind (the checker's hygiene rejects one).  The checker
;;; (rule-checkers-schema.scm, rcs--beta-licences-ok?) demands the same of the value.
(define (pi--arg-typings args A)      ; the memberships a licensed or owed argument gives
  (cond ((and (= (length args) 1) (pair? (car args)) (eq? (car (car args)) 'LIST)
              (pair? A) (eq? (car A) 'CARTESIAN) (= (length (cdr (car args))) (length (cdr A))))
         (cons (list 'IN (car args) A) (map (lambda (a d) (list 'IN a d)) (cdr (car args)) (cdr A))))
        ((= (length args) 1) (list (list 'IN (car args) A)))
        ((and (pair? A) (eq? (car A) 'CARTESIAN) (= (length args) (length (cdr A))))
         (cons (list 'IN (cons 'LIST args) A) (map (lambda (a d) (list 'IN a d)) args (cdr A))))
        (else (list (list 'IN (cons 'LIST args) A)))))

(define (pi--beta-decide! asms args A scope bvars value emit!)
  (let* ((known  (append scope (pi--unshadowed bvars asms)))
         (arg-ob (and (not (pi--beta-licensed? known args A))
                      (pi--beta-obligation args A)))
         ;; the argument's membership -- licensed or owed, either way established on the
         ;; branch -- counts as a typing when the value is tested: (vnb-lambda z A z)(c)
         ;; owes `c in A' and nothing more
         (known* (append (pi--arg-typings args A) known))
         (val-ob (and (pi--value-may-be-class? known* value)
                      (list 'IN value 'SET))))
    (and (or (not arg-ob) (not (pi--mentions-any? bvars arg-ob)))
         (or (not val-ob) (not (pi--mentions-any? bvars val-ob)))
         (begin
           (if *lambda-beta-emit-obligations?*
               (begin (if arg-ob (emit! arg-ob)) (if val-ob (emit! val-ob)))
               (begin (display ";VNB BETA-GUARD (not enforced): args=") (write args)
                      (display " A=") (write A) (display " value=") (write value) (newline)))
           #t))))

;;; THE VALUE CERTIFICATE, NEGATIVE FORM (2026-10-01).  Beta is sound as a rewrite by
;;; quasi-equality: (L x) == b[x] holds when b[x] is a set (then <x, b[x]> is in L) and
;;; when b[x] is undefined (then (L x) is undefined too).  It FAILS only when b[x]
;;; denotes a PROPER CLASS: then (L x) is undefined and b[x] is not.  So the obligation
;;; `(IN value SET)' is owed exactly when the value MAY denote a proper class, and the
;;; test asks that question rather than its converse (the converse -- certify the value
;;; a set -- broke 273 files on 2026-10-01).  KNOWN: raw formulas from the binder scope
;;; and wffs from the context.
;;;
;;; THE DEFAULT IS "MAY BE A CLASS" (BVAL, 2026-10-23).  The test used to end in
;;; "any other term -> not a class", so every head it did not list was certified a set
;;; or nothing: DOM, RES, MATRIX, ORD-SEGMENT, SUP-ORD, succ_ORD, PARTIAL-FUN among them,
;;; and `(DOM (VNB-LAMBDA x ORD x))' -- a proper class, every ordinal is a member by
;;; `dom-membership' -- licensed a contraction owing nothing, from which FALSITY
;;; followed modulo 0 (~/hunt/t10-beta-value-dom.scm; the BVAL block of test-suite.scm).
;;; A head is now certified only by a row below, and each row says why.
;;;
;;; SET OR NOTHING (no obligation):
;;;   a numeral; a set constant (NN ZZ QQ RR CC EMPTY-SET RR-STAR RR-POS-STAR POS-INF
;;;     NEG-INF); a symbol typed (IN v C) in KNOWN;
;;;   ANY TERM typed (IN t C) in KNOWN: a member of a class is a set
;;;     (`membership-implies-sethood');
;;;   LIST, PAIR: a tuple is an object only when its components are sets (the list
;;;     doctrine, notes-54, 2026-10-01), and then it is a set;
;;;   MAKE-SET(L): its members are sets x = NTH(i, L) for i in NN (`make-set-membership'),
;;;     at most one per i, so it is a subclass of the image of the set NN: a set by
;;;     replacement, whatever L is;
;;;   NTH, LENGTH, and a structure ACCESSOR (registered kind `accessor': the macete
;;;     (NAME s) -> (NTH k s) is installed for every s, structures.scm): a component of
;;;     a tuple or a length.  The library's axioms place NTH(k, L) in a class
;;;     (`nth-in-range', `tuple-members-are-sets') or equate it to a literal component,
;;;     and none makes a value of NTH or LENGTH a proper class; the reading of NTH(k, L)
;;;     as the application L(k) -- a set or nothing, by `app-graph' -- is a model of
;;;     them, and the test relies on that reading.  So `[PTS(s), ...]' with s
;;;     unconstrained is a list of sets wherever PTS(s) DENOTES;
;;;   CHOICE, IOTA: a member of the class chosen from, or the object described (an IOTA
;;;     binds a set variable), or nothing;
;;;   INTERVAL: a SEP over NN (matrix.scm), a subclass of a set;
;;;   the number operations + - * / min max abs succ recip conjugate
;;;     real-part imag-part magnitude binplus bintimes binneg: the library characterises
;;;     them only as numbers on number arguments, and their reading as applications of
;;;     operations on a number class (a set or nothing) is a model of those axioms;
;;;   an APPLICATION whose operator is a compound term or an unregistered symbol (a
;;;     variable): (f a) == IOTA(v, [a, v] in f) by `app-graph', an IOTA;
;;;   an accessor of a structure KNOWN holds (as before).
;;; A CLASS WHEN AN ARGUMENT MAY BE ONE (each a set on set arguments):
;;;   POWER; TUPLES; FUN, INJECTION, BIJECTION, PARTIAL-FUN with a CODOMAIN (two or
;;;     more arguments); UNION, INTERSECTION, DIFFERENCE, COMPLEMENT-IN, CARTESIAN;
;;;   SEP / VNB-LAMBDA / IMAGE over the domain; IF by its branches;
;;;   BIG-UNION(z, D, b): by D AND by b at a point z of D -- every member of b(z) is a
;;;     member of the union (`big-union-mem-intro'), so (BIG-UNION z {0} ORD) is ORD.
;;;     The test used to read the domain alone;
;;;   DOM(f): x in DOM(f) iff x is a set and f(x) is one (`dom-membership'); for a set
;;;     f, f(x) == IOTA(v, [x, v] in f) gives [x, f(x)] in f, so DOM(f) is a subclass of
;;;     the double union of f: a set.  Decided by f;
;;;   RES(f, B): read as {p in f : NTH(1, p) in B} (library.scm, beside `res-typing'), a
;;;     subclass of f.  Decided by f;
;;;   MATRIX(S): a subclass of TUPLES(TUPLES(S)) (`matrix-membership').  Decided by S;
;;;   ORD-SEGMENT(a): read as {x in ORD : ORD-LT(x, a)}, a subclass of a for an ordinal
;;;     a (`ord-segment-membership', `ord-segment-is-set'); off ORD no axiom constrains
;;;     it and the reading is kept.  Decided by a;
;;;   SUP-ORD(A): the union of the ordinals in A.  Decided by A;
;;;   succ_ORD(a): a u {a}.  Decided by a;
;;;   a registered functoid applied: by its body with the arguments substituted;
;;;   a DEFINED FUNCTION applied (def-constant, def-by-nn/ord-recursion, or an operator
;;;     defined by `def-operator'): by the right-hand sides of its
;;;     defining equations (`pi--defined-fn-values', above).
;;; MAY BE A PROPER CLASS:
;;;   SET, ORD; an untyped bare symbol; COMP; FUN, INJECTION, BIJECTION, PARTIAL-FUN
;;;   with ONE argument (the codomain is free: FUN({0}) holds {[0, x]} for every set x);
;;;   and EVERY OTHER TERM -- an axiomatised constructor (SUM, ESUP, ESUM, INTEGRAL,
;;;   ETIMES, ENTRY, MATOF, ...), an applied record, a registered constant applied.
;;;   Each such contraction owes `(IN value SET)'; a head joins a row above only with
;;;   its reason.
;;; The checker reads the value with its own test (`chk-value-may-be-class?',
;;; rule-checkers-schema.scm), written apart.
(define *pi-proper-class-constants* '(SET ORD))
(define *pi-set-constants* '(NN ZZ QQ RR CC EMPTY-SET RR-STAR RR-POS-STAR POS-INF NEG-INF))
(define *pi-value-set-heads*              ; set or nothing, whatever the arguments
  '(LIST PAIR MAKE-SET NTH LENGTH CHOICE INTERVAL             ; IOTA has a clause of its own (2026-12-16)
    / recip conjugate real-part imag-part magnitude binplus bintimes binneg))
(define *pi-value-arg-heads*              ; a class exactly when an argument may be one
  '(POWER TUPLES UNION INTERSECTION DIFFERENCE COMPLEMENT-IN CARTESIAN))
(define *pi-value-first-arg-heads*        ; decided by the first argument
  '(DOM RES MATRIX ORD-SEGMENT SUP-ORD succ_ORD))
(define *pi-value-codomain-heads*         ; a class when unary; else by the arguments
  '(FUN INJECTION BIJECTION PARTIAL-FUN))

;;; A DEFINED FUNCTION is decided by its defining equations (BVAL, 2026-10-23).  The
;;; equations are the head's characterising axioms in library-definitions (`def-constant',
;;; `def-by-nn-recursion', `def-by-ord-recursion'), or else the one axiom `def-operator'
;;; recorded for the head in `*defined-operators*' (library.scm; GUARDDEF item 5,
;;; 2026-10-24: until then the theorem named HEAD-def, found by building the name), when
;;; it is UNGUARDED (no implication in it: it determines the head everywhere) -- the shape
;;; of an already-registered operator defined later by a quasi-equation (`eplus-def',
;;; `etimes-def', `rpow-def').  Every axiom read must be `definitional' (since GUARDDEF,
;;; 2026-10-24; `primitive' was accepted before) and
;;; must be an equation (= or ==), under universals and guards, whose left-hand side is
;;; either the head applied to as many arguments as the term, or the bare head.  The value
;;; of an applied left-hand side's right-hand side is read with its plain variables bound
;;; to the actual arguments and every occurrence of the head replaced by a FRESH UNTYPED
;;; symbol (so a step `val' that passes the previous value through may be a class); a
;;; bare head equal to R gives the application (R args).  Returns that list of values, or
;;; #f.  Reading: where a guard holds the term IS that value; where none holds the axioms
;;; say nothing and the term is read as undefined.  By induction over a recursion, the
;;; head may be a class only when a base, step or limit value may be one.  Each axiom read
;;; is noted (CERT-KEY-2).
(define (pi--defined-fn-values head args)
  (define (strip e vars)                  ; -> (vars . equation) or #f
    (cond ((and (pair? e) (eq? (car e) 'FORALL) (= (length e) 3) (symbol? (cadr e)))
           (strip (caddr e) (cons (cadr e) vars)))
          ((and (pair? e) (eq? (car e) 'IMPLIES) (= (length e) 3))
           (strip (caddr e) vars))
          ((and (pair? e) (memq (car e) '(= ==)) (= (length e) 3)
                (or (eq? (cadr e) head)
                    (and (pair? (cadr e)) (eq? (car (cadr e)) head) (list? (cadr e))
                         (= (length (cdr (cadr e))) (length args)))))
           (cons vars e))
          (else #f)))
  (define (unguarded? e)
    (cond ((and (pair? e) (eq? (car e) 'FORALL) (= (length e) 3)) (unguarded? (caddr e)))
          ((and (pair? e) (eq? (car e) 'IMPLIES)) #f)
          (else #t)))
  (define (hide-head e)                   ; every (HEAD ...) -> a fresh untyped symbol
    (cond ((not (pair? e)) e)
          ((eq? (car e) head) (generate-uninterned-symbol))
          ((list? e) (map hide-head e))
          (else e)))
  (define (safely thunk)
    (call-with-current-continuation
      (lambda (k) (with-exception-handler (lambda (c) (k #f)) thunk))))
  ;; DEFINITIONAL ONLY (GUARDDEF item 3, 2026-10-24).  A primitive axiom is a shelf
  ;; fact, not a definition: the off-guard reading (a guarded head denotes nothing off
  ;; its guards) is licensed by a defining command, never by the shelf.  The audit
  ;; (scratchpad/GUARDDEF-REPORT.md s.C) found no primitive axiom the row read.
  (define (trusted? nm)
    (and *pi-provenance-of* (eq? (*pi-provenance-of* nm) 'definitional)))
  (let* ((defs  (safely (lambda () (library-definitions *library*))))
         (entry (and (symbol? head) (list? defs) (assq head defs)))
         (axs   (cond ((and entry (pair? (cdr entry))) (cdr entry))
                      ((not (symbol? head)) #f)
                      ;; the axiom `def-operator' recorded for HEAD (GUARDDEF item 5,
                      ;; 2026-10-24); the name HEAD-def is no longer built: a theorem so
                      ;; named and stamped by hand is not a definition
                      (#t (let* ((nm (safely (lambda () (defined-operator-axiom head))))
                                 (f  (and (symbol? nm)
                                          (safely (lambda () (hash-table-ref/default *theorem-table* nm #f))))))
                            (and f (unguarded? f) (list (cons nm f))))))))
    (and axs
         (let loop ((axs axs) (acc '()))
           (if (null? axs)
               (reverse acc)
               (let* ((ax (car axs))
                      (nm (and (pair? ax) (car ax)))
                      (sv (and (symbol? nm) (trusted? nm) (strip (cdr ax) '()))))
                 (if (symbol? nm) (dg-note-read-def! nm))
                 (and sv
                      (let* ((vars (car sv)) (eqn (cdr sv)) (lhs (cadr eqn)))
                        (if (eq? lhs head)
                            (loop (cdr axs) (cons (cons (caddr eqn) args) acc))
                            (let ((binds (let b ((ps (cdr lhs)) (as args) (out '()))
                                           (cond ((null? ps) out)
                                                 ((and (symbol? (car ps)) (memq (car ps) vars)
                                                       (not (assq (car ps) out)))
                                                  (b (cdr ps) (cdr as) (cons (cons (car ps) (car as)) out)))
                                                 (#t (b (cdr ps) (cdr as) out))))))
                              (loop (cdr axs)
                                    (cons (subst-free* binds (hide-head (caddr eqn))) acc))))))))))))

;;; (IOTA v P) whose P has a conjunct that puts v in a class: IN, or a predicate whose definition
;;; does (CC-SERIES-CONVERGES-TO f v).  The guards are those of a comprehension's binder.
(define (pi--iota-confined? t)
  (and (= (length t) 3) (symbol? (cadr t))
       (begin (pi--via-refresh!)
              (pi--via-some (lambda (c) (pi--via-guard-of? (cadr t) c)) (pi--and-conjuncts (caddr t))))
       #t))

(define (pi--value-may-be-class? known t)
  (define (raw e) (if (wff? e) (wff-formula e) e))
  (define (holds? pred)
    (let loop ((es known))
      (cond ((null? es) #f) ((pred (raw (car es))) #t) (else (loop (cdr es))))))
  (define (typed? u)
    (holds? (lambda (f) (and (pair? f) (eq? (car f) 'IN) (= (length f) 3) (equal? (cadr f) u)))))
  (define (functoid-body-of t)            ; the registered functoid's body, arguments in
    (and (pair? t) (symbol? (car t))
         (let ((reg (pi--registry-ref (car t))))
           (and reg (list? reg) (>= (length reg) 2)
                (list? (car reg)) (= (length (car reg)) (length (cdr t)))
                (subst-free* (map cons (car reg) (cdr t)) (cadr reg))))))
  (let may? ((t t) (depth 0))
    (define (any-may? as)
      (let loop ((as as)) (and (pair? as) (or (may? (car as) (+ depth 1)) (loop (cdr as))))))
    (cond
      ((> depth 8) #t)                                   ; too deep to tell: owe it
      ((not (pair? t))
       (and (symbol? t)
            (not (memq t *pi-set-constants*))
            (or (memq t *pi-proper-class-constants*)
                (not (typed? t)))
            #t))
      ((typed? t) #f)                                    ; a member of a class
      ((not (symbol? (car t))) #f)                       ; ((...) args): app-graph
      ((memq (car t) *pi-value-set-heads*) #f)
      ((memq (car t) *pi-arith-total-heads*) #f)
      ((eq? (constant-head? (car t)) 'accessor) #f)      ; (NAME s) -> (NTH k s)
      ((memq (car t) *pi-value-arg-heads*) (any-may? (cdr t)))
      ((memq (car t) *pi-value-codomain-heads*)
       (or (< (length t) 3) (any-may? (cdr t))))
      ((and (memq (car t) *pi-value-first-arg-heads*) (>= (length t) 2))
       (may? (cadr t) (+ depth 1)))
      ((eq? (car t) 'COMP) #t)
      ;; the v with P(v) is an object, and an object may be a proper class (v = ORD): a set only
      ;; when a conjunct of P puts v in a class (2026-12-16)
      ((eq? (car t) 'IOTA) (not (pi--iota-confined? t)))
      ;; NBGSEP: an impredicative SEP / VNB-LAMBDA / BIG-UNION is no NBG class: owe it
      ((and (memq (car t) '(SEP VNB-LAMBDA BIG-UNION)) (= (length t) 4)
            (not (pi--binder-predicative? t))) #t)
      ((and (memq (car t) '(SEP VNB-LAMBDA)) (= (length t) 4)) (may? (caddr t) (+ depth 1)))
      ((and (eq? (car t) 'BIG-UNION) (= (length t) 4))   ; the domain, and the body at its points
       (or (may? (caddr t) (+ depth 1))
           ;; under the binder z is another variable: what is known of an outer z says nothing
           ;; about it (2026-12-16); a member of the domain is a set
           (pi--value-may-be-class? (cons (list 'IN (cadr t) 'SET) (pi--unshadowed (list (cadr t)) known))
                                    (cadddr t))))
      ((and (eq? (car t) 'IMAGE) (= (length t) 3)) (may? (caddr t) (+ depth 1)))
      ((and (eq? (car t) 'IF) (= (length t) 4))
       (or (may? (caddr t) (+ depth 1)) (may? (cadddr t) (+ depth 1))))
      ;; DEFHEAD dh1: the clause `((and (= (length t) 2) (structure-known? (cadr t))) #f)'
      ;; stood here.  It never fired (`find-shape-structure' is not bound in
      ;; system-global-environment), and had it fired it would have read ANY unary head at a known
      ;; structure as a set or nothing -- a def-functoid whose body is ORD among them.  An accessor
      ;; of a structure is the clause `(eq? (constant-head? (car t)) 'accessor)' above.
      ((functoid-body-of t) => (lambda (b) (may? b (+ depth 1))))
      ((pi--defined-fn-values (car t) (cdr t))          ; by its defining equations
       => (lambda (vs) (any-may? vs)))
      ((not (constant-head? (car t))) #f)                ; a variable applied: app-graph
      (#t #t))))                                         ; any other head: owe it

(define (pi--beta-obligation args A)
  (if (= (length args) 1)
      (list 'IN (car args) A)
      (list 'IN (cons 'LIST args) A)))

(define (pi--beta-licensed? asms args A)
  (define (mem? a dom)
    (let ((want (list 'IN a dom)))
      (let loop ((w asms))
        (cond ((null? w) #f)
              ;; asms are wff objects; scope entries are raw formulas
              ((alpha-equiv? (let ((e (car w))) (if (wff? e) (wff-formula e) e))
                             want) #t)
              (else (loop (cdr w)))))))
  ;; componentwise against a CARTESIAN domain: (IN a_i d_i) for every factor.
  (define (componentwise as ds)
    (let loop ((as as) (ds ds))
      (or (null? as)
          (and (mem? (car as) (car ds)) (loop (cdr as) (cdr ds))))))
  (define (cartesian-of? A n)
    (and (pair? A) (eq? (car A) 'CARTESIAN) (= (length (cdr A)) n)))
  (cond ((= (length args) 1)
         (or (mem? (car args) A)
             ;; The TUPLED spelling: one argument that is itself a (LIST a b),
             ;; which is how a fubini-style summand applies a 2-binder lambda
             ;; -- (FF (LIST c j)), triple-entry-proof.scm:55.  Licensed by the
             ;; same componentwise membership as the multi-argument spelling;
             ;; refusing it here while accepting `(FF c j)' would be a
             ;; distinction in the SYNTAX of the application, not in what is
             ;; being reduced.
             (let ((u (car args)))
               (and (pair? u) (eq? (car u) 'LIST)
                    (cartesian-of? A (length (cdr u)))
                    (componentwise (cdr u) (cdr A))))))
        ;; multi-binder: the domain is the CARTESIAN of the factor domains, so
        ;; componentwise membership licenses the tuple.
        ((cartesian-of? A (length args)) (componentwise args (cdr A)))
        (else (mem? (cons 'LIST args) A))))

;;; reduce-lambda-in-expr: parallel beta reduction of any
;;; ((VNB-LAMBDA <bind-spec> A body) arg ...) anywhere in expr.
;;; Single- and multi-binder forms both supported.  Recurses into all subterms.
;;;
;;; `ok?' decides per redex whether it may fire, as (ok? args A).  The bare
;;; one-argument entry point keeps the unguarded behaviour and is for pure TERM
;;; manipulation (the test suite); the kernel rules below always pass a guard.
(define (reduce-lambda-in-expr expr)
  (reduce-lambda-in-expr/guard expr (lambda (args A scope bvars value) #t)))

(define (reduce-lambda-in-expr/guard expr ok?)
  (reduce-lambda-in-expr/scope expr ok? '() '()))

;;; `scope' carries the memberships that hold WHERE THE REDEX SITS, gathered from
;;; enclosing guarded universals.  Without this the guard sees only the context
;;; and refuses redexes under `forall u in A. ... (lam u) ...' -- where u's
;;; membership is a guard IN THE GOAL, not an assumption.  That shape is the
;;; normal one: a driver that unfolds a law and beta-reduces before introducing
;;; the binders (mat-ring-proof's mr-rops does exactly this) has every membership
;;; available and none of them in the context.
;;; The memberships a lambda BINDER contributes inside its own body.  Inside
;;; (VNB-LAMBDA x A body) the variable x ranges over A -- that is what carrying
;;; the domain MEANS, and it is the reading pi-lambda-type! already takes when it
;;; reduces (IN lam (FUN A B)) to (FORALL x (IMPLIES (IN x A) (IN body B))).
;;; Multi-binder: the domain is a CARTESIAN, so componentwise.
;;;
;;; What this licenses is reduction UNDER a binder, which needs congruence:
;;; (VNB-LAMBDA x A b1) and (VNB-LAMBDA x A b2) are the same term when b1 = b2
;;; for every x in A.  Under the graph reading of the lambda -- the reading the
;;; domain-carrying repair is built on, and the one lam-t enforces -- that is
;;; immediate, since the two terms then have the same graph.  It is NOT an extra
;;; axiom about arbitrary function equality: the domains must be the same term,
;;; because `mem?' below matches the membership formula up to alpha only.
;;; The domain is read OUTSIDE the binder: a name of the binder that is free in it is another,
;;; outer variable, and "x in A(x)" with one x inside and one outside says nothing that can be
;;; written down.  Such a membership is dropped (2026-12-16); until then the body was given it and a
;;; redex was contracted off its domain.  One reading for all binders: `pi--binder-domain-scope'.
(define (pi--binder-scope bind-spec A) (pi--binder-domain-scope bind-spec A))

;;; THE SHADOWING RULE (2026-09-20, batch 11-C).  `scope' and the sequent's
;;; ASSUMPTIONS both speak about the variables in scope AT THE ROOT of the
;;; formula.  Under a binder that re-binds one of those names the same formula
;;; is about a DIFFERENT variable and may license nothing there.  Until this was
;;; written the walker carried both straight through every binder, and
;;;
;;;   forall u in NN. forall u in ZZ. (lambda z_ in NN. z_)(u) = u
;;;
;;; -- FALSE, the lambda being undefined at u = -1 -- beta-reduced to
;;; `u = u' on the strength of the OUTER guard, closed by `rfl', and installed
;;; `modulo 0' with inference checking on; FALSITY followed in twenty lines
;;; (scratchpad/binder-gate/exploit-falsity.scm).  It is the BIG-UNION
;;; local-context hole of the same morning, one storey down, in a kernel rule.
;;;
;;; `bvars' is the list of variables bound between the root and the point the
;;; walk has reached.  Going down, the scope entries they shadow are dropped;
;;; at the licence test the guard drops the ASSUMPTIONS they shadow (see
;;; pi-lambda-beta!).  The OBLIGATION obeys the same rule: `(IN u A)' posted in
;;; the parent's context, with `u' bound HERE, is not the proposition the redex
;;; owes -- it is a formula about the outer `u', which an assumption of that
;;; name would then discharge.  Such a redex is left UNREDUCED instead.
(define (pi--bspec-vars bs)
  (cond ((symbol? bs) (list bs))
        ((and (pair? bs) (eq? (car bs) 'LIST)) (filter symbol? (cdr bs)))
        (else '())))

(define (pi--mentions-any? vars e)
  (and (pair? vars)
       (let ((fvs (free-vars e)))
         (any (lambda (v) (memq v fvs)) vars))))

;;; The formulas of FS that say nothing about a variable bound at the point of
;;; use.  FS may hold raw formulas (scope) or wff records (assumptions).
(define (pi--unshadowed bvars fs)
  (if (null? bvars)
      fs
      (filter (lambda (f)
                (not (pi--mentions-any? bvars (if (wff? f) (wff-formula f) f))))
              fs)))

(define (reduce-lambda-in-expr/scope expr ok? scope bvars)
  (define (reduce-lambda-in-expr e) (reduce-lambda-in-expr/scope e ok? scope bvars))
  ;; Descending under a binder: drop what its variables shadow, add what they grant.
  (define (reduce-under vs extra e)
    (reduce-lambda-in-expr/scope e ok?
                                 (append extra (pi--unshadowed vs scope))
                                 (append vs bvars)))
  ;; the body of (VNB-LAMBDA bs A .) is walked with bs's memberships added
  (define (reduce-in-body bs A e)
    (reduce-under (pi--bspec-vars bs) (pi--binder-scope bs A) e))
  (define (ok?* args A value) (ok? args A scope bvars value))   ; value: the reduct (2026-10-01)
  ;; NBGSEP: an impredicative lambda's redex is never contracted (left standing,
  ;; like an unlicensed one): its graph is not an NBG class.
  (define (lam-ok?* lam args A value)
    (and (pi--binder-predicative? lam) (ok?* args A value)))
  (cond
    ;; (FORALL v (IMPLIES (IN v A) body)) -- v's membership holds inside body.
    ((and (pair? expr) (eq? (car expr) 'FORALL) (= (length expr) 3)
          (pair? (caddr expr)) (eq? (car (caddr expr)) 'IMPLIES)
          (= (length (caddr expr)) 3)
          (let ((h (cadr (caddr expr))))
            (and (pair? h) (eq? (car h) 'IN) (eq? (cadr h) (cadr expr)))))
     (let* ((v    (cadr expr))
            (imp  (caddr expr))
            (hyp  (cadr imp))
            (body (caddr imp)))
       ;; the guard and the body are BOTH under the binder: v shadows there.
       (list 'FORALL v
             (list 'IMPLIES (reduce-under (list v) '() hyp)
                   (reduce-under (list v) (list hyp) body)))))
    ((not (pair? expr)) expr)
    ;; ((VNB-LAMBDA x body) arg)  — single-binder, single-arg.
    ((and (pair? (car expr))
          (eq? (caar expr) 'VNB-LAMBDA)
          (= (length (car expr)) 4)
          (symbol? (cadar expr))
          (= (length expr) 2))
     (let* ((x    (cadar expr))
            (A    (caddr (car expr)))
            (body (reduce-in-body (cadar expr) (caddr (car expr))
                                  (cadddr (car expr))))
            (arg  (reduce-lambda-in-expr (cadr expr))))
       (let ((value (subst-free x arg body)))
       (if (lam-ok?* (car expr) (list arg) A value)
           value
           ;; not licensed: leave the redex alone, but still normalise inside it
           (list (list 'VNB-LAMBDA x A body) arg)))))
    ;; ((VNB-LAMBDA (LIST p) A body) (LIST q))  — the ONE-ENTRY binder (the user's
    ;; decision, option (3), 2026-10-15).  (LIST p) destructures a 1-TUPLE, as
    ;; (LIST x y) destructures a pair, so the lambda applied to the 1-tuple [q]
    ;; contracts to body[p := q] -- never p := [q].  Applied to anything that is
    ;; not, as written, a literal one-entry LIST there is no contraction, as for
    ;; n >= 2, whose (f [a, b]) is not contracted either.  The licence is the
    ;; argument's: (IN (LIST q) A), or componentwise q in A1 over a literal
    ;; (CARTESIAN A1) (pi--beta-licensed?'s tupled spelling).  Until 2026-10-15
    ;; the n >= 2 branch below took n = 1 too, reading (f [q]) as p := [q] while
    ;; lam-t and the beta scope read p as the ENTRY: FALSITY, META-9-REPORT.md.
    ((and (pair? (car expr))
          (eq? (caar expr) 'VNB-LAMBDA)
          (= (length (car expr)) 4)
          (pair? (cadar expr))
          (eq? (car (cadar expr)) 'LIST)
          (= (length (cadar expr)) 2)
          (symbol? (cadr (cadar expr)))
          (= (length expr) 2)
          (pair? (cadr expr)) (list? (cadr expr))
          (eq? (car (cadr expr)) 'LIST)
          (= (length (cadr expr)) 2))
     (let* ((p     (cadr (cadar expr)))
            (A     (caddr (car expr)))
            (body  (reduce-in-body (cadar expr) A (cadddr (car expr))))
            (arg   (reduce-lambda-in-expr (cadr expr)))      ; still (LIST q*)
            (value (subst-free p (cadr arg) body)))
       (if (lam-ok?* (car expr) (list arg) A value)
           value
           (list (list 'VNB-LAMBDA (cadar expr) A body) arg))))
    ;; ((VNB-LAMBDA (LIST x1 ... xn) body) arg1 ... argn)  — multi-binder, parallel,
    ;; n >= 2 (the one-entry binder is the case above).
    ((and (pair? (car expr))
          (eq? (caar expr) 'VNB-LAMBDA)
          (= (length (car expr)) 4)
          (pair? (cadar expr))
          (eq? (car (cadar expr)) 'LIST)
          (pair? (cddr (cadar expr)))
          (= (length (cdr (cadar expr))) (length (cdr expr))))
     (let* ((bvars  (cdr (cadar expr)))
            (body   (reduce-in-body (cadar expr) (caddr (car expr))
                                    (cadddr (car expr))))
            (args   (map reduce-lambda-in-expr (cdr expr)))
            (avoids (cons body args))
            (fresh  (map (lambda (bv) (apply fresh-var bv avoids)) bvars))
            ;; First rename bvars -> fresh; then substitute fresh -> args.
            ;; Freshness guarantees no later subst rewrites an earlier insertion.
            (renamed (fold-left (lambda (b pair)
                                  (subst-free (car pair) (cdr pair) b))
                                body
                                (map cons bvars fresh)))
            (final   (fold-left (lambda (b pair)
                                  (subst-free (car pair) (cdr pair) b))
                                renamed
                                (map cons fresh args))))
       (if (lam-ok?* (car expr) args (caddr (car expr)) final)
           final
           (cons (list 'VNB-LAMBDA (cadar expr) (caddr (car expr)) body) args))))
    ;; The domain-carrying binders, all of shape (H v A body) with A OUTSIDE the
    ;; binder's scope (SEP, BIG-UNION, VNB-LAMBDA -- whatever *binder-shapes*
    ;; declares `domain' or `lambda'): a lambda sitting in the goal as a term
    ;; rather than in operator position, a separation, an indexed union.  Inside
    ;; the body the bound variable is in A, so a redex there is licensed by that.
    ;; Each is extensional over its domain -- {v in A : p}, UNION_{v in A} b and
    ;; the lambda's graph all depend on the body only through its values on A --
    ;; so reducing under the binder leaves the same term.  Without this case the
    ;; walker descends through the generic branch below and drops the membership
    ;; on the floor.  DRIVEN FROM *binder-shapes* since 2026-09-20: a binder
    ;; declared there and forgotten here is what `binder-walker-audit' now fails
    ;; on, and this walker has no second list to forget it in.
    ((and (symbol? (car expr)) (memq (binder-shape (car expr)) '(domain lambda))
          (= (length expr) 4))
     (list (car expr) (cadr expr)
           (reduce-lambda-in-expr (caddr expr))
           (reduce-in-body (cadr expr) (caddr expr) (cadddr expr))))
    ;; The simple binders (H v body): an UNGUARDED FORALL, FORSOME, IOTA, COMP.
    ;; They grant nothing, but they SHADOW, and until 2026-09-20 they were not
    ;; here at all -- the generic branch below carried the outer scope and the
    ;; context under them.  See THE SHADOWING RULE above.
    ((and (symbol? (car expr)) (eq? 'simple (binder-shape (car expr)))
          (= (length expr) 3) (symbol? (cadr expr)))
     (list (car expr) (cadr expr)
           (reduce-under (list (cadr expr)) '() (caddr expr))))
    (else
     (cons (reduce-lambda-in-expr (car expr))
           (map reduce-lambda-in-expr (cdr expr))))))

;; No second list: the walker asks `binder-shape' (expressions.scm) which heads
;; bind and with what shape, so a binder added to *binder-shapes* is handled
;; here with no edit -- and shadows the scope and the context, as it must.
(declare-binder-walker! 'reduce-lambda-in-expr/scope 'from-binder-shapes)

;;; A term or formula given to a builder goes into the sequents: each builder takes a copy of its own
;;; (expressions.scm, own-copy), so that no list in a proof is a list of the caller (2026-12-17).
(define (with-own-copies builder) (lambda (sqn . args) (apply builder sqn (map own-copy args))))
(set! pi-antecedent-inference! (with-own-copies pi-antecedent-inference!))
(set! pi-weaken! (with-own-copies pi-weaken!))
(set! pi-cut! (with-own-copies pi-cut!))
(set! pi-instantiate! (with-own-copies pi-instantiate!))
(set! pi-spec! (with-own-copies pi-spec!))
(set! pi-exists-witness! (with-own-copies pi-exists-witness!))
(set! pi-backchain! (with-own-copies pi-backchain!))
(set! pi-detach! (with-own-copies pi-detach!))
(set! pi-eq-subst! (with-own-copies pi-eq-subst!))
(set! pi-if-true! (with-own-copies pi-if-true!))
(set! pi-if-false! (with-own-copies pi-if-false!))
(set! pi-theorem-assumption! (with-own-copies pi-theorem-assumption!))
(set! pi-cartesian-elim! (with-own-copies pi-cartesian-elim!))
(set! pi-tuples-elim! (with-own-copies pi-tuples-elim!))
(set! pi-union-intro! (with-own-copies pi-union-intro!))
(set! pi-union-elim! (with-own-copies pi-union-elim!))
(set! pi-intersection-elim! (with-own-copies pi-intersection-elim!))
(set! pi-sep-mem-elim! (with-own-copies pi-sep-mem-elim!))
(set! pi-comp-mem-elim! (with-own-copies pi-comp-mem-elim!))
(set! pi-big-union-mem-intro! (with-own-copies pi-big-union-mem-intro!))
(set! pi-big-union-mem-elim! (with-own-copies pi-big-union-mem-elim!))
(set! pi-iota-def! (with-own-copies pi-iota-def!))
(set! pi-iota-in-elim! (with-own-copies pi-iota-in-elim!))
(set! pi-lambda-beta-hyp! (with-own-copies pi-lambda-beta-hyp!))
