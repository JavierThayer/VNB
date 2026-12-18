;;; rule-checkers-schema.scm -- checkers for the thirteen `schema' kernel operations
;;;
;;; THE POINT.  `dg-apply-rule!' records the name of an operation and the
;;; hypothesis sequents it is handed; until 2026-09-20 it checked nothing, so a
;;; caller that built the wrong hypotheses recorded a valid-looking inference.
;;; A CHECKER verifies a finished inference: given the rule tag, the hypothesis
;;; sequents and the conclusion sequent, it decides whether the hypotheses are
;;; the ones the named operation prescribes.  It returns #t to accept, or a
;;; STRING giving the reason to refuse.
;;;
;;; INDEPENDENCE.  A checker states the rule as a RELATION between the
;;; conclusion and the hypotheses and tests the relation.  Nothing here calls a
;;; `pi-*!' procedure or reuses its code -- not even `reduce-lambda-in-expr',
;;; which is the beta rules' builder: the contraction used below (`rcs--dev')
;;; is written again, in this file, from the definition of beta reduction.  Only
;;; the expression layer is used: `alpha-equiv?', `free-vars', `subst-free',
;;; `subst-free*', and the sequent accessors.
;;;
;;; The context helpers (`chk-asms', `chk-goal', `chk-mem?', `chk-subset?',
;;; `chk-set=?', `chk-minus', `chk-every') are the shared ones at the head of
;;; rule-checkers-logic.scm, so THIS FILE MUST LOAD AFTER THAT ONE.
;;;
;;; ASSUMPTION LISTS ARE COMPARED AS SETS, up to alpha-equivalence.  The order
;;; of a context is presentation, not meaning: `context-add-assumption' conses
;;; on the front and skips a formula the context already holds, so the order and
;;; the multiplicity of a context are artefacts of the path taken to it.  Every
;;; comparison below therefore goes through `chk-set=?'.
;;;
;;; WHAT IS NOT RE-CHECKED (policy, recorded here so it is visible):
;;;   * the beta rules' OBLIGATION policy.  A redex whose licence -- the
;;;     argument's membership in the lambda's domain -- is not evident fires
;;;     anyway and owes `(IN u A)' as an extra hypothesis.  The checker demands
;;;     that every contracted redex be EITHER licensed by the context and the
;;;     binders it sits under OR accompanied by that obligation; it does not
;;;     demand that the kernel's choice between the two match its own.
;;;     REDEXES ARE CONTRACTED INNERMOST FIRST, and a redex's licence is judged
;;;     on its argument IN THE FORM IT HAS AFTER the redexes inside it have
;;;     been contracted -- see the beta section below.
;;;   * `iota-in-elim' IS checked for its premise (the context must establish
;;;     that the description denotes), but only by the two evident shapes -- an
;;;     assumption `(IN t X)' or an equation naming t.  The structure-accessor
;;;     path of `asm-establishes-defined?' cannot apply to an IOTA term (it
;;;     wants a one-argument application), so nothing is lost.
;;;
;;; The thirteen operations, each with the relation enforced:
;;;
;;;   sep-sethood          G => SEP(x,A,p) in SET        <=  G => A in SET
;;;   sep-mem-intro        G => y in SEP(x,A,p)          <=  G => y in A ; G => p[x:=y]
;;;   sep-mem-elim         y in SEP(x,A,p) consumed; context gains y in A, p[x:=y]
;;;   comp-mem-intro       G => y in COMP(x,p)           <=  G => y in SET ; G => p[x:=y]
;;;   comp-mem-elim        y in COMP(x,p) consumed; context gains y in SET, p[x:=y]
;;;                        (both: p PREDICATIVE -- every binder in p confined to
;;;                        sets; NBG comprehension, since 2026-10-15)
;;;   big-union-sethood    G => BIG-UNION(z,A,b) in SET  <=  G => A in SET ;
;;;                                                          G => forall v in A. b[z:=v] in SET
;;;   big-union-mem-intro  G => x in BIG-UNION(z,A,b)    <=  G => w in A ; G => x in b[z:=w]
;;;   big-union-mem-elim   x in BIG-UNION(z,A,b) consumed; context gains e in A and
;;;                        x in b[z:=e] for an eigenvariable e fresh for everything else
;;;   iota-def             G => C  <=  G => exists-unique x. p ; G, p[x:=IOTA(x,p)] => C
;;;   iota-in-elim         G => C  <=  G, p[x:=IOTA(x,p)] => C, the context establishing
;;;                        that IOTA(x,p) denotes
;;;   lambda-type          G => VNB-LAMBDA(bs,A,b) in FUN(A,B)  <=  G => the pointwise
;;;                        typing ; G => A in SET, the lambda's declared domain being
;;;                        the FUN's domain
;;;   lambda-beta          G => C  <=  G => C', C' obtained from C by contracting
;;;                        redexes innermost first, each contracted redex's
;;;                        argument (after its own inner contractions) licensed
;;;                        by the context or owed as `(IN u A)' (+ obligations)
;;;   lambda-beta-hyp      the same contraction on one cited assumption (+ obligations)
;;;
;;; Written for batch 10 (10-B).  `else' is deliberately not used in any `cond'
;;; below: it is shadowed in the per-file load environment.

;;; -----------------------------------------------------------------------
;;; Sequent access and set comparison of contexts
;;;
;;; A checker is handed hypothesis SEQUENTS and a conclusion that may be a
;;; sequent or the sequent NODE the inference goes into; both are accepted.
;;; Formulas are compared raw, as `alpha-equiv?' requires.

(define (rcs--sequent-of s)
  (cond ((sequent? s) s)
        ((sequent-node? s) (sequent-node-sequent s))
        (#t (error "rule-checkers-schema: not a sequent" s))))

(define (rcs--asms s) (chk-asms (rcs--sequent-of s)))
(define (rcs--goal s) (chk-goal (rcs--sequent-of s)))

;;; The context with every alpha-copy of F removed (what
;;; `context-remove-assumption' does).
(define (rcs--drop f fs) (chk-minus fs (list f)))

(define (rcs--same-asms? s1 s2) (chk-set=? (rcs--asms s1) (rcs--asms s2)))

;;; Is V free in none of EXPRS?
(define (rcs--fresh-for? v exprs)
  (chk-every (lambda (e) (not (memq v (free-vars e)))) exprs))

;;; Shape tests for the three binder-carrying class terms.
(define (rcs--sep?  t) (and (pair? t) (eq? (car t) 'SEP)       (= (length t) 4) (symbol? (cadr t))))
(define (rcs--comp? t) (and (pair? t) (eq? (car t) 'COMP)      (= (length t) 3) (symbol? (cadr t))))
(define (rcs--bu?   t) (and (pair? t) (eq? (car t) 'BIG-UNION) (= (length t) 4) (symbol? (cadr t))))
(define (rcs--in?   f) (and (pair? f) (eq? (car f) 'IN) (= (length f) 3)))

;;; -----------------------------------------------------------------------
;;; SEPARATION  SEP(x, A, p) = { x in A | p }

;;; sep-sethood:  Gamma => SEP(x,A,p) in SET   from   Gamma => A in SET.
(define (rcs-sep-sethood rule hyps concl)
  (let ((g (rcs--goal concl)))
    (cond
      ((not (= (length hyps) 1)) "sep-sethood: expects exactly one hypothesis")
      ((not (and (rcs--in? g) (eq? (caddr g) 'SET) (rcs--sep? (cadr g))))
       "sep-sethood: the conclusion is not (IN (SEP x A p) SET)")
      ((not (rcs--binder-nbg? (cadr g))) (rcs--binder-reason "sep-sethood" (cadr g)))
      ((not (rcs--same-asms? (car hyps) concl))
       "sep-sethood: the hypothesis does not keep the conclusion's assumptions")
      ((not (alpha-equiv? (rcs--goal (car hyps)) (list 'IN (caddr (cadr g)) 'SET)))
       "sep-sethood: the hypothesis is not (IN A SET) for the separation's own domain A")
      (#t #t))))

;;; The two membership-INTRODUCTION rules differ only in the first subgoal, so
;;; they share one relation: goal (IN y C), C a binder term; first hypothesis
;;; the DOMAIN obligation, second the BODY at y.
(define (rcs--mem-intro-check tag hyps concl shape? domain-goal body-at)
  (let ((g (rcs--goal concl)))
    (cond
      ((not (= (length hyps) 2))
       (string-append tag ": expects exactly two hypotheses"))
      ((not (and (rcs--in? g) (shape? (caddr g))))
       (string-append tag ": the conclusion is not a membership in a term of that form"))
      ((not (and (rcs--same-asms? (car hyps) concl) (rcs--same-asms? (cadr hyps) concl)))
       (string-append tag ": a hypothesis does not keep the conclusion's assumptions"))
      ((not (alpha-equiv? (rcs--goal (car hyps)) (domain-goal (cadr g) (caddr g))))
       (string-append tag ": the first hypothesis is not the domain membership"))
      ((not (alpha-equiv? (rcs--goal (cadr hyps)) (body-at (cadr g) (caddr g))))
       (string-append tag ": the second hypothesis is not the body at the member"))
      (#t #t))))

;;; The two membership-ELIMINATION rules likewise: one hypothesis, same goal,
;;; the cited membership consumed and two formulas gained.
(define (rcs--mem-elim-check tag hyps concl shape? gains)
  (cond
    ((not (= (length hyps) 1)) (string-append tag ": expects exactly one hypothesis"))
    ((not (alpha-equiv? (rcs--goal (car hyps)) (rcs--goal concl)))
     (string-append tag ": the hypothesis changes the goal"))
    (#t
     (let ((gamma  (rcs--asms concl))
           (gamma* (rcs--asms (car hyps))))
       (let loop ((fs gamma))
         (cond
           ((null? fs)
            (string-append tag ": no assumption of the eliminated form yields the hypothesis' context"))
           ((let ((f (car fs)))
              (and (rcs--in? f) (shape? (caddr f))
                   (chk-set=? gamma*
                               (append (gains (cadr f) (caddr f))
                                       (rcs--drop f gamma)))))
            #t)
           (#t (loop (cdr fs)))))))))

;;; sep-mem-intro: y in SEP(x,A,p)  from  y in A  and  p[x:=y].
(define (rcs-sep-mem-intro rule hyps concl)
  (let ((g (rcs--goal concl)))
    (if (and (rcs--in? g) (rcs--sep? (caddr g)) (not (rcs--binder-nbg? (caddr g))))
        (rcs--binder-reason "sep-mem-intro" (caddr g))
        (rcs--mem-intro-check "sep-mem-intro" hyps concl rcs--sep-nbg?
          (lambda (y subj) (list 'IN y (caddr subj)))
          (lambda (y subj) (subst-free (cadr subj) y (cadddr subj)))))))

;;; sep-mem-elim: the assumption y in SEP(x,A,p) is consumed and the context
;;; gains y in A and p[x:=y].
(define (rcs-sep-mem-elim rule hyps concl)
  (rcs--mem-elim-check "sep-mem-elim" hyps concl rcs--sep-nbg?    ; NBGSEP: predicative only
    (lambda (y subj)
      (list (list 'IN y (caddr subj))
            (subst-free (cadr subj) y (cadddr subj))))))

;;; -----------------------------------------------------------------------
;;; COMPREHENSION  COMP(x, p) = { x | p }.  Members of a class are sets, so the
;;; domain obligation is sethood.

;;; NBG COMPREHENSION (the user's decision (i), 2026-10-15).  VNB is von
;;; Neumann-Bernays: a COMP is admitted only when its condition is PREDICATIVE,
;;; i.e. quantifies over sets only.  The relation, stated here from its
;;; definition (the builder, primitive-inferences.scm, has its own test):
;;; collect EVERY binder node of the condition, at any depth; the condition is
;;; predicative iff each of them is confined --
;;;   (FORALL v (IMPLIES A B))  some conjunct of A is (IN v C);
;;;   (FORSOME v B)             some conjunct of B is (IN v C);
;;;   SEP / BIG-UNION / VNB-LAMBDA / a functoid's bindings: confined by their
;;;                             domain; a nested COMP's variable: a set;
;;;   IOTA                      never (its uniqueness clause quantifies over
;;;                             every class).
;;; A member of any class is a set, so a confined variable ranges over sets.

;;; The first element of L satisfying PRED, or #f.
(define (rcs--first pred l)
  (cond ((null? l) #f) ((pred (car l)) (car l)) (#t (rcs--first pred (cdr l)))))

;;; The flat conjunct list of F (binary ANDs).
(define (rcs--and-leaves f)
  (let loop ((todo (list f)) (out '()))
    (cond ((null? todo) out)
          ((let ((g (car todo))) (and (pair? g) (eq? (car g) 'AND) (= (length g) 3)))
           (loop (cons (cadr (car todo)) (cons (caddr (car todo)) (cdr todo))) out))
          (#t (loop (cdr todo) (cons (car todo) out))))))

;;; Every FORALL / FORSOME / IOTA node of E, in pre-order.
(define (rcs--quantifier-nodes e)
  (cond ((functoid? e)
         (append (apply append (map rcs--quantifier-nodes (map cdr (functoid-bindings e))))
                 (rcs--quantifier-nodes (functoid-body e))))
        ((not (pair? e)) '())
        (#t (let ((here (if (memq (car e) '(FORALL FORSOME IOTA)) (list e) '()))
                  (below (let kids ((xs e) (acc '()))
                           (if (pair? xs)
                               (kids (cdr xs) (append acc (rcs--quantifier-nodes (car xs))))
                               acc))))
              (append here below)))))

;;; NBGSEP (the user's decision (ii), 2026-10-24, option (b) of the proposal):
;;; the relation gains two clauses, here as in COMP's builder test, stated again
;;; from their definition --
;;;   (b)1 a DEFERRED guard confines.  A universal node (FORALL v B) is confined
;;;        when, reading B down its implicational spine (through universals that do
;;;        not rebind v and through the consequents of IMPLIES), one of the
;;;        antecedents met has (IN v C) among its conjuncts.  An existential node
;;;        (FORSOME v B) is confined when, reading B down its conjunctive spine
;;;        (through existentials that do not rebind v and through both sides of
;;;        AND), one leaf met is (IN v C).  A proper class v makes that guard false,
;;;        so the node's instance at v is vacuous (universal) or false (existential).
;;;   (b)2 an IOTA node (IOTA v B) is confined when (IN v C) is one of B's
;;;        top-level conjuncts.
;;; VIAGAP (2026-10-29): a predicate guard confines when the predicate's definition
;;; forces its argument into a class; the guards are listed below.

;;; VIAGAP (2026-10-29; VIAGAP-REPORT.md s.1), stated here again from the definition
;;; and sharing no procedure with the builder.  A GUARD of v is
;;;   G1 (IN v C);  G2 (P .. v ..) at a confining position of P;
;;;   G3 (IN s C) with v a list component of s;
;;;   G4 (= s t) with v a list component of s or t, or v = s with t a list term,
;;;      or v = t with s a list term.
;;; A confining position of P: P's definiens (a definitional / primitive defining IFF)
;;; has a guard of that parameter among the leaves of its conjunctive spine (through
;;; AND, FORSOME not rebinding it, and OR when both disjuncts have one), or a primitive
;;; axiom  forall x. P(x) => G  has (IN x_i C) among G's conjuncts.  The relation also
;;; reads every DEFINED HEAD of the condition: each of its definientia (def-functoid
;;; body; defining IFF; defining equation of a constant) must pass in turn.

;;; -- the checker's own index of definientia, rebuilt when the definitions change
;;; (the counter is the one macetes.scm's register-provenance! bumps).
(define rcs--df-table (make-strong-eqv-hash-table))     ; head -> ((name kind params body) ..)
(define rcs--cl-table (make-strong-eqv-hash-table))     ; head -> ((arity pos ..) ..)
(define rcs--df-stamp 'none)
(define rcs--memo-stamp 'none)
(define rcs--verdicts (make-strong-eqv-hash-table))
(define rcs--confs (make-strong-eqv-hash-table))
(define rcs--lists (make-strong-eqv-hash-table))
(define rcs--lterms (make-strong-eqv-hash-table))
(define rcs--not-heads '(AND OR NOT IMPLIES IFF FORALL FORSOME IOTA IN = == < <= SEP COMP
                         BIG-UNION VNB-LAMBDA LIST IF TRUTH FALSITY))

(define (rcs--prov name) (hash-table-ref/default *provenance* name 'asserted))

;;; F as FORALL-prefix and matrix: (vars . matrix), vars outermost first.
(define (rcs--prefix f)
  (if (and (pair? f) (eq? (car f) 'FORALL) (= (length f) 3) (symbol? (cadr f)))
      (let ((r (rcs--prefix (caddr f)))) (cons (cons (cadr f) (car r)) (cdr r)))
      (cons '() f)))

;;; ARGS are distinct variables, and exactly the variables VS.
(define (rcs--params-ok? args vs)
  (and (= (length args) (length vs))
       (let ok ((as args))
         (or (null? as)
             (and (symbol? (car as)) (memq (car as) vs) (not (memq (car as) (cdr as))) (ok (cdr as)))))))

;;; The axiom F of a head H that it applies (2026-12-15), stated here again: its matrix under the
;;; leading universals and hypotheses, each call (H a ..) read as (IF a ..) -- the recursive
;;; value, which neither offends nor guards.  #f when F has no call of H.
(define (rcs--applied-body h f)
  (define (calls? e) (and (pair? e) (or (eq? (car e) h) (calls? (car e)) (calls? (cdr e)))))
  (define (blank e)
    (if (pair? e)
        (cons (if (and (eq? (car e) h) (list? e)) 'IF (blank (car e))) (blank (cdr e)))
        e))
  (define (matrix f)
    (cond ((and (pair? f) (eq? (car f) 'FORALL) (= (length f) 3) (symbol? (cadr f))) (matrix (caddr f)))
          ((and (pair? f) (eq? (car f) 'IMPLIES) (= (length f) 3))
           (list 'AND (blank (cadr f)) (matrix (caddr f))))
          (#t (blank f))))
  (and (calls? f) (matrix f)))

(define (rcs--index-definitions!)
  (set! rcs--df-table (make-strong-eqv-hash-table))
  (set! rcs--cl-table (make-strong-eqv-hash-table))
  (hash-table-walk *theorem-table*
    (lambda (name f)
      (let ((prov (rcs--prov name)))
        ;; a `-rev' companion defines nothing (F-W1-1)
        (if (and (memq prov '(definitional primitive)) (pair? f) (not (rev-companion-source name)))
            (let* ((pm (rcs--prefix f)) (vs (car pm)) (m (cdr pm)))
              (define (lhs-head) (and (pair? m) (= (length m) 3) (pair? (cadr m)) (car (cadr m))))
              (cond ((and (eq? (car m) 'IFF) (symbol? (lhs-head)) (not (memq (lhs-head) rcs--not-heads))
                          (rcs--params-ok? (cdr (cadr m)) vs))
                     (hash-table-set! rcs--df-table (lhs-head)
                       (cons (list name 'pred (cdr (cadr m)) (caddr m))
                             (hash-table-ref/default rcs--df-table (lhs-head) '()))))
                    ((and (eq? (car m) 'IFF) (= (length m) 3) (structure-class-membership? (cadr m) vs))   ; 2026-12-16
                     (hash-table-set! rcs--df-table (caddr (cadr m))
                       (cons (list name 'const '() (caddr m))
                             (hash-table-ref/default rcs--df-table (caddr (cadr m)) '()))))
                    ((and (eq? prov 'primitive) (eq? (car m) 'IMPLIES) (symbol? (lhs-head))
                          (not (memq (lhs-head) rcs--not-heads)) (rcs--params-ok? (cdr (cadr m)) vs))
                     (let* ((args (cdr (cadr m)))
                            (cs (rcs--and-leaves (caddr m)))
                            (pos (let count ((i 1) (as args))
                                   (cond ((null? as) '())
                                         ((rcs--first (lambda (c) (and (rcs--in? c) (eq? (cadr c) (car as)))) cs)
                                          (cons i (count (+ i 1) (cdr as))))
                                         (#t (count (+ i 1) (cdr as)))))))
                       (if (pair? pos)
                           (hash-table-set! rcs--cl-table (lhs-head)
                             (cons (cons (length args) pos) (hash-table-ref/default rcs--cl-table (lhs-head) '()))))))
                    (#t 'skip)))))))
  ;; constants: the defining equation def-constant recorded (library-definitions)
  (for-each
   (lambda (entry)
     (if (and (pair? entry) (symbol? (car entry)) (not (memq (car entry) rcs--not-heads)))
         (for-each
          (lambda (ax)
            (let ((f (and (pair? ax) (symbol? (car ax)) (hash-table-ref/default *theorem-table* (car ax) #f))))
              (if (and (pair? f) (memq (rcs--prov (car ax)) '(definitional primitive))
                       (not (assq (car ax) (hash-table-ref/default rcs--df-table (car entry) '()))))   ; an IFF, read above
                  (let ((body (if (and (memq (car f) '(= ==)) (= (length f) 3) (eq? (cadr f) (car entry)))
                                  (caddr f)
                                  (rcs--applied-body (car entry) f))))
                    (if body
                        (hash-table-set! rcs--df-table (car entry)
                          (cons (list (car ax) 'const '() body)
                                (hash-table-ref/default rcs--df-table (car entry) '()))))))))
          (cdr entry))))
   (append (map (lambda (p) (list (car p) (list (cdr p)))) *defined-operators*)
           (let ((d (library-definitions *library*))) (if (list? d) d '())))))

(define (rcs--sync!)
  (let ((d (list *pi-via-generation* (hash-table-size *functoid-registry*))))
    (if (not (equal? d rcs--df-stamp))
        (begin (rcs--index-definitions!) (set! rcs--df-stamp d)))
    (let ((m (list d (hash-table-size *theorem-table*))))
      (if (not (equal? m rcs--memo-stamp))
          (begin (set! rcs--verdicts (make-strong-eqv-hash-table))
                 (set! rcs--confs (make-strong-eqv-hash-table))
                 (set! rcs--lists (make-strong-eqv-hash-table))
                 (set! rcs--lterms (make-strong-eqv-hash-table))
                 (set! rcs--memo-stamp m))))))

(define (rcs--functoid-def h)                 ; (params body) of a def-functoid, or #f
  (let ((e (hash-table-ref/default *functoid-registry* h #f)))
    (and (pair? e) (list? (car e)) (pair? (cdr e)) (list (car e) (cadr e)))))

;;; Every definiens of H, as (kind params body); table rows whose formula is no
;;; longer installed under that name are dropped.
(define (rcs--definientia h)
  (let ((fd (rcs--functoid-def h))
        (rows (rcs--keep (lambda (row) (hash-table-ref/default *theorem-table* (car row) #f))
                         (hash-table-ref/default rcs--df-table h '()))))
    (append (if fd (list (cons 'term fd)) '()) (map cdr rows))))

(define (rcs--keep pred l)
  (cond ((null? l) '()) ((pred (car l)) (cons (car l) (rcs--keep pred (cdr l)))) (#t (rcs--keep pred (cdr l)))))

(define (rcs--head? x)
  (and (symbol? x) (not (memq x rcs--not-heads))
       (or (rcs--functoid-def x) (pair? (hash-table-ref/default rcs--df-table x '()))
           (lost-definition? x))
       #t))

;;; list terms (G4) and list components (G3, G4)
(define (rcs--list-term? t)
  (cond ((not (pair? t)) #f)
        ((eq? (car t) 'LIST) #t)
        ((not (symbol? (car t))) #f)
        (#t (let ((m (hash-table-ref/default rcs--lterms (car t) '?)))
              (if (boolean? m) m
                  (begin (hash-table-set! rcs--lterms (car t) #f)
                         (let ((v (let ((fd (rcs--functoid-def (car t))))
                                    (if (and fd (rcs--list-term? (cadr fd))) #t #f))))
                           (hash-table-set! rcs--lterms (car t) v)
                           v)))))))

(define (rcs--listed-positions f)        ; parameters of def-functoid F that its body lists
  (let ((m (hash-table-ref/default rcs--lists f '?)))
    (if (not (eq? m '?)) m
        (begin (hash-table-set! rcs--lists f '())
               (let ((v (let ((fd (rcs--functoid-def f)))
                          (if fd
                              (let count ((i 1) (ps (car fd)))
                                (cond ((null? ps) '())
                                      ((rcs--component? (car ps) (cadr fd)) (cons i (count (+ i 1) (cdr ps))))
                                      (#t (count (+ i 1) (cdr ps)))))
                              '()))))
                 (hash-table-set! rcs--lists f v)
                 v)))))

(define (rcs--component? v t)
  (and (pair? t) (list? t)
       (if (eq? (car t) 'LIST)
           (and (rcs--first (lambda (a) (or (eq? a v) (rcs--component? v a))) (cdr t)) #t)
           (and (symbol? (car t)) (rcs--functoid-def (car t))
                (let ((pos (rcs--listed-positions (car t))))
                  (let scan ((i 1) (as (cdr t)))
                    (cond ((null? as) #f)
                          ((and (memv i pos) (or (eq? (car as) v) (rcs--component? v (car as)))) #t)
                          (#t (scan (+ i 1) (cdr as))))))))))

;;; the confining positions of P: ((arity pos ..) ..)
(define (rcs--confining p)
  (let ((m (hash-table-ref/default rcs--confs p '?)))
    (if (not (eq? m '?)) m
        (begin
          (hash-table-set! rcs--confs p '())
          (let ((v (append
                    (hash-table-ref/default rcs--cl-table p '())
                    (rcs--keep pair?
                      (map (lambda (d)
                             (if (eq? (car d) 'pred)
                                 (let ((pos (let count ((i 1) (ps (cadr d)))
                                              (cond ((null? ps) '())
                                                    ((rcs--exists-spine-guards? (car ps) (caddr d))
                                                     (cons i (count (+ i 1) (cdr ps))))
                                                    (#t (count (+ i 1) (cdr ps)))))))
                                   (if (pair? pos) (cons (length (cadr d)) pos) '()))
                                 '()))
                           (rcs--definientia p))))))
            (hash-table-set! rcs--confs p v)
            v)))))

(define (rcs--guard-of? v f)
  (and (pair? f) (list? f)
       (case (car f)
         ((IN) (and (= (length f) 3) (or (eq? (cadr f) v) (rcs--component? v (cadr f)))))
         ((=)  (and (= (length f) 3)
                    (or (rcs--component? v (cadr f)) (rcs--component? v (caddr f))
                        (and (eq? (cadr f) v) (rcs--list-term? (caddr f)))
                        (and (eq? (caddr f) v) (rcs--list-term? (cadr f))))))
         (else
          (and (symbol? (car f)) (not (memq (car f) rcs--not-heads))
               (let ((k (length (cdr f))))
                 (let scan ((i 1) (as (cdr f)))
                   (cond ((null? as) #f)
                         ((and (eq? (car as) v)
                               (rcs--first (lambda (c) (and (= (car c) k) (memv i (cdr c))))
                                           (rcs--confining (car f))))
                          #t)
                         (#t (scan (+ i 1) (cdr as)))))))))))

;;; the existential / definiens spine: AND, FORSOME not rebinding v, OR with both sides
(define (rcs--exists-spine-guards? v b)
  (cond ((and (pair? b) (eq? (car b) 'FORSOME) (= (length b) 3) (symbol? (cadr b)) (not (eq? (cadr b) v)))
         (rcs--exists-spine-guards? v (caddr b)))
        ((and (pair? b) (eq? (car b) 'AND) (= (length b) 3))
         (or (rcs--exists-spine-guards? v (cadr b)) (rcs--exists-spine-guards? v (caddr b))))
        ((and (pair? b) (eq? (car b) 'OR) (= (length b) 3))
         (and (rcs--exists-spine-guards? v (cadr b)) (rcs--exists-spine-guards? v (caddr b))))
        (#t (rcs--guard-of? v b))))

;;; the antecedents met on the implicational spine of B, for the variable V; a
;;; final (NOT A) contributes A (forall v. not A  is  forall v. A => FALSITY)
(define (rcs--forall-spine-antecedents v b)
  (let loop ((b b) (out '()))
    (cond ((and (pair? b) (eq? (car b) 'FORALL) (= (length b) 3) (symbol? (cadr b))
                (not (eq? (cadr b) v)))
           (loop (caddr b) out))
          ((and (pair? b) (eq? (car b) 'IMPLIES) (= (length b) 3))
           (loop (caddr b) (cons (cadr b) out)))
          ((and (pair? b) (eq? (car b) 'NOT) (= (length b) 2))
           (cons (cadr b) out))
          (#t out))))

(define (rcs--quantifier-confined? q)
  (and (= (length q) 3) (symbol? (cadr q))
       (let ((v (cadr q)) (b (caddr q)))
         (case (car q)
           ((FORALL)
            (and (rcs--first (lambda (a) (rcs--first (lambda (c) (rcs--guard-of? v c))
                                                     (rcs--and-leaves a)))
                             (rcs--forall-spine-antecedents v b))
                 #t))
           ((FORSOME) (and (rcs--exists-spine-guards? v b) #t))
           ((IOTA)
            (and (rcs--first (lambda (c) (rcs--guard-of? v c)) (rcs--and-leaves b)) #t))
           (else #f)))))

;;; every symbol occurring in E (functoid records through bindings and body)
(define (rcs--symbols-of e)
  (let collect ((e e) (acc '()))
    (cond ((symbol? e) (if (memq e acc) acc (cons e acc)))
          ((functoid? e)
           (collect (functoid-body e) (collect (map cdr (functoid-bindings e)) acc)))
          ((pair? e) (collect (cdr e) (collect (car e) acc)))
          (#t acc))))

;;; The first offender of E: an unconfined binder node, or (VIA h inner) for a
;;; defined head of E whose definientia do not all pass; #f when E passes.
(define (rcs--offender e)
  (or (rcs--first (lambda (q) (not (rcs--quantifier-confined? q))) (rcs--quantifier-nodes e))
      (let scan ((hs (reverse (rcs--symbols-of e))))
        (cond ((null? hs) #f)
              ((and (rcs--head? (car hs)) (rcs--head-verdict (car hs)))
               => (lambda (inner) (list 'VIA (car hs) inner)))
              (#t (scan (cdr hs)))))))

;;; #f when every definiens of the head H passes, else the offender; a head met
;;; again while its verdict is being computed is (CYCLE h).
(define (rcs--head-verdict h)
  (let ((m (hash-table-ref/default rcs--verdicts h '?)))
    (if (not (eq? m '?)) m
        (begin
          (hash-table-set! rcs--verdicts h (list 'CYCLE h))
          (let ((v (if (lost-definition? h)          ; unknown: impredicative (2026-12-16)
                       (list 'CYCLE h)
                       (let each ((ds (rcs--definientia h)))
                         (cond ((null? ds) #f)
                               ((rcs--offender (caddr (car ds))) => (lambda (o) o))
                               (#t (each (cdr ds))))))))
            (hash-table-set! rcs--verdicts h v)
            v)))))

;;; The first binder node of the condition of the COMP term T that is not
;;; confined to sets (or (VIA h ..) for a defined head that fails), or #f.
;;; Verdicts on condition objects are remembered (weakly, by eq?) while the memo stamp holds.
(define rcs--seen (make-key-weak-eqv-hash-table))
(define rcs--seen-stamp #f)
(define (rcs--offender-cached e)
  (rcs--sync!)
  (if (not (eq? rcs--seen-stamp rcs--memo-stamp))
      (begin (set! rcs--seen (make-key-weak-eqv-hash-table)) (set! rcs--seen-stamp rcs--memo-stamp)))
  (if (not (pair? e))
      (rcs--offender e)
      (let ((m (hash-table-ref/default rcs--seen e '?)))
        (if (not (eq? m '?)) m
            (let ((v (rcs--offender e))) (hash-table-set! rcs--seen e v) v)))))
(define (rcs--comp-unconfined-binder t)
  (rcs--offender-cached (caddr t)))

;; A new binder head must be taught to rcs--quantifier-nodes (binder-walker-audit).
(declare-binder-walker! 'rcs--quantifier-nodes
                        '(FORALL FORSOME IOTA COMP SEP BIG-UNION VNB-LAMBDA))

(define (rcs--comp-nbg? t) (and (rcs--comp? t) (not (rcs--comp-unconfined-binder t))))

;;; NBGSEP: the set-building binders -- SEP(x, A, p), BIG-UNION(z, A, b),
;;; VNB-LAMBDA(bs, A, b) -- are admitted only with a PREDICATIVE condition / body,
;;; by the relation above (each binder node of p / b confined).  The domain A lies
;;; outside the binder and is not read.
(define (rcs--binder-unconfined t)
  (and (pair? t) (memq (car t) '(SEP BIG-UNION VNB-LAMBDA)) (= (length t) 4)
       (rcs--offender-cached (cadddr t))))

(define (rcs--binder-nbg? t) (not (rcs--binder-unconfined t)))
(define (rcs--sep-nbg? t) (and (rcs--sep? t) (rcs--binder-nbg? t)))
(define (rcs--bu-nbg? t)  (and (rcs--bu? t) (rcs--binder-nbg? t)))

(define (rcs--offender-text b)
  (case (car b)
    ((VIA) (string-append "the defined head " (symbol->string (cadr b))
                          ", whose definition has " (rcs--offender-text (caddr b))))
    ((CYCLE) (string-append "a definitional cycle through " (symbol->string (cadr b))))
    (else (if (and (eq? (car b) 'IOTA) (not (symbol? (cadr b))))
              "an IOTA"
              (string-append "an unconfined " (symbol->string (car b)) " "
                             (if (symbol? (cadr b)) (symbol->string (cadr b)) "?"))))))

(define (rcs--binder-reason tag t)
  (let ((b (rcs--binder-unconfined t)))
    (string-append tag ": NBG -- the " (symbol->string (car t))
                   (if (eq? (car t) 'SEP) " condition" " body")
                   " has a binder not confined to sets, " (rcs--offender-text b))))

(define (rcs--nbg-reason tag t)
  (let ((b (rcs--comp-unconfined-binder t)))
    (string-append tag ": NBG comprehension -- the COMP condition has a binder not confined to sets, "
                   (if (and (eq? (car b) 'IOTA) (= (length b) 3))
                       "an IOTA"
                       (rcs--offender-text b)))))

(define (rcs-comp-mem-intro rule hyps concl)
  (let ((g (rcs--goal concl)))
    (if (and (rcs--in? g) (rcs--comp? (caddr g)) (not (rcs--comp-nbg? (caddr g))))
        (rcs--nbg-reason "comp-mem-intro" (caddr g))
        (rcs--mem-intro-check "comp-mem-intro" hyps concl rcs--comp-nbg?
          (lambda (y subj) (list 'IN y 'SET))
          (lambda (y subj) (subst-free (cadr subj) y (caddr subj)))))))

(define (rcs--comp-gains y subj)
  (list (list 'IN y 'SET)
        (subst-free (cadr subj) y (caddr subj))))

(define (rcs-comp-mem-elim rule hyps concl)
  (let ((v (rcs--mem-elim-check "comp-mem-elim" hyps concl rcs--comp-nbg? rcs--comp-gains)))
    (if (eq? v #t)
        #t
        ;; refused: name the binder when the inference is a comp-mem-elim of an
        ;; impredicative COMP, otherwise give the shape reason
        (let ((bad (and (= (length hyps) 1)
                        (let ((gamma* (rcs--asms (car hyps))))
                          (rcs--first (lambda (f)
                                      (and (rcs--in? f) (rcs--comp? (caddr f))
                                           (not (rcs--comp-nbg? (caddr f)))
                                           (chk-set=? gamma*
                                                      (append (rcs--comp-gains (cadr f) (caddr f))
                                                              (rcs--drop f (rcs--asms concl))))))
                                    (rcs--asms concl))))))
          (if (pair? bad)
              (rcs--nbg-reason "comp-mem-elim" (caddr bad))
              v)))))

;;; -----------------------------------------------------------------------
;;; BIG-UNION  BIG-UNION(z, A, b) = union over z in A of b

;;; big-union-sethood: A is a set and every member of the family is a set.
;;; The second hypothesis is read back as a guarded universal over a variable v
;;; that must not be captured by A: its body is b with z renamed to v.
(define (rcs-big-union-sethood rule hyps concl)
  (let ((g (rcs--goal concl)))
    (cond
      ((not (= (length hyps) 2)) "big-union-sethood: expects exactly two hypotheses")
      ((not (and (rcs--in? g) (eq? (caddr g) 'SET) (rcs--bu? (cadr g))))
       "big-union-sethood: the conclusion is not (IN (BIG-UNION z A body) SET)")
      ((not (rcs--binder-nbg? (cadr g))) (rcs--binder-reason "big-union-sethood" (cadr g)))
      ((not (and (rcs--same-asms? (car hyps) concl) (rcs--same-asms? (cadr hyps) concl)))
       "big-union-sethood: a hypothesis does not keep the conclusion's assumptions")
      (#t
       (let* ((subj (cadr g))
              (z    (cadr subj))
              (A    (caddr subj))
              (body (cadddr subj))
              (h2   (rcs--goal (cadr hyps))))
         (cond
           ((not (alpha-equiv? (rcs--goal (car hyps)) (list 'IN A 'SET)))
            "big-union-sethood: the first hypothesis is not (IN A SET)")
           ((not (and (pair? h2) (eq? (car h2) 'FORALL) (= (length h2) 3)
                      (symbol? (cadr h2))
                      (let ((imp (caddr h2)))
                        (and (pair? imp) (eq? (car imp) 'IMPLIES) (= (length imp) 3)
                             (rcs--in? (cadr imp)) (eq? (cadr (cadr imp)) (cadr h2))
                             (rcs--in? (caddr imp)) (eq? (caddr (caddr imp)) 'SET)))))
            "big-union-sethood: the second hypothesis is not  forall v. v in _ => _ in SET")
           (#t
            (let* ((v   (cadr h2))
                   (imp (caddr h2))
                   (dom (caddr (cadr imp)))
                   (bod (cadr (caddr imp))))
              (cond
                ((constant-symbol? v)                      ; KREPAIR: SET itself, ...
                 "big-union-sethood: the universal's variable is a constant, hence free in the context")
                ((not (alpha-equiv? dom A))
                 "big-union-sethood: the universal is not guarded by the union's own domain A")
                ((not (rcs--fresh-for? v (list A)))       ; z itself too: A is read outside the union (2026-12-16)
                 "big-union-sethood: the universal's variable is captured by the domain A")
                ;; 2026-09-24 (gap 2): v must not be free in the family's body
                ;; either.  With v free in b and v /= z, the universal binds that
                ;; v too, so the hypothesis speaks of a different family.  The
                ;; old test accepted  BIG-UNION(z, NN, v) in SET  from  NN in SET
                ;; and  forall v. v in NN => v in SET  (both provable); v is free
                ;; nowhere else, so it generalises, and at v := SET the union over
                ;; the nonempty NN of the constant family SET is SET: SET in SET.
                ((not (or (eq? v z) (rcs--fresh-for? v (list body))))
                 "big-union-sethood: the universal's variable is free in the family's body, which it would capture")
                ((not (alpha-equiv? bod (subst-free z v body)))
                 "big-union-sethood: the universal's body is not the family's body at v")
                (#t #t))))))))))

;;; big-union-mem-intro: the witness is read off the first hypothesis, which is
;;; its membership in A; the second places x in the family's body at it.
(define (rcs-big-union-mem-intro rule hyps concl)
  (let ((g (rcs--goal concl)))
    (cond
      ((not (= (length hyps) 2)) "big-union-mem-intro: expects exactly two hypotheses")
      ((not (and (rcs--in? g) (rcs--bu? (caddr g))))
       "big-union-mem-intro: the conclusion is not (IN x (BIG-UNION z A body))")
      ((not (rcs--binder-nbg? (caddr g))) (rcs--binder-reason "big-union-mem-intro" (caddr g)))
      ((not (and (rcs--same-asms? (car hyps) concl) (rcs--same-asms? (cadr hyps) concl)))
       "big-union-mem-intro: a hypothesis does not keep the conclusion's assumptions")
      (#t
       (let* ((x    (cadr g))
              (subj (caddr g))
              (z    (cadr subj))
              (A    (caddr subj))
              (body (cadddr subj))
              (h1   (rcs--goal (car hyps))))
         (cond
           ((not (and (rcs--in? h1) (alpha-equiv? (caddr h1) A)))
            "big-union-mem-intro: the first hypothesis is not a membership in the union's domain A")
           ((not (chk-object-term? (cadr h1)))       ; FREF, 2026-10-29 (rule-checkers-logic.scm)
            "big-union-mem-intro: the witness is not an OBJECT term (a head-only symbol or a record outside head position)")
           ((not (alpha-equiv? (rcs--goal (cadr hyps))
                               (list 'IN x (subst-free z (cadr h1) body))))
            "big-union-mem-intro: the second hypothesis is not (IN x body[z := witness])")
           (#t #t)))))))

;;; big-union-mem-elim: the membership is consumed and the context gains
;;; e in A and x in body[z:=e] for an EIGENVARIABLE e, which must be free in
;;; nothing else -- not in the surviving context, the goal, A, body or x.
(define (rcs-big-union-mem-elim rule hyps concl)
  (cond
    ((not (= (length hyps) 1)) "big-union-mem-elim: expects exactly one hypothesis")
    ((not (alpha-equiv? (rcs--goal (car hyps)) (rcs--goal concl)))
     "big-union-mem-elim: the hypothesis changes the goal")
    (#t
     (let* ((goal   (rcs--goal concl))
            (gamma  (rcs--asms concl))
            (gamma* (rcs--asms (car hyps))))
       (let loop ((fs gamma) (why "big-union-mem-elim: no assumption of the eliminated form yields the hypothesis' context"))
         (cond
           ((null? fs) why)
           ((not (and (rcs--in? (car fs)) (rcs--bu-nbg? (caddr (car fs)))))   ; NBGSEP: predicative only
            (loop (cdr fs) why))
           (#t
            (let* ((f    (car fs))
                   (x    (cadr f))
                   (subj (caddr f))
                   (z    (cadr subj))
                   (A    (caddr subj))
                   (body (cadddr subj))
                   (rest (rcs--drop f gamma)))
              ;; the eigenvariable is whatever the new membership in A names
              (let try ((cands gamma*) (bad #f))
                (cond
                  ((null? cands)
                   (loop (cdr fs) (or bad why)))
                  ((not (and (rcs--in? (car cands)) (symbol? (cadr (car cands)))
                             (alpha-equiv? (caddr (car cands)) A)
                             (chk-set=? gamma*
                                         (cons (car cands)
                                               (cons (list 'IN x (subst-free z (cadr (car cands)) body))
                                                     rest)))))
                   (try (cdr cands) bad))
                  ((or (constant-symbol? (cadr (car cands)))      ; KREPAIR
                       (not (rcs--fresh-for? (cadr (car cands))
                                             (cons goal (cons A (cons body (cons x rest)))))))
                   (try (cdr cands)
                        "big-union-mem-elim: the eigenvariable is not fresh -- it is a constant, hence free in the context, or it occurs free in the context, the goal, or the family"))
                  (#t (dg-note-eigenvariable! (cadr (car cands))) #t)))))))))))

;;; -----------------------------------------------------------------------
;;; IOTA  (IOTA x p) = the unique x such that p

;;; iota-def: the existence-and-uniqueness obligation, and the main branch with
;;; the defining property granted.  The description is recovered from the first
;;; hypothesis, which is written out as
;;;     FORSOME x. p AND (FORALL y. p[x:=y] => x = y)
;;; with y fresh for p.
(define (rcs-iota-def rule hyps concl)
  (cond
    ((not (= (length hyps) 2)) "iota-def: expects exactly two hypotheses")
    ((not (rcs--same-asms? (car hyps) concl))
     "iota-def: the existence obligation does not keep the conclusion's assumptions")
    ((not (alpha-equiv? (rcs--goal (cadr hyps)) (rcs--goal concl)))
     "iota-def: the main branch changes the goal")
    (#t
     (let ((ex (rcs--goal (car hyps))))
       (cond
         ((not (and (pair? ex) (eq? (car ex) 'FORSOME) (= (length ex) 3) (symbol? (cadr ex))
                    (let ((c (caddr ex))) (and (pair? c) (eq? (car c) 'AND) (= (length c) 3)))))
          "iota-def: the first hypothesis is not an existence obligation FORSOME x. p AND uniqueness")
         (#t
          (let* ((x    (cadr ex))
                 (conj (caddr ex))
                 (p    (cadr conj))
                 (uniq (caddr conj)))
            (cond
              ((not (and (pair? uniq) (eq? (car uniq) 'FORALL) (= (length uniq) 3)
                         (symbol? (cadr uniq))
                         (let ((imp (caddr uniq)))
                           (and (pair? imp) (eq? (car imp) 'IMPLIES) (= (length imp) 3)))))
               "iota-def: the second conjunct is not a universal implication")
              (#t
               (let* ((y   (cadr uniq))
                      (imp (caddr uniq)))
                 (cond
                   ((eq? y x) "iota-def: the uniqueness variable is the description's own variable")
                   ((not (rcs--fresh-for? y (list p)))
                    "iota-def: the uniqueness variable is free in the property p")
                   ((not (alpha-equiv? (cadr imp) (subst-free x y p)))
                    "iota-def: the uniqueness antecedent is not p at the second witness")
                   ((not (alpha-equiv? (caddr imp) (list '= x y)))
                    "iota-def: the uniqueness consequent is not the equation x = y")
                   ((not (chk-set=? (rcs--asms (cadr hyps))
                                     (cons (subst-free x (list 'IOTA x p) p) (rcs--asms concl))))
                    "iota-def: the main branch does not gain exactly the defining property p[x := IOTA(x,p)]")
                   (#t #t))))))))))))

;;; Does the context establish that T denotes?  A true atomic formula is strict,
;;; so an assumption (IN t X) or an equation naming t says that t denotes.
(define (rcs--context-defines? gamma t)
  (let loop ((fs gamma))
    (and (pair? fs)
         (or (let ((f (car fs)))
               (and (pair? f)
                    (or (and (eq? (car f) 'IN) (= (length f) 3) (alpha-equiv? (cadr f) t))
                        (and (eq? (car f) '=) (= (length f) 3)
                             (or (alpha-equiv? (cadr f) t) (alpha-equiv? (caddr f) t))))))
             (loop (cdr fs))))))

;;; Every IOTA subterm of E, outermost first.
(define (rcs--iota-subterms e)
  (let walk ((e e) (acc '()))
    (cond ((not (pair? e)) acc)
          ((and (eq? (car e) 'IOTA) (= (length e) 3) (symbol? (cadr e)))
           (walk (caddr e) (cons e acc)))
          (#t (let loop ((xs e) (acc acc))
                (if (null? xs) acc (loop (cdr xs) (walk (car xs) acc))))))))

;;; iota-in-elim: the context already says the description denotes, so the
;;; defining property is granted.  One hypothesis, same goal, exactly the
;;; property added.
(define (rcs-iota-in-elim rule hyps concl)
  (cond
    ((not (= (length hyps) 1)) "iota-in-elim: expects exactly one hypothesis")
    ((not (alpha-equiv? (rcs--goal (car hyps)) (rcs--goal concl)))
     "iota-in-elim: the hypothesis changes the goal")
    (#t
     (let* ((gamma  (rcs--asms concl))
            (gamma* (rcs--asms (car hyps)))
            (added  (let loop ((fs gamma*) (acc '()))
                      (cond ((null? fs) (reverse acc))
                            ((chk-mem? (car fs) gamma) (loop (cdr fs) acc))
                            (#t (loop (cdr fs) (cons (car fs) acc)))))))
       (cond
         ((not (chk-subset? gamma gamma*))
          "iota-in-elim: the hypothesis drops an assumption")
         ((null? added)
          ;; the property was already in the context: the sequent is unchanged
          #t)
         ((not (= (length added) 1))
          "iota-in-elim: the hypothesis adds more than the defining property")
         (#t
          (let ((d (car added)))
            (let loop ((ts (rcs--iota-subterms d)) (why "iota-in-elim: the added assumption is not p[x := IOTA(x,p)] for any description in it"))
              (cond
                ((null? ts) why)
                ((not (alpha-equiv? d (subst-free (cadr (car ts)) (car ts) (caddr (car ts)))))
                 (loop (cdr ts) why))
                ((not (rcs--context-defines? gamma (car ts)))
                 (loop (cdr ts)
                       "iota-in-elim: nothing in the context establishes that the description denotes"))
                (#t #t))))))))))

;;; -----------------------------------------------------------------------
;;; VNB-LAMBDA: typing

;;; The pointwise typing subgoal, read BACK.  For a single binder it is
;;;     forall v. v in A => body[x:=v] in B
;;; and for a binder list against a CARTESIAN domain one guarded universal per
;;; factor, in order, with the typed body innermost.  Each v must be fresh (it
;;; may be the binder itself, unrenamed) and the domains must be the factors of
;;; the lambda's own domain.
;;; Returns #t or a reason.
(define (rcs--lambda-typing-ok? f bvars doms body B)
  (define all-doms doms)
  (let loop ((f f) (bvars bvars) (doms doms) (vs '()))
    (cond
      ((null? bvars)
       ;; vs holds the (binder . quantified variable) pairs, in reverse order
       (let ((b* (subst-free* (reverse vs) body)))
         (if (alpha-equiv? f (list 'IN b* B))
             #t
             "lambda-type: the typed body is not the lambda's body at the quantified variables")))
      ((not (and (pair? f) (eq? (car f) 'FORALL) (= (length f) 3) (symbol? (cadr f))
                 (let ((imp (caddr f)))
                   (and (pair? imp) (eq? (car imp) 'IMPLIES) (= (length imp) 3)
                        (rcs--in? (cadr imp)) (eq? (cadr (cadr imp)) (cadr f))))))
       "lambda-type: the typing hypothesis is not a guarded universal for every binder")
      ((not (alpha-equiv? (caddr (cadr (caddr f))) (car doms)))
       "lambda-type: a guard is not the corresponding factor of the lambda's domain")
      ;; The quantifier binds in every guard from here on and in the codomain, and the lambda
      ;; does not: its variable must be free in none of them, the lambda's own name included, and
      ;; must differ from the earlier ones (2026-12-16).
      ((not (and (rcs--fresh-for? (cadr f) (cons B all-doms))
                 (not (memq (cadr f) (map cdr vs)))
                 (or (eq? (cadr f) (car bvars)) (rcs--fresh-for? (cadr f) (list body)))))
       "lambda-type: a quantified variable is not fresh for the lambda's domain, body and codomain")
      (#t (loop (caddr (caddr f)) (cdr bvars) (cdr doms)
                (cons (cons (car bvars) (cadr f)) vs))))))

(define (rcs-lambda-type rule hyps concl)
  (let ((g (rcs--goal concl)))
    (cond
      ((not (memv (length hyps) '(2 3))) "lambda-type: expects two hypotheses, or three with the owed  Gamma => B = B")
      ((not (and (rcs--in? g)
                 (let ((subj (cadr g)) (cls (caddr g)))
                   (and (pair? subj) (eq? (car subj) 'VNB-LAMBDA) (= (length subj) 4)
                        (pair? cls) (eq? (car cls) 'FUN) (= (length cls) 3)))))
       "lambda-type: the conclusion is not (IN (VNB-LAMBDA bs A body) (FUN A B))")
      ((not (and (rcs--same-asms? (car hyps) concl) (rcs--same-asms? (cadr hyps) concl)))
       "lambda-type: a hypothesis does not keep the conclusion's assumptions")
      ((not (rcs--binder-nbg? (cadr g))) (rcs--binder-reason "lambda-type" (cadr g)))
      ;; K1FIX (2026-11-19, the user's decision): FUN is strict in its codomain B and the
      ;; conclusion certifies B, which the typing hypothesis does not (over an empty domain it holds
      ;; for every B).  B is certified defined in the context, or the third hypothesis is the owed
      ;; Gamma => B = B.  Without it: FALSITY modulo 0 at A = EMPTY-SET (K1FIX K1-4).
      ((and (= (length hyps) 3)
            (not (chk-owed-eq-of? (caddr hyps) concl (caddr (caddr g)))))
       "lambda-type: the third hypothesis is not the owed definedness sequent  Gamma => B = B  of the codomain")
      ((and (= (length hyps) 2) (not (chk-elim-certified? concl (caddr (caddr g)))))
       "lambda-type: the codomain B is not certified defined in the context, and no definedness sequent  B = B  is owed")
      (#t
       (let* ((subj (cadr g))
              (cls  (caddr g))
              (bs   (cadr subj))
              (A    (cadr cls))
              (B    (caddr cls))
              (body (cadddr subj)))
         (cond
           ;; THE SOUNDNESS CONDITION: the domain the term declares is the
           ;; domain the FUN claims.  Without it one lambda types into FUN(A,B)
           ;; for every A.
           ((not (alpha-equiv? (caddr subj) A))
            "lambda-type: the lambda's declared domain is not the FUN's domain")
           ((not (alpha-equiv? (rcs--goal (cadr hyps)) (list 'IN A 'SET)))
            "lambda-type: the second hypothesis is not the sethood of the domain (IN A SET)")
           ((symbol? bs)
            (rcs--lambda-typing-ok? (rcs--goal (car hyps)) (list bs) (list A) body B))
           ((and (pair? bs) (eq? (car bs) 'LIST) (pair? (cdr bs))
                 (pair? A) (eq? (car A) 'CARTESIAN)
                 (= (length (cdr bs)) (length (cdr A))))
            (rcs--lambda-typing-ok? (rcs--goal (car hyps)) (cdr bs) (cdr A) body B))
           (#t "lambda-type: the binder list does not match a CARTESIAN domain factor for factor")))))))

;;; -----------------------------------------------------------------------
;;; VNB-LAMBDA: beta
;;;
;;; THE RELATION.  The conclusion's formula C and the hypothesis' formula C'
;;; are related when
;;;
;;;   C' is REACHABLE from C by a sequence of contractions, each taken at a
;;;   position of the term reached so far, and each either LICENSED where it
;;;   sits or OWED as one of the obligation hypotheses;
;;;
;;; a term a contraction CREATES may be contracted in its turn, under the same
;;; two conditions, judged where the created redex sits.  It is verified by
;;; walking C and C' in parallel: where they agree there is nothing to check;
;;; where they differ, C's side must be a redex, and the term it contracts to
;;; -- body and arguments AS THEY STAND -- must itself be related to C''s side.
;;; The contraction is computed here (`rcs--contract'), from the definition of
;;; beta reduction, not from the kernel's reducer.
;;;
;;; ONE LAYER WAS NOT ENOUGH (12-I, 2026-09-20).  Until today the relation
;;; offered each redex two readings, body and arguments either untouched or
;;; fully developed, and nothing between.  The kernel's walk is GUARDED, so it
;;; produces neither extreme: for the summand `finsum-reindex-ag' builds,
;;; (z in T |-> f(phi(z))) with f and phi both lambdas, applied at a point, it
;;; contracts phi(z) -- licensed by the binder's own domain -- leaves f(...)
;;; alone, since the obligation that redex would owe names the bound z, and
;;; then contracts the outer redex, carrying the half-contracted body with it.
;;; That is a PARTIAL development, and a sound inference was being refused
;;; ("the hypothesis' goal is not the goal with redexes contracted", 12-E).
;;; Reachability covers it, and covers the redexes a contraction creates, with
;;; no licence weakened: every step of the sequence carries the scope and the
;;; bound variables of the position it is taken at, and is licensed or owed
;;; there.  The search is bounded by FUEL and refuses when it runs out.
;;;
;;; The SCOPE is carried down, exactly as the meaning of the rule requires: a
;;; redex under `forall v in A. ...' or inside the body of a binder over A knows
;;; that its bound variable lies in A.  That is what licenses reducing there.
;;;
;;; INNERMOST FIRST, AND THE LICENCE IS ABOUT THE TERM, NOT ITS SPELLING.
;;; Contraction is a bottom-up pass: the arguments of a redex are contracted
;;; before the redex itself, so what is substituted for the binder is the
;;; argument's CONTRACTED form, and the membership that licenses the step is
;;; that form's.  Example (qq-field-is-field, 2026-09-20):
;;;
;;;   (VNB-LAMBDA [x_,y_] CARTESIAN(QQ,QQ) x_*y_)
;;;      (a_, (VNB-LAMBDA x_ DIFFERENCE(QQ,SINGLETON(0)) RECIP(x_))(a_))
;;;
;;; The outer redex's second argument is itself a redex; it contracts to
;;; `RECIP(a_)', and it is `RECIP(a_) in QQ' that the context holds.  Testing
;;; the membership of the argument AS WRITTEN refuses a licensed reduction --
;;; the checker did exactly that until 2026-09-20 and stopped four library
;;; proofs.  Both spellings are therefore accepted, with the soundness argument
;;; beside `rcs--beta-licences-ok?' -- where the developed spelling also brings
;;; the argument's own redexes into the accounting.

(define (rcs--redex-single? e)
  (and (pair? e) (= (length e) 2)
       (pair? (car e)) (eq? (caar e) 'VNB-LAMBDA) (= (length (car e)) 4)
       (symbol? (cadr (car e)))))

;;; n >= 2 binders, applied to n arguments (the spread application).
(define (rcs--redex-multi? e)
  (and (pair? e) (pair? (car e)) (eq? (caar e) 'VNB-LAMBDA) (= (length (car e)) 4)
       (pair? (cadr (car e))) (eq? (car (cadr (car e))) 'LIST)
       (>= (length (cdr (cadr (car e)))) 2)
       (= (length (cdr (cadr (car e)))) (length (cdr e)))))

;;; THE ONE-ENTRY BINDER (the user's decision, option (3), 2026-10-15).  A binder
;;; (LIST p) destructures a 1-TUPLE: the lambda's points are the pairs
;;; <[p], body>, so the redex is the lambda applied to a LITERAL one-entry list
;;; [q], and it contracts to body[p := q].  Applied to any other argument there is
;;; no contraction (as (f [a, b]) is none for a two-entry binder).  The licence
;;; is the argument's, (IN [q] A), or q's componentwise over (CARTESIAN A1): that
;;; is rcs--beta-licensed?'s one-argument case, unchanged.
(define (rcs--redex-one? e)
  (and (pair? e) (= (length e) 2)
       (pair? (car e)) (eq? (caar e) 'VNB-LAMBDA) (= (length (car e)) 4)
       (let ((bs (cadr (car e))) (a (cadr e)))
         (and (pair? bs) (eq? (car bs) 'LIST) (list? bs) (= (length bs) 2) (symbol? (cadr bs))
              (pair? a) (list? a) (eq? (car a) 'LIST) (= (length a) 2)))))

(define (rcs--redex? e) (or (rcs--redex-single? e) (rcs--redex-multi? e) (rcs--redex-one? e)))

;;; The complete development: contract every redex, innermost first, in
;;; parallel.  A redex created BY the substitution is not contracted -- one
;;; pass, which is what "contracting the redexes that are there" means.
(define (rcs--dev e)
  (cond
    ((not (pair? e)) e)
    ((rcs--redex-single? e)
     (subst-free (cadr (car e)) (rcs--dev (cadr e)) (rcs--dev (cadddr (car e)))))
    ((rcs--redex-multi? e)
     (subst-free* (map cons (cdr (cadr (car e))) (map rcs--dev (cdr e)))
                  (rcs--dev (cadddr (car e)))))
    ((rcs--redex-one? e)                                  ; [q] |-> body[p := q]
     (subst-free (cadr (cadr (car e))) (rcs--dev (cadr (cadr e))) (rcs--dev (cadddr (car e)))))
    (#t (cons (rcs--dev (car e)) (map rcs--dev (cdr e))))))

;;; The memberships a binder contributes inside its own body.
;;; The domain is read OUTSIDE the binder: a membership whose class mentions a variable of the
;;; binder speaks of an outer variable of that name and is dropped (2026-12-16).
(define (rcs--binder-scope bs A)
  (rcs--unshadowed-classes
   (rcs--bspec-vars bs)
   (cond ((symbol? bs) (list (list 'IN bs A)))
         ((and (pair? bs) (eq? (car bs) 'LIST)
               (pair? A) (eq? (car A) 'CARTESIAN)
               (= (length (cdr bs)) (length (cdr A))))
          (map (lambda (v d) (list 'IN v d)) (cdr bs) (cdr A)))
         (#t '()))))

(define (rcs--unshadowed-classes vs memberships)
  (if (repeated-name vs)                    ; not a binder: it grants nothing
      '()
      (filter (lambda (m) (not (rcs--mentions-any? vs (caddr m)))) memberships)))

;;; Adding to the scope: the guard AS WRITTEN, and nothing else (2026-12-17).  Until then the guard with its
;;; redexes contracted was added too, on the word that the contractions inside it are accounted for by the
;;; same relation.  They are not when the hypothesis keeps the guard as it was: with
;;;   D = {y in NN : not (lambda x in NN. 0)(1/2) = 0},  which is NN, and D* = {y in NN : not 0 = 0}, empty,
;;; "forall v in D. (lambda z in D*. 5)(v) = 5" was accepted, and FALSITY followed (attack 5, agent CC).
;;; The builder has always passed down the written guard alone.
(define (rcs--scope-add fs scope) (append fs scope))

;;; THE SHADOWING RULE (2026-09-20, batch 11-C).  A scope entry, and an
;;; assumption of the sequent, speak about the variables in scope at the ROOT of
;;; the formula.  Under a binder that re-binds one of those names the same
;;; formula is about another variable and licenses nothing there.  The checker
;;; carried both through every binder, exactly as the kernel's reducer did, so
;;; it verified the inference that made FALSITY derivable:
;;;
;;;   forall u in NN. forall u in ZZ. (lambda z_ in NN. z_)(u) = u
;;;
;;; reduced to `u = u' on the strength of the OUTER guard and was accepted.
;;; `bvars' is the list of variables bound between the root and the redex; the
;;; walk drops the scope entries they shadow, `rcs--unshadowed' drops the
;;; assumptions they shadow at the licence test, and an OBLIGATION naming one of
;;; them excuses nothing -- posted in the parent's context it is a formula about
;;; another variable.
(define (rcs--mentions-any? vars e)
  (and (pair? vars)
       (let ((fvs (free-vars e)))
         (chk-any (lambda (v) (memq v fvs)) vars))))

(define (rcs--unshadowed bvars fs)
  (if (null? bvars)
      fs
      (filter (lambda (f) (not (rcs--mentions-any? bvars f))) fs)))

;;; The variables a bind-spec binds -- a symbol, or (LIST x y ...).
(define (rcs--bspec-vars bs)
  (cond ((symbol? bs) (list bs))
        ((and (pair? bs) (eq? (car bs) 'LIST)) (filter symbol? (cdr bs)))
        (#t '())))

(define (rcs--guarded-forall? e)
  (and (pair? e) (eq? (car e) 'FORALL) (= (length e) 3)
       (let ((imp (caddr e)))
         (and (pair? imp) (eq? (car imp) 'IMPLIES) (= (length imp) 3)
              (rcs--in? (cadr imp)) (eq? (cadr (cadr imp)) (cadr e))))))

;;; Every redex of E, each as `rcs--rx-record' writes it -- the arguments as
;;; spelled and developed, the domain, the scope that holds where it sits, the
;;; variables bound between the root and it, and its own arguments' redexes.
;;; Used to account for the redexes that a contraction consumes or discards:
;;; they are contracted too, and owe their own licences.
;;;
;;; The binder cases are driven from `binder-shape' (expressions.scm), so a head
;;; declared a binder there is one here with no second list to edit.
(define (rcs--collect-redexes e scope bvars)
  (define (under vs extra x)
    (rcs--collect-redexes x
                          (rcs--scope-add extra (rcs--unshadowed vs scope))
                          (append vs bvars)))
  (cond
    ((not (pair? e)) '())
    ((rcs--redex? e)
     (let* ((lam  (car e))
            (bspec (cadr lam))
            (dom  (caddr lam))
            (body (cadddr lam)))
       (cons (rcs--rx-record e scope bvars)
             (append (under (rcs--bspec-vars bspec) (rcs--binder-scope bspec dom) body)
                     (rcs--collect-redexes dom scope bvars)
                     (rcs--collect-list (cdr e) scope bvars)))))
    ((rcs--guarded-forall? e)
     (let* ((v (cadr e)) (imp (caddr e)) (guard (cadr imp)))
       (append (under (list v) '() guard)
               (under (list v) (list guard) (caddr imp)))))
    ((and (symbol? (car e)) (memq (binder-shape (car e)) '(domain lambda))
          (= (length e) 4))
     (append (rcs--collect-redexes (caddr e) scope bvars)     ; the domain is outside
             (under (rcs--bspec-vars (cadr e))
                    (rcs--binder-scope (cadr e) (caddr e))
                    (cadddr e))))
    ((and (symbol? (car e)) (eq? 'simple (binder-shape (car e)))
          (= (length e) 3) (symbol? (cadr e)))
     (under (list (cadr e)) '() (caddr e)))
    (#t (rcs--collect-list e scope bvars))))

(define (rcs--collect-list es scope bvars)
  (let loop ((es es) (acc '()))
    (if (or (not (pair? es)) (null? es))
        acc
        (loop (cdr es) (append acc (rcs--collect-redexes (car es) scope bvars))))))

;;; ONE contraction, at the root of the redex E, with the body and the
;;; arguments AS THEY STAND.  What the substitution creates -- or copies out of
;;; the arguments -- is not contracted here: each such redex is a step of its
;;; own, taken below, at the position where it appears and with the scope and
;;; the bound variables that hold there.
(define (rcs--contract e)
  (cond
    ((rcs--redex-single? e)
     (subst-free (cadr (car e)) (cadr e) (cadddr (car e))))
    ((rcs--redex-multi? e)
     (subst-free* (map cons (cdr (cadr (car e))) (cdr e)) (cadddr (car e))))
    ((rcs--redex-one? e)                                  ; [q] |-> body[p := q]
     (subst-free (cadr (cadr (car e))) (cadr (cadr e)) (cadddr (car e))))
    (#t #f)))

;;; The record of one contraction: the arguments as spelled and as developed
;;; (both spellings may carry the licence -- see `rcs--beta-licences-ok?'), the
;;; lambda's domain, the scope and bound variables where the step is taken, and
;;; the redexes sitting INSIDE the arguments, which the developed spelling of
;;; the licence commits this inference to.
(define (rcs--rx-record e scope bvars)
  (let* ((lam   (car e))
         (dargs (map rcs--dev (cdr e)))
         ;; the VALUE of the contraction, on the developed arguments (2026-10-01)
         (value (cond ((symbol? (cadr lam))
                       (subst-free (cadr lam) (car dargs) (cadddr lam)))
                      ((rcs--redex-one? e)              ; the entry of the 1-tuple
                       (subst-free (cadr (cadr lam)) (cadr (car dargs)) (cadddr lam)))
                      (#t
                       (subst-free* (map cons (cdr (cadr lam)) dargs) (cadddr lam))))))
    (list (cdr e) dargs (caddr lam) scope bvars
          (rcs--collect-list (cdr e) scope bvars)
          value
          (rcs--contract e)                          ; the value on the arguments as written
          lam)))

;;; THE FUEL.  Contraction does not terminate in general -- (\x.x x)(\x.x x) --
;;; and the search backtracks (contract this redex, or walk past it), so the
;;; number of contractions it may take is bounded.  Exhaustion is a REFUSAL
;;; that says so, never an acceptance and never a loop.
(define rcs--beta-fuel-limit 400)

(define (rcs--fuel-new) (vector rcs--beta-fuel-limit #f))

(define (rcs--fuel-take! f)
  (cond ((> (vector-ref f 0) 0) (vector-set! f 0 (- (vector-ref f 0) 1)) #t)
        (#t (vector-set! f 1 #t) #f)))

(define (rcs--fuel-spent? f) (vector-ref f 1))

;;; rcs--beta-match: is H reachable from C by contractions?  Returns the list
;;; of the contractions taken, each as `rcs--rx-record' writes it, or #f.  At
;;; each node the search tries the contraction FIRST and the parallel walk
;;; second, so it backtracks over both readings of every redex it meets: that
;;; is what lets a PARTIAL development match.  The entry point gives the search
;;; a fresh tank of fuel; the checkers
;;; below use `rcs--beta-match/fuel' directly, so that an exhausted tank can be
;;; told apart from a genuine mismatch in the refusal they print.
(define (rcs--beta-match c h scope bvars acc)
  (rcs--beta-match/fuel c h scope bvars acc (rcs--fuel-new)))

(define (rcs--beta-match/fuel c h scope bvars acc fuel)
  (cond
    ((alpha-equiv? c h) acc)
    (#t
     (or (and (rcs--redex? c)
              (rcs--binder-nbg? (car c))          ; NBGSEP: no contraction of an impredicative lambda
              (rcs--fuel-take! fuel)
              (let ((c1 (rcs--contract c)))
                (and c1
                     ;; the contractum sits where the redex sat: same scope,
                     ;; same bound variables, and it may be contracted further
                     (rcs--beta-match/fuel
                       c1 h scope bvars
                       (cons (rcs--rx-record c scope bvars) acc) fuel))))
         (rcs--beta-match-children c h scope bvars acc fuel)))))

(define (rcs--beta-match-children c h scope bvars acc fuel)
  ;; descending under a binder: drop what it shadows, add what it grants
  (define (under vs extra cc hh a)
    (rcs--beta-match/fuel cc hh
                     (rcs--scope-add extra (rcs--unshadowed vs scope))
                     (append vs bvars) a fuel))
  (cond
    ((or (not (pair? c)) (not (pair? h))) #f)
    ;; under forall v in A the variable v is in A
    ((and (rcs--guarded-forall? c) (rcs--guarded-forall? h) (eq? (cadr c) (cadr h)))
     (let* ((v (cadr c)) (ic (caddr c)) (ih (caddr h)) (guard (cadr ic)))
       (let ((acc1 (under (list v) '() guard (cadr ih) acc)))
         (and acc1 (under (list v) (list guard) (caddr ic) (caddr ih) acc1)))))
    ;; the domain-carrying binders: inside the body the variable is in A.  Read
    ;; off `binder-shape' (expressions.scm), not a second list of heads.
    ((and (symbol? (car c)) (memq (binder-shape (car c)) '(domain lambda))
          (eq? (car h) (car c))
          (= (length c) 4) (= (length h) 4) (equal? (cadr c) (cadr h)))
     (let ((acc1 (rcs--beta-match/fuel (caddr c) (caddr h) scope bvars acc fuel)))  ; domain: outside
       (and acc1
            (under (rcs--bspec-vars (cadr c))
                   (rcs--binder-scope (cadr c) (caddr c))
                   (cadddr c) (cadddr h) acc1))))
    ;; the simple binders (FORALL unguarded, FORSOME, IOTA, COMP): they grant
    ;; nothing and SHADOW everything of their name.
    ((and (symbol? (car c)) (eq? 'simple (binder-shape (car c)))
          (eq? (car h) (car c)) (= (length c) 3) (= (length h) 3)
          (symbol? (cadr c)) (eq? (cadr c) (cadr h)))
     (under (list (cadr c)) '() (caddr c) (caddr h) acc))
    ((not (= (length c) (length h))) #f)
    (#t (let loop ((cs c) (hs h) (a acc))
          (if (null? cs)
              a
              (let ((a1 (rcs--beta-match/fuel (car cs) (car hs) scope bvars a fuel)))
                (and a1 (loop (cdr cs) (cdr hs) a1))))))))

;;; The membership that licenses a redex, and the obligation it owes when the
;;; context does not evidently hold it.
(define (rcs--beta-obligation args A)
  (if (= (length args) 1)
      (list 'IN (car args) A)
      (list 'IN (cons 'LIST args) A)))

(define (rcs--cartesian-of? A n)
  (and (pair? A) (eq? (car A) 'CARTESIAN) (= (length (cdr A)) n)))

(define (rcs--componentwise? as ds known)
  (let loop ((as as) (ds ds))
    (or (null? as)
        (and (chk-mem? (list 'IN (car as) (car ds)) known)
             (loop (cdr as) (cdr ds))))))

(define (rcs--rx-args  r) (car r))       ; the arguments as the CONCLUSION spells them
(define (rcs--rx-dargs r) (cadr r))      ; the arguments DEVELOPED (see rcs--rx-record)
(define (rcs--rx-dom   r) (caddr r))
(define (rcs--rx-scope r) (cadddr r))
(define (rcs--rx-bvars r) (car (cddddr r)))   ; bound between the root and the redex
(define (rcs--rx-inner r) (cadr (cddddr r)))  ; the redexes inside the arguments
(define (rcs--rx-value r) (caddr (cddddr r)))  ; the reduct, on the developed arguments (2026-10-01)
(define (rcs--rx-wvalue r) (cadddr (cddddr r))) ; the reduct, on the arguments as written (2026-12-17)
(define (rcs--rx-lam r) (car (cddddr (cddddr r))))

(define (rcs--beta-licensed? args A known)
  (cond
    ((= (length args) 1)
     (or (chk-mem? (list 'IN (car args) A) known)
         (let ((u (car args)))
           (and (pair? u) (eq? (car u) 'LIST)
                (rcs--cartesian-of? A (length (cdr u)))
                (rcs--componentwise? (cdr u) (cdr A) known)))))
    ((rcs--cartesian-of? A (length args))
     (rcs--componentwise? args (cdr A) known))
    (#t (chk-mem? (list 'IN (cons 'LIST args) A) known))))

;;; The two spellings of one redex's licence: the argument as the conclusion
;;; writes it, and the argument after the redexes inside it have been
;;; contracted.  EITHER may carry the membership.  The kernel contracts the
;;; arguments FIRST and judges the licence on the contracted ones
;;; (reduce-lambda-in-expr/scope), so the contracted spelling is the one it
;;; uses; the uncontracted one is kept because a driver may have typed the term
;;; it wrote.
;;;
;;; THE DEVELOPED SPELLING IS NOT FREE.  `u in A' and `u* in A' are the same
;;; proposition only when the contractions that take u to u* are themselves
;;; part of this inference -- otherwise the checker would accept a licence for
;;; a term the inference never formed, and a redex whose argument is undefined
;;; (an off-domain application inside it) would pass on the strength of its
;;; contractum.  So a licence granted through the developed spelling ADDS the
;;; argument's own redexes to the list to be accounted for, which is what the
;;; old two-variant matcher did by collecting them.
;;;
;;; THE VALUE GOES WITH THE ARGUMENT (2026-12-17).  The value used to be tested on the developed
;;; arguments even where the argument was licensed as written, and nothing then accounted for the
;;; contractions inside it: the value tested was not the one the step produces.  Now both are read in one
;;; spelling: as written, or developed with the argument's own redexes accounted for.  And no redex
;;; whose lambda is impredicative counts as contracted, inside an argument either.
(define (rcs--rx-owed r)
  (let ((o1 (rcs--beta-obligation (rcs--rx-dargs r) (rcs--rx-dom r)))
        (o2 (rcs--beta-obligation (rcs--rx-args  r) (rcs--rx-dom r)))
        (o3 (list 'IN (rcs--rx-value r) 'SET))           ; the value's sethood (2026-10-01)
        (o4 (list 'IN (rcs--rx-wvalue r) 'SET)))
    (if (equal? o1 o2) (list o1 o3) (list o1 o2 o3 o4))))

;;; THE VALUE CERTIFICATE, the checker's own reading (the builder's is
;;; `pi--value-may-be-class?', primitive-inferences.scm; written apart on purpose).
;;; A contraction owes `(IN value SET)' exactly when the value MAY denote a proper
;;; class.  Since BVAL (2026-10-23) a term is cleared only by a reason the checker
;;; knows; a head it does not know MAY be a class (it used to be cleared: DOM, RES,
;;; MATRIX, ORD-SEGMENT ... and `(DOM (VNB-LAMBDA x ORD x))' gave FALSITY).
;;;   CLEARED, whatever the arguments: a numeral, a set constant, a term the known
;;;     formulas put IN some class; a literal tuple (LIST, PAIR: an object only when
;;;     its components are sets); MAKE-SET (a subclass of an image of NN); NTH, LENGTH
;;;     and a structure accessor (a component or a length, read as an application);
;;;     CHOICE, IOTA (a member or the described object); INTERVAL (a SEP over NN);
;;;     the number operations; an application of a variable or of a compound term
;;;     (app-graph: an IOTA); an accessor of a structure the context holds.
;;;   CLEARED WHEN THE ARGUMENTS ARE: POWER, TUPLES, the Boolean operations,
;;;     CARTESIAN; FUN / INJECTION / BIJECTION / PARTIAL-FUN with a codomain;
;;;     SEP, VNB-LAMBDA, IMAGE by the domain; BIG-UNION by the domain and by the body at
;;;     a point of the domain; IF by both branches.
;;;   CLEARED WHEN THE FIRST ARGUMENT IS: DOM, RES (subclasses of a set f, or of its
;;;     double union), MATRIX (inside TUPLES(TUPLES S)), ORD-SEGMENT, SUP-ORD,
;;;     succ_ORD.
;;;   A registered functoid: by its body at the arguments; a defined function
;;;     (def-constant, def-by-nn/ord-recursion, an operator defined by `def-operator'):
;;;     by its defining equations (`chk-defined-fn-values').
;;;   NEVER CLEARED: SET, ORD, an untyped variable, COMP, a one-argument FUN /
;;;     INJECTION / BIJECTION / PARTIAL-FUN (free codomain), and any other head.
;; the memberships a redex's argument carries, licensed or owed: they type the value
(define (rcs--arg-typings args A)
  (cond ((and (= (length args) 1) (pair? (car args)) (eq? (car (car args)) 'LIST)
              (pair? A) (eq? (car A) 'CARTESIAN) (= (length (cdr (car args))) (length (cdr A))))
         (cons (list 'IN (car args) A) (map (lambda (a d) (list 'IN a d)) (cdr (car args)) (cdr A))))
        ((= (length args) 1) (list (list 'IN (car args) A)))
        ((and (pair? A) (eq? (car A) 'CARTESIAN) (= (length args) (length (cdr A))))
         (cons (list 'IN (cons 'LIST args) A) (map (lambda (a d) (list 'IN a d)) args (cdr A))))
        (else (list (list 'IN (cons 'LIST args) A)))))

;;; A defined function's values, the checker's own reading (the builder's is
;;; `pi--defined-fn-values').  The defining axioms: HEAD's entry in library-definitions,
;;; else the single axiom `def-operator' recorded for HEAD in `*defined-operators*'
;;; (GUARDDEF item 5, 2026-10-24; the theorem named HEAD-def before) provided no
;;; implication occurs in it.  Each must be
;;; definitional (GUARDDEF, 2026-10-24; primitive was accepted before) and end, under
;;; universals and implications, in an equation
;;; (= or ==) whose left-hand side is HEAD itself -- the value is then the application of
;;; the right-hand side to ARGS -- or HEAD applied to (length ARGS) arguments -- the
;;; value is then the right-hand side read at ARGS: a parameter that is a plain variable
;;; of the axiom's universal prefix is replaced by the matching argument, and every
;;; subterm headed by HEAD becomes an unknown (a fresh symbol, typed nowhere).  One axiom
;;; of another shape: #f, and the head stays unknown.
(define (chk-defined-fn-values head args)
  (define (guarded c)
    (call-with-current-continuation
      (lambda (k) (with-exception-handler (lambda (e) (k #f)) c))))
  ;; DEFINITIONAL ONLY (GUARDDEF item 3, 2026-10-24): a primitive shelf fact is not a
  ;; definition and does not license the off-guard reading.
  (define (prov-ok? nm)
    (guarded (lambda () (eq? (*pi-provenance-of* nm) 'definitional))))
  (define (has-implication? e)
    (and (pair? e) (or (eq? (car e) 'IMPLIES) (and (list? e) (chk-any has-implication? (cdr e))))))
  (define (unknownify e)
    (if (pair? e)
        (if (eq? (car e) head) (generate-uninterned-symbol) (if (list? e) (map unknownify e) e))
        e))
  (define (read-axiom f)                  ; the value at ARGS, or #f
    (let walk ((e f) (bound '()))
      (cond
        ((not (pair? e)) #f)
        ((and (eq? (car e) 'FORALL) (= (length e) 3)) (walk (caddr e) (cons (cadr e) bound)))
        ((and (eq? (car e) 'IMPLIES) (= (length e) 3)) (walk (caddr e) bound))
        ((and (or (eq? (car e) '=) (eq? (car e) '==)) (= (length e) 3))
         (let ((lhs (cadr e)))
           (cond
             ((eq? lhs head) (cons (caddr e) args))
             ((and (pair? lhs) (eq? (car lhs) head) (list? lhs) (= (length lhs) (+ 1 (length args))))
              (let pair-up ((ps (cdr lhs)) (as args) (al '()))
                (if (null? ps)
                    (subst-free* al (unknownify (caddr e)))
                    (pair-up (cdr ps) (cdr as)
                             (if (and (symbol? (car ps)) (memq (car ps) bound) (not (assq (car ps) al)))
                                 (cons (cons (car ps) (car as)) al)
                                 al)))))
             (#t #f))))
        (#t #f))))
  (and (symbol? head)
       (let* ((entry (guarded (lambda () (assq head (library-definitions *library*)))))
              (axioms
               (if (and entry (pair? (cdr entry)))
                   (cdr entry)
                   ;; the axiom `def-operator' recorded for HEAD (GUARDDEF item 5,
                   ;; 2026-10-24), read here by the checker's own walk of the registry,
                   ;; not by the builder's accessor; no name is built from HEAD
                   (let* ((nm (guarded (lambda ()
                                         (let find ((l *defined-operators*))
                                           (cond ((not (pair? l)) #f)
                                                 ((and (pair? (car l)) (eq? (caar l) head)) (cdar l))
                                                 (#t (find (cdr l))))))))
                          (f (and (symbol? nm)
                                  (guarded (lambda () (hash-table-ref/default *theorem-table* nm #f))))))
                     (if (and f (not (has-implication? f))) (list (cons nm f)) '())))))
         (and (pair? axioms)
              (let collect ((axs axioms) (out '()))
                (cond ((null? axs) out)
                      ((not (and (pair? (car axs)) (symbol? (caar axs)))) #f)
                      (#t
                       (dg-note-read-def! (caar axs))
                       (let ((v (and (prov-ok? (caar axs)) (read-axiom (cdar axs)))))
                         (and v (collect (cdr axs) (cons v out)))))))))))

;;; The checker's own head lists, NAMED (GUARDDEF item 2, 2026-10-24) so that the
;;; load-end guarded-definition gate (audit.scm) can read them: a head with a guarded
;;; defining equation must be in none of them.  Written apart from the builder's
;;; `*pi-value-*-heads*' (primitive-inferences.scm); the same members, by design.
(define *chk-set-constants* '(NN ZZ QQ RR CC EMPTY-SET RR-STAR RR-POS-STAR POS-INF NEG-INF))
(define *chk-value-set-heads*             ; set or nothing, whatever the arguments
  '(LIST PAIR MAKE-SET NTH LENGTH CHOICE INTERVAL             ; IOTA has a clause of its own (2026-12-16)
    + - * / min max abs succ recip conjugate
    real-part imag-part magnitude binplus bintimes binneg))
(define *chk-value-arg-heads*             ; a class exactly when an argument may be one
  '(POWER TUPLES UNION INTERSECTION DIFFERENCE COMPLEMENT-IN CARTESIAN))
(define *chk-value-codomain-heads*        ; a class when unary; else by the arguments
  '(FUN INJECTION BIJECTION PARTIAL-FUN))
(define *chk-value-first-arg-heads*       ; decided by the first argument
  '(DOM RES MATRIX ORD-SEGMENT SUP-ORD succ_ORD))

(define (rcs--iota-confined? t)
  (and (= (length t) 3)
       (begin
         (rcs--sync!)
         (for-each (lambda (c)            ; CERT-KEY-2: the definitions of the predicates read here
                     (if (and (pair? c) (symbol? (car c)))
                         (for-each (lambda (row) (dg-note-read-def! (car row)))
                                   (hash-table-ref/default rcs--df-table (car c) '()))))
                   (rcs--and-leaves (caddr t)))
         (rcs--quantifier-confined? t))))

(define (chk-value-may-be-class? t known)
  (define (raw e) (if (wff? e) (wff-formula e) e))
  (define (holds? pred)
    (let loop ((es known))
      (cond ((null? es) #f) ((pred (raw (car es))) #t) (else (loop (cdr es))))))
  (define (typed? u)
    (holds? (lambda (f) (and (pair? f) (eq? (car f) 'IN) (= (length f) 3) (chk-same? (cadr f) u)))))
  (define (registry-ref name)             ; see pi--registry-ref: the registry lives in the
    (let ((e (call-with-current-continuation ; load's environment, not system-global
               (lambda (k)
                 (with-exception-handler (lambda (e) (k #f))
                   (lambda () (hash-table-ref/default *functoid-registry* name #f)))))))
      (if e (dg-note-read-def! name))     ; CERT-KEY-2: the verdict read this body
      e))
  (define (unfold t)
    (and (pair? t) (symbol? (car t))
         (let ((reg (registry-ref (car t))))
           (and reg (list? reg) (>= (length reg) 2)
                (list? (car reg)) (= (length (car reg)) (length (cdr t)))
                (subst-free* (map cons (car reg) (cdr t)) (cadr reg))))))
  (define (any-may? ts d) (let loop ((ts ts)) (and (pair? ts) (or (may? (car ts) d) (loop (cdr ts))))))
  (define (registered-kind h)             ; the constant registry (expressions.scm), or #f
    (call-with-current-continuation
      (lambda (k)
        (with-exception-handler (lambda (e) (k #f))
          (lambda () (hash-table-ref/default *constant-registry* h #f))))))
  (define (member-of-something? u)
    (holds? (lambda (f) (and (pair? f) (eq? (car f) 'IN) (= (length f) 3) (chk-same? (cadr f) u)))))
  (define (may? t d)
    (if (> d 8)
        #t
        (if (not (pair? t))
            (and (symbol? t)
                 (not (memq t *chk-set-constants*))
                 (or (memq t '(SET ORD)) (not (typed? t)))
                 #t)
            (let ((h (car t)) (as (cdr t)))
              (cond
                ((member-of-something? t) #f)
                ((pair? h) #f)
                ((not (symbol? h)) #t)
                ((memq h *chk-value-set-heads*) #f)
                ((memq h *chk-value-arg-heads*) (any-may? as (+ d 1)))
                ((memq h *chk-value-codomain-heads*)
                 (if (null? as) #t (if (null? (cdr as)) #t (any-may? as (+ d 1)))))
                ((memq h *chk-value-first-arg-heads*)
                 (if (pair? as) (may? (car as) (+ d 1)) #t))
                (#t
                 (case h
                   ((COMP) #t)
                   ((IOTA) (not (rcs--iota-confined? t)))   ; (IOTA v (= v ORD)) is ORD
                   ((SEP VNB-LAMBDA)            ; NBGSEP: an impredicative one is no class
                    (if (and (= (length as) 3) (rcs--binder-nbg? t)) (may? (cadr as) (+ d 1)) #t))
                   ((BIG-UNION)                 ; every member of a body value is a member
                    (if (and (= (length as) 3) (rcs--binder-nbg? t))
                        (if (may? (cadr as) (+ d 1))
                            #t
                            ;; an outer z of the same name is another variable (2026-12-16)
                            (chk-value-may-be-class? (caddr as)
                                                     (cons (list 'IN (car as) 'SET)
                                                           (rcs--unshadowed (list (car as)) known))))
                        #t))
                   ((IMAGE) (if (= (length as) 2) (may? (cadr as) (+ d 1)) #t))
                   ((IF) (if (= (length as) 3) (any-may? (cdr as) (+ d 1)) #t))
                   (else
                    (let ((kind (registered-kind h)))
                      (cond
                        ((eq? kind 'accessor) #f)
                        ;; DEFHEAD dh1: a `struct-pred?' clause stood here, dead for the reason
                        ;; given beside the builder's (primitive-inferences.scm, `pi--value-may-be-class?')
                        ((unfold t) => (lambda (b) (may? b (+ d 1))))
                        ((chk-defined-fn-values h as)
                         => (lambda (vs) (any-may? vs (+ d 1))))
                        ((not kind) #f)           ; a variable applied: app-graph
                        (#t #t)))))))))))
  (may? t 0))

;;; Each contracted redex must be licensed where it sits, or owe its membership
;;; among the obligation hypotheses; and no obligation may be owed by no redex.
;;;
;;; The second half is hygiene, not soundness -- an extra obligation is an
;;; extra leaf to prove, which only weakens the inference -- so its owner may
;;; also be a redex that merely OCCURS in the conclusion (`others'): the kernel
;;; develops an argument before substituting it, and a body that discards its
;;; binder then owes for a contraction that leaves no trace in the result.
(define (rcs--beta-licences-ok? tag redexes gamma obligations others)
  (let loop ((rs redexes))
    (cond
      ((null? rs)
       (let check ((os obligations))
         (cond
           ((null? os) #t)
           ((let same ((rs (append redexes others)))
              (and (pair? rs)
                   (or (chk-mem? (car os) (rcs--rx-owed (car rs)))
                       (same (cdr rs)))))
            (check (cdr os)))
           (#t (string-append tag ": an obligation hypothesis belongs to no contracted redex")))))
      (#t
       (let* ((r     (car rs))
              (bvs   (rcs--rx-bvars r))
              ;; an assumption naming a variable bound where the redex sits is
              ;; about ANOTHER variable and licenses nothing
              (known (append (rcs--rx-scope r) (rcs--unshadowed bvs gamma)))
              (owed? (lambda (o)
                       (and (not (rcs--mentions-any? bvs o))
                            (chk-mem? o obligations))))
              (as-written (rcs--beta-obligation (rcs--rx-args  r) (rcs--rx-dom r)))
              (developed  (rcs--beta-obligation (rcs--rx-dargs r) (rcs--rx-dom r)))
              (written?   (or (rcs--beta-licensed? (rcs--rx-args r) (rcs--rx-dom r) known) (owed? as-written)))
              (developed? (or (rcs--beta-licensed? (rcs--rx-dargs r) (rcs--rx-dom r) known) (owed? developed)))
              ;; the VALUE must be a set, by certificate or by obligation (2026-10-01); `known' and not
              ;; gamma: it holds what of gamma survives the binders (2026-12-16)
              (value-ok?  (lambda (value args)
                            (or (not (chk-value-may-be-class?
                                      value (append (rcs--arg-typings args (rcs--rx-dom r)) known)))
                                (owed? (list 'IN value 'SET))))))
         (cond
           ;; KREPAIR: under a binder named like a constant the certificates below would
           ;; read the installed facts about the constant as facts about the variable
           ((chk-any constant-symbol? bvs)
            (string-append tag ": a redex was contracted under a binder named like a constant"))
           ((not (rcs--binder-nbg? (rcs--rx-lam r)))
            (string-append tag ": a redex was contracted whose lambda has a binder not confined to sets"))
           ;; the argument AND the value as the conclusion writes them: nothing else is needed
           ((and written? (value-ok? (rcs--rx-wvalue r) (rcs--rx-args r)))
            (loop (cdr rs)))
           ;; both DEVELOPED: the contractions inside the argument come with it
           ((and (or written? developed?) (value-ok? (rcs--rx-value r) (rcs--rx-dargs r)))
            (loop (append (rcs--rx-inner r) (cdr rs))))
           ((or written? developed?)
            (string-append
             tag ": a redex was contracted to a value that may be a proper class, and no obligation (IN value SET) was posted"))
           (#t
            (string-append
             tag ": a redex was contracted off its domain -- neither the context nor the binders it sits under give the argument's membership, in either spelling, and no obligation was posted (an obligation naming a variable bound where the redex sits is not one: it would be read in the parent's context, about another variable)"))))))))

;;; lambda-beta: the goal reduced, plus one obligation per unlicensed redex.
(define (rcs-lambda-beta rule hyps concl)
  (cond
    ((null? hyps) "lambda-beta: expects at least the reduced goal")
    ((not (rcs--same-asms? (car hyps) concl))
     "lambda-beta: the reduced goal does not keep the conclusion's assumptions")
    ((not (chk-every (lambda (o) (rcs--same-asms? o concl)) (cdr hyps)))
     "lambda-beta: an obligation does not keep the conclusion's assumptions")
    (#t
     (let* ((fuel (rcs--fuel-new))
            (acc  (rcs--beta-match/fuel (rcs--goal concl) (rcs--goal (car hyps))
                                        '() '() '() fuel)))
       (cond
         ((not acc)
          (if (rcs--fuel-spent? fuel)
              "lambda-beta: no contraction path from the goal to the hypothesis' goal was found before the search ran out of fuel"
              "lambda-beta: the hypothesis' goal is not the goal with redexes contracted"))
         (#t
          (rcs--beta-licences-ok? "lambda-beta" acc (rcs--asms concl)
                                  (map rcs--goal (cdr hyps))
                                  ;; only the ORPHAN check reads this, and it
                                  ;; runs only when an obligation was posted
                                  (if (null? (cdr hyps))
                                      '()
                                      (rcs--collect-redexes (rcs--goal concl) '() '())))))))))

;;; lambda-beta-hyp: one assumption replaced by its contraction, everything
;;; else kept, plus the same obligations.
(define (rcs-lambda-beta-hyp rule hyps concl)
  (cond
    ((null? hyps) "lambda-beta-hyp: expects at least the main hypothesis")
    ((not (alpha-equiv? (rcs--goal (car hyps)) (rcs--goal concl)))
     "lambda-beta-hyp: the hypothesis changes the goal")
    ((not (chk-every (lambda (o) (rcs--same-asms? o concl)) (cdr hyps)))
     "lambda-beta-hyp: an obligation does not keep the conclusion's assumptions")
    (#t
     ;; Every candidate pair is tried: one that MATCHES but whose licences do
     ;; not hold must not hide another that is the step actually taken.  The
     ;; last licence failure is what is reported when no pair goes through.
     (let* ((gamma  (rcs--asms concl))
            (gamma* (rcs--asms (car hyps)))
            (obs    (map rcs--goal (cdr hyps)))
            (why    #f)
            (spent  #f))
       (let outer ((fs gamma))
         (cond
           ((null? fs)
            (or why
                (if spent
                    "lambda-beta-hyp: no contraction path to the replaced assumption was found before the search ran out of fuel"
                    "lambda-beta-hyp: no assumption of the conclusion is replaced by its contraction")))
           (#t
            (let ((rest (rcs--drop (car fs) gamma)))
              (let inner ((cs gamma*))
                (cond
                  ((null? cs) (outer (cdr fs)))
                  ((not (chk-set=? gamma* (cons (car cs) rest))) (inner (cdr cs)))
                  (#t
                   (let* ((fuel (rcs--fuel-new))
                          (acc  (rcs--beta-match/fuel (car fs) (car cs) '() '() '() fuel)))
                     (if (rcs--fuel-spent? fuel) (set! spent #t))
                     (if (not acc)
                         (inner (cdr cs))
                         (let ((v (rcs--beta-licences-ok?
                                    "lambda-beta-hyp" acc gamma obs
                                    (if (null? obs)
                                        '()
                                        (rcs--collect-redexes (car fs) '() '())))))
                           (if (eq? v #t)
                               #t
                               (begin (set! why v) (inner (cdr cs))))))))))))))))))

;;; -----------------------------------------------------------------------
;;; Registration

;; The beta checker's walk reads `binder-shape' (expressions.scm) rather than
;; keeping its own list of heads: a binder declared there shadows the scope and
;; the context here with no edit.  (declare-binder-walker! is the gate.)
(declare-binder-walker! 'rcs--collect-redexes     'from-binder-shapes)
(declare-binder-walker! 'rcs--beta-match-children 'from-binder-shapes)

(register-rule-checker! 'sep-sethood          rcs-sep-sethood)
(register-rule-checker! 'sep-mem-intro        rcs-sep-mem-intro)
(register-rule-checker! 'sep-mem-elim         rcs-sep-mem-elim)
(register-rule-checker! 'comp-mem-intro       rcs-comp-mem-intro)
(register-rule-checker! 'comp-mem-elim        rcs-comp-mem-elim)
(register-rule-checker! 'big-union-sethood    rcs-big-union-sethood)
(register-rule-checker! 'big-union-mem-intro  rcs-big-union-mem-intro)
(register-rule-checker! 'big-union-mem-elim   rcs-big-union-mem-elim)
(register-rule-checker! 'iota-def             rcs-iota-def)
(register-rule-checker! 'iota-in-elim         rcs-iota-in-elim)
(register-rule-checker! 'lambda-type          rcs-lambda-type)
(register-rule-checker! 'lambda-beta          rcs-lambda-beta)
(register-rule-checker! 'lambda-beta-hyp      rcs-lambda-beta-hyp)
