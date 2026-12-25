;;; rule-checkers-logic.scm -- the 42 `logic' kernel operations, CHECKED.
;;;
;;; Batch 10-A, 2026-09-20.  `dg-apply-rule!' (deduction-graphs.scm) is the one
;;; write point of the deduction graph; with *dg-check-inferences?* ON it calls
;;; the checker registered for the rule's tag head before anything is written.
;;; A checker VERIFIES A FINISHED INFERENCE: it is handed the conclusion sequent
;;; and the hypothesis sequents and answers whether they stand in the relation
;;; the named rule prescribes.  It does not rebuild the inference -- it neither
;;; calls nor copies the pi-* procedure that built the hypotheses, and uses only
;;; the expression layer (expressions.scm, wff.scm, sequents.scm) plus the
;;; one-way matcher below, which is what FINDS a term the rule left implicit
;;; (the t of forall-elim, the witness of forsome-intro, the eigenvariables of
;;; forall-intro).
;;;
;;; CONVENTIONS, all three of them binding on the other three checker files,
;;; which load after this one and use its helpers:
;;;
;;;   1. ASSUMPTION LISTS ARE COMPARED AS SETS, up to alpha-equivalence.  A
;;;      sequent's assumptions are a list only because a list is what a context
;;;      is stored in; `context-add-assumption' already refuses a duplicate and
;;;      `context-remove-assumption' drops every alpha-copy, so order and
;;;      multiplicity carry no meaning here and no checker may rely on them.
;;;   2. A rule that ADDS a formula is checked as a SET UNION, not as "the
;;;      hypothesis has one more formula".  When the formula a rule adds is
;;;      already in the context, the builder adds nothing, and the set union
;;;      then says exactly the same thing.
;;;   3. Refusal is a STRING, and the string names what failed.  A refusal
;;;      during a load is a finding to be read, never something to silence.
;;;
;;; WHAT THIS BATCH DOES NOT CHECK, deliberately and by policy:
;;;
;;;   * THE DEFINEDNESS CERTIFICATE.  `forall-elim' owes the side sequent
;;;     (= t t) exactly when `pi--defined?' declines to certify t
;;;     (docs/definedness-instantiation-2026-09-18.md).  That certificate is a
;;;     POLICY about when an obligation may be skipped, not a rule of logic:
;;;     instantiating a universal at a term is sound in LUTINS as soon as the
;;;     term denotes, and the owed sequent is how VNB discharges that.  So the
;;;     checker accepted the side sequent present OR absent, and re-checked
;;;     nothing about which it was.  SUPERSEDED 2026-09-24 for forall-elim (see
;;;     the checker): the side sequent must be  t = t  for the instantiation
;;;     term, and its absence needs the certificate, part re-decided here and
;;;     part re-run through `pi--defined?'.  SUPERSEDED 2026-10-10 for
;;;     `reflexivity' too: its checker re-runs `pi--defined?' on the term.
;;;   * TRUST.  A checker says the inference has the shape the rule licenses.
;;;     It says nothing about the trust tier of the theorems cited; that is the
;;;     ledger's job (proof-debt.scm).

;;; =======================================================================
;;; SHARED HELPERS  (the other three rule-checkers-*.scm files use these)
;;; =======================================================================

(define (chk-every pred lst)
  (cond ((null? lst) #t)
        ((pred (car lst)) (chk-every pred (cdr lst)))
        (else #f)))

(define (chk-any pred lst)
  (cond ((null? lst) #f)
        ((pred (car lst)) #t)
        (else (chk-any pred (cdr lst)))))

(define (chk-every2 pred l1 l2)
  (cond ((and (null? l1) (null? l2)) #t)
        ((or (null? l1) (null? l2)) #f)
        ((pred (car l1) (car l2)) (chk-every2 pred (cdr l1) (cdr l2)))
        (else #f)))

(define (chk-find pred lst)
  (cond ((null? lst) #f)
        ((pred (car lst)) (car lst))
        (else (chk-find pred (cdr lst)))))

;;; Two raw formulas, the same up to alpha.  The `eq?' arm is not an
;;; optimisation of a rare case: the builders cons a new context out of the
;;; very wff objects the old one held, so most comparisons are pointer-equal.
(define (chk-same? a b)
  (or (eq? a b) (alpha-equiv? a b)))

;;; K1 (2026-10-17): try `memq' first.  If F is eq? to an element, the chk-any walk below
;;; would reach that element unless an EARLIER element already answered #t, and chk-same?
;;; answers #t on it by its eq? arm (above); so the answer is #t either way.  If memq finds
;;; nothing, the old walk runs unchanged.  Returns exactly #t or #f, as before.
;;; The rule, for anyone tempted to copy this: memq-first is valid ONLY where the predicate
;;; has an eq? arm AND the caller wants a boolean.  Bare alpha-equiv? is not reflexive (a
;;; string, boolean or () leaf falls to its final `else #f') and a caller that wants the
;;; matching element or its index would get a different one.
(define (chk-mem? f fs)
  (or (and (memq f fs) #t)
      (chk-any (lambda (g) (chk-same? f g)) fs)))

(define (chk-subset? fs gs)
  (chk-every (lambda (f) (chk-mem? f gs)) fs))

(define (chk-set=? fs gs)
  (and (chk-subset? fs gs) (chk-subset? gs fs)))

;;; The raw formulas of a sequent's assumptions, and its raw goal.
(define (chk-asms s) (map wff-formula (sequent-assumptions s)))
(define (chk-goal s) (wff-formula (sequent-assertion s)))

;;; Set difference and union, up to alpha.
(define (chk-minus fs gs)
  (filter (lambda (f) (not (chk-mem? f gs))) fs))

(define (chk-union fs gs)
  (append fs (filter (lambda (g) (not (chk-mem? g fs))) gs)))

;;; The relations between two contexts that the rules actually use.
(define (chk-ctx=? hyp concl)            ; context unchanged
  (chk-set=? (chk-asms hyp) (chk-asms concl)))

(define (chk-ctx+? hyp concl extras)     ; context gains EXTRAS (a raw list)
  (chk-set=? (chk-asms hyp) (chk-union (chk-asms concl) extras)))

(define (chk-ctx-+? hyp concl removed added)   ; loses REMOVED, gains ADDED
  (chk-set=? (chk-asms hyp)
             (chk-union (chk-minus (chk-asms concl) removed) added)))

;;; The formulas the hypothesis context has and the conclusion context has not.
;;; When a rule's added formula was already in the context this is EMPTY, so a
;;; checker that must find that formula looks in the conclusion context too --
;;; `chk-added-candidates'.
(define (chk-added hyp concl)
  (chk-minus (chk-asms hyp) (chk-asms concl)))

(define (chk-added-candidates hyp concl)
  (let ((delta (chk-added hyp concl)))
    (if (null? delta) (chk-asms concl) delta)))

;;; A hypothesis that adds NOTHING to the context and keeps the goal makes the
;;; inference sound whatever the rule names: the conclusion is that hypothesis,
;;; or a weakening of it.  Several rules reach this case -- the formula they
;;; would add is already in the context, and `context-add-assumption' then adds
;;; nothing -- and it is worth naming, because the search for "which formula
;;; was added" has nothing to find there and would scan the whole theorem table
;;; (theorem-assumption) or every universal in the context (forall-elim) for
;;; nothing.  The checkers below take it as a fast ACCEPT.
(define (chk-adds-nothing? hyp concl)
  (and (chk-goal=? hyp concl)
       (chk-subset? (chk-asms hyp) (chk-asms concl))))

(define (chk-goal=? hyp concl)
  (chk-same? (chk-goal hyp) (chk-goal concl)))

(define (chk-arity? hyps n) (= (length hyps) n))

;;; Free variables of a whole context.
(define (chk-ctx-free-vars fs)
  (apply append (map free-vars fs)))

;;; -----------------------------------------------------------------------
;;; ONE-WAY MATCHING
;;;
;;; (chk-match pvars pattern instance) returns an alist ((pvar . term) ...)
;;; such that pattern with those substitutions is alpha-equivalent to instance,
;;; or #f.  PVARS is the list of holes.  A hole not reached by the walk simply
;;; does not appear in the result (the rule is then vacuous in that variable).
;;;
;;; It is a MATCHER, not a unifier: only the pattern has holes.  Binders are
;;; matched up to renaming exactly as `alpha-equiv-under?' does, and a hole may
;;; not be filled by a term mentioning a variable bound INSIDE the pattern --
;;; that is the condition that makes "the instance is p[x := t] for some t"
;;; mean what it says.
;;;
;;; An empty result is '(), which is not #f, so the caller tests with `and'.

;;; KREPAIR (2026-12-15).  A hole spelled like a constant is matched under an uninterned
;;; name: the walk below does not tell a head from an argument, and the head of (CARR x)
;;; is the accessor whatever binds the name.  `subst-free' does tell them apart.  When the
;;; pattern APPLIES the name, nothing matches: the name became a head after the formula was
;;; installed, and its text no longer reads as it did.  (app-graph is  forall fn_, arg_.
;;; fn_(arg_) == ...; after (def-functoid fn_ (x) 0) an instance would speak of the functoid.)
(define (chk-match pvars pattern instance)
  (if (chk-any constant-symbol? pvars)
     (and
      (not (chk-any (lambda (v) (and (constant-symbol? v) (applied-free? v pattern))) pvars))
      (let* ((holes (map (lambda (v) (generate-uninterned-symbol v)) pvars))
             (b (chk-match-under holes (subst-free* (map cons pvars holes) pattern)
                                 instance '() '())))
        (and b (let loop ((vs pvars) (hs holes) (acc '()))
                 (if (null? vs) acc
                     (let ((p (assq (car hs) b)))
                       (loop (cdr vs) (cdr hs)
                             (if p (cons (cons (car vs) (cdr p)) acc) acc))))))))
      (chk-match-under pvars pattern instance '() '())))

;;; For the same reason two binders of different names correspond only when neither name
;;; is a constant.
(define (chk-binders-correspond? vs1 vs2)
  (or (equal? vs1 vs2)
      (not (or (chk-any constant-symbol? vs1) (chk-any constant-symbol? vs2)))))

(define (chk-match-ext pvars pattern instance bnds)
  (and bnds (chk-match-under pvars pattern instance '() bnds)))

;;; Does E mention, free, any variable bound on the INSTANCE side of ENV?
(define (chk-escapes? e env)
  (and (pair? env)
       (let ((fvs (free-vars e)))
         (chk-any (lambda (p) (memq (cdr p) fvs)) env))))

(define (chk-match-under pvars pat inst env bnds)
  (cond
    ((not bnds) #f)
    ;; a HOLE, unless a binder of the pattern has shadowed it
    ((and (symbol? pat) (memq pat pvars) (not (assq pat env)))
     (let ((prev (assq pat bnds)))
       (cond (prev (and (chk-same? (cdr prev) inst) bnds))
             ((chk-escapes? inst env) #f)
             (else (cons (cons pat inst) bnds)))))
    ((symbol? pat)
     (let ((m (assq pat env)))
       (if m
           (and (symbol? inst) (eq? (cdr m) inst) (eq? m (rassq inst env)) bnds)
           (and (symbol? inst) (eq? pat inst) (not (rassq inst env)) bnds))))
    ((number? pat) (and (number? inst) (number? pat) (= pat inst) bnds))
    ((functoid? pat)
     (and (functoid? inst)
          (eq? (functoid-kind pat) (functoid-kind inst))
          (= (length (functoid-bindings pat)) (length (functoid-bindings inst)))
          (chk-binders-correspond? (map car (functoid-bindings pat))
                                   (map car (functoid-bindings inst)))
          (let loop ((b1 (functoid-bindings pat))
                     (b2 (functoid-bindings inst))
                     (b  bnds))
            (if (null? b1)
                (chk-match-under
                 pvars (functoid-body pat) (functoid-body inst)
                 (append (map cons
                              (map car (functoid-bindings pat))
                              (map car (functoid-bindings inst)))
                         env)
                 b)
                (loop (cdr b1) (cdr b2)
                      (chk-match-under pvars (cdar b1) (cdar b2) env b))))))
    ((functoid? inst) #f)
    ((not (pair? pat)) (and (equal? pat inst) bnds))
    ((not (pair? inst)) #f)
    ;; the binder forms: (H v body) and (H v domain body), domain OUTSIDE
    ((and (memq (car pat) '(FORALL FORSOME IOTA COMP))
          (= (length pat) 3) (eq? (car inst) (car pat)) (= (length inst) 3))
     (and (chk-binders-correspond? (list (cadr pat)) (list (cadr inst)))
      (chk-match-under pvars (caddr pat) (caddr inst)
                      (cons (cons (cadr pat) (cadr inst)) env) bnds)))
    ((and (memq (car pat) '(SEP BIG-UNION VNB-LAMBDA))
          (= (length pat) 4) (eq? (car inst) (car pat)) (= (length inst) 4))
     (let ((b (chk-match-under pvars (caddr pat) (caddr inst) env bnds))
           (v1 (cadr pat)) (v2 (cadr inst)))
       (and b
            ;; the binder p is not the one-entry list binder (LIST p): the first is the
            ;; point, the second its only entry (2026-12-15, as alpha-equiv-under?)
            (eq? (symbol? v1) (symbol? v2))
            (let ((vs1 (if (symbol? v1) (list v1) (cdr v1)))
                  (vs2 (if (symbol? v2) (list v2) (cdr v2))))
              (and (= (length vs1) (length vs2))
                   (chk-binders-correspond? vs1 vs2)
                   (chk-match-under pvars (cadddr pat) (cadddr inst)
                                    (append (map cons vs1 vs2) env) b))))))
    ;; any other application / connective: element by element, the HEAD too
    (else
     (and (= (length pat) (length inst))
          (let loop ((ps pat) (is inst) (b bnds))
            (if (null? ps)
                b
                (let ((b2 (chk-match-under pvars (car ps) (car is) env b)))
                  (and b2 (loop (cdr ps) (cdr is) b2)))))))))

(define (chk-bound pvar bnds)
  (let ((p (assq pvar bnds))) (and p (cdr p))))

;; The instance matcher's binder vocabulary, declared for binder-walker-audit
;; (expressions.scm: declare-binder-walker!).
(declare-binder-walker! 'chk-match-under
                        '(FORALL FORSOME IOTA COMP SEP BIG-UNION VNB-LAMBDA))

;;; -----------------------------------------------------------------------
;;; TWO RELATIONS ON EXPRESSIONS, used by several checkers.

;;; (chk-replaced? g g2 s t): G2 is G with SOME occurrences of S replaced by T,
;;; and NO replaced occurrence is CAPTURED.  Verified by walking both in
;;; parallel: where they differ, the pair must be (s, t).  Binder heads are
;;; allowed to differ in the bound NAME, since a capture-avoiding substitution
;;; renames them.
;;;
;;; THE CAPTURE TEST (2026-09-24, gap 1 of the checker-vs-builder reading).  The
;;; walk carries BOUND, the variables bound by the binders enclosing the current
;;; position (named as G2 names them, i.e. after any renaming).  A position where
;;; (s, t) is accepted must have no free variable of S and no free variable of T
;;; in BOUND: otherwise the occurrence of s there is not the s of the equation
;;; (s mentions a variable the binder rebinds), or the t written there is not the
;;; t of the equation (the binder captures a variable of t).  Without it,
;;;   x = 0 in context, goal  forall x. x = 0,  hypothesis  forall x. 0 = 0
;;; was ACCEPTED, and FALSITY followed.  The test reads the binder chain of the
;;; conclusion / hypothesis pair; it does not call the builder's replace-term.
(define (chk-replaced? g g2 s t)
  (chk-replaced-under? g g2 s t '()))

(define (chk-repl-uncaptured? s t bound)
  (or (null? bound)
      (and (not (chk-any (lambda (v) (memq v bound)) (free-vars s)))
           (not (chk-any (lambda (v) (memq v bound)) (free-vars t))))))

;;; The parts of a binder form: (bvars domain-or-#f body), or #f.  The DOMAIN of
;;; SEP / BIG-UNION / VNB-LAMBDA is outside the binder.
(define (chk-repl-binder-parts e)
  (cond
    ((and (memq (car e) '(FORALL FORSOME IOTA COMP)) (= (length e) 3)
          (symbol? (cadr e)))
     (list (list (cadr e)) #f (caddr e)))
    ((and (memq (car e) '(SEP BIG-UNION)) (= (length e) 4) (symbol? (cadr e)))
     (list (list (cadr e)) (caddr e) (cadddr e)))
    ((and (eq? (car e) 'VNB-LAMBDA) (= (length e) 4)
          (or (symbol? (cadr e))
              (and (pair? (cadr e)) (eq? (car (cadr e)) 'LIST) (list? (cadr e))
                   (chk-every symbol? (cdr (cadr e))))))
     (list (if (symbol? (cadr e)) (list (cadr e)) (cdr (cadr e)))
           (caddr e) (cadddr e)))
    (else #f)))

;;; Body B1 bound by BV1, re-expressed with G2's names BV2.  #f when the
;;; renaming is not a legitimate one (a new name free in B1, or two new names
;;; spelled alike).
(define (chk-repl-rename bv1 bv2 b1)
  (cond
    ((equal? bv1 bv2) b1)
    ((not (= (length bv1) (length bv2))) #f)
    ((let loop ((l bv2))
       (and (pair? l) (or (memq (car l) (cdr l)) (loop (cdr l)))))
     #f)
    ((chk-any (lambda (p) (and (not (eq? (car p) (cdr p)))
                               (memq (cdr p) (free-vars b1))))
              (map cons bv1 bv2))
     #f)
    (else (subst-free* (map cons bv1 bv2) b1))))

(define (chk-replaced-under? g g2 s t bound)
  (cond
    ((chk-same? g g2) #t)
    ((and (chk-same? g s) (chk-same? g2 t)) (chk-repl-uncaptured? s t bound))
    ((functoid? g)
     (and (functoid? g2)
          (eq? (functoid-kind g) (functoid-kind g2))
          (= (length (functoid-bindings g)) (length (functoid-bindings g2)))
          ;; the domains are outside the binder
          (chk-every2 (lambda (b1 b2) (chk-replaced-under? (cdr b1) (cdr b2) s t bound))
                      (functoid-bindings g) (functoid-bindings g2))
          (let* ((bv1 (map car (functoid-bindings g)))
                 (bv2 (map car (functoid-bindings g2)))
                 (b1  (chk-repl-rename bv1 bv2 (functoid-body g))))
            (and b1
                 (chk-replaced-under? b1 (functoid-body g2) s t (append bv2 bound))))))
    ((or (not (pair? g)) (not (pair? g2))) #f)
    ((not (list? g)) #f)
    ((not (list? g2)) #f)
    ((and (eq? (car g) (car g2)) (= (length g) (length g2))
          (chk-repl-binder-parts g))
     => (lambda (p1)
          (let ((p2 (chk-repl-binder-parts g2)))
            (and p2
                 (eq? (symbol? (cadr g)) (symbol? (cadr g2)))
                 (or (not (cadr p1))
                     (chk-replaced-under? (cadr p1) (cadr p2) s t bound))
                 ;; a binder whose bound name the substitution renamed
                 ;; (subst-free is capture-avoiding): compare G's body under
                 ;; G2's names, and bind those names for the capture test
                 (let ((b1 (chk-repl-rename (car p1) (car p2) (caddr p1))))
                   (and b1
                        (chk-replaced-under? b1 (caddr p2) s t
                                             (append (car p2) bound))))))))
    (else
     (and (= (length g) (length g2))
          (chk-every2 (lambda (a b) (chk-replaced-under? a b s t bound)) g g2)))))

(declare-binder-walker! 'chk-replaced-under?
                        '(FORALL FORSOME IOTA COMP SEP BIG-UNION VNB-LAMBDA))
;;; (chk-contracts? e e2 redex? contract): E2 is E with SOME redexes contracted,
;;; possibly nested and repeatedly.  REDEX? recognises a redex, CONTRACT
;;; performs ONE contraction.  This is how the reduction rules (nth-reduce,
;;; length-reduce, functoid-beta, and 10-B's beta rules) are checked without
;;; calling the kernel's reducer: the contraction is written here, and the
;;; relation tested is "some licensed contractions were performed", which is
;;; weaker than "the normal form was reached" and therefore sound.
(define (chk-contracts? e e2 redex? contract)
  (chk-contracts-d? e e2 redex? contract 0))

(define (chk-contracts-d? e e2 redex? contract depth)
  (cond
    ((> depth 400) #f)
    ((chk-same? e e2) #t)
    ((and (pair? e) (redex? e)
          (chk-contracts-d? (contract e) e2 redex? contract (+ depth 1))) #t)
    ((or (not (pair? e)) (not (pair? e2))) #f)
    ((or (not (list? e)) (not (list? e2))) #f)
    ((not (= (length e) (length e2))) #f)
    (else (chk-every2 (lambda (a b) (chk-contracts-d? a b redex? contract (+ depth 1)))
                      e e2))))

;;; -----------------------------------------------------------------------
;;; THE THEOREM TABLE, BY STATEMENT.
;;;
;;; `theorem-assumption' adds the installed formula of a NAME the tag does not
;;; carry, so the checker searches the table by statement.  The fast path is an
;;; IDENTITY lookup -- `pi-theorem-assumption!' hands over the table's own
;;; S-expression, so the object itself is the key, and an eqv table is hashed by
;;; pointer, which is what keeps the index cheap to rebuild (it is rebuilt
;;; whenever the table has grown, and every qed grows it).  An `equal?' index
;;; would hash the whole formula tree on every insertion and cost the load tens
;;; of seconds.  The slow path is a full alpha-equivalence scan, for a statement
;;; that reached the context as a rebuilt copy.
;;;
;;; REPORTED, per the brief: the tag was NOT extended to carry the name.  The
;;; statement is what the rule is about -- the name is a handle on it -- and a
;;; tag change would have touched the ledger, the page emitter and the proof
;;; printers, which are 10-C's territory for the macete tag alone.
(define *chk-theorem-index* #f)
(define *chk-theorem-index-size* -1)

(define (chk-theorem-index)
  (let ((n (hash-table/count *theorem-table*)))
    (if (or (not *chk-theorem-index*) (not (= n *chk-theorem-index-size*)))
        (let ((t (make-strong-eqv-hash-table)))
          (hash-table-walk *theorem-table*
            (lambda (name stmt) (hash-table-set! t stmt name)))
          (set! *chk-theorem-index* t)
          (set! *chk-theorem-index-size* n))))
  *chk-theorem-index*)

;;; 2026-12-19: the index is refreshed when its answer is no longer the table's.  It was rebuilt only
;;; when the COUNT of the table changed, so a retraction followed by an install kept a stale entry:
;;; the statement of a retracted name was still found under that name.  A hit is used only while the
;;; table holds that very statement under that name; otherwise the index is rebuilt and asked again.
(define (chk-index-hit f)
  (let ((n (hash-table-ref/default (chk-theorem-index) f #f)))
    (and n (eq? (hash-table-ref/default *theorem-table* n #f) f) n)))
(define (chk-installed-theorem-name f)
  (or (chk-index-hit f)
      (and (hash-table-ref/default (chk-theorem-index) f #f)        ; a stale entry: rebuild, ask again
           (begin (set! *chk-theorem-index* #f) (chk-index-hit f)))
      (call-with-current-continuation
       (lambda (k)
         (hash-table-walk *theorem-table*
           (lambda (name stmt) (if (chk-same? stmt f) (k name))))
         #f))))

;;; =======================================================================
;;; THE 42 CHECKERS
;;;
;;; Each entry says, in one line, the relation it enforces between the
;;; conclusion sequent  Gamma => G  and the hypothesis sequents.
;;; =======================================================================

;;; --- introduction rules on the GOAL ------------------------------------

;;; and-intro: G = (AND p q); two hypotheses, same context, goals p and q.
(register-rule-checker! 'and-intro
  (lambda (rule hyps concl)
    (let ((g (chk-goal concl)))
      (cond ((not (and (pair? g) (eq? (car g) 'AND) (= (length g) 3)))
             "the goal is not a binary AND")
            ((not (chk-arity? hyps 2)) "and-intro takes exactly two hypotheses")
            ((not (and (chk-ctx=? (car hyps) concl) (chk-ctx=? (cadr hyps) concl)))
             "and-intro may not change the context")
            ((not (chk-same? (chk-goal (car hyps)) (binary-left g)))
             "the first hypothesis is not the left conjunct")
            ((not (chk-same? (chk-goal (cadr hyps)) (binary-right g)))
             "the second hypothesis is not the right conjunct")
            (else #t)))))

;;; or-intro-left: G = (OR p q); one hypothesis, same context, goal p.
(register-rule-checker! 'or-intro-left
  (lambda (rule hyps concl)
    (let ((g (chk-goal concl)))
      (cond ((not (and (pair? g) (eq? (car g) 'OR) (= (length g) 3)))
             "the goal is not a binary OR")
            ((not (chk-arity? hyps 1)) "or-intro-left takes one hypothesis")
            ((not (chk-ctx=? (car hyps) concl)) "the context changed")
            ((not (chk-same? (chk-goal (car hyps)) (binary-left g)))
             "the hypothesis is not the LEFT disjunct")
            (else #t)))))

;;; or-intro-right: G = (OR p q); one hypothesis, same context, goal q.
(register-rule-checker! 'or-intro-right
  (lambda (rule hyps concl)
    (let ((g (chk-goal concl)))
      (cond ((not (and (pair? g) (eq? (car g) 'OR) (= (length g) 3)))
             "the goal is not a binary OR")
            ((not (chk-arity? hyps 1)) "or-intro-right takes one hypothesis")
            ((not (chk-ctx=? (car hyps) concl)) "the context changed")
            ((not (chk-same? (chk-goal (car hyps)) (binary-right g)))
             "the hypothesis is not the RIGHT disjunct")
            (else #t)))))

;;; implies-intro: G = (IMPLIES p q); one hypothesis, context gains p, goal q.
(register-rule-checker! 'implies-intro
  (lambda (rule hyps concl)
    (let ((g (chk-goal concl)))
      (cond ((not (and (pair? g) (eq? (car g) 'IMPLIES) (= (length g) 3)))
             "the goal is not an IMPLIES")
            ((not (chk-arity? hyps 1)) "implies-intro takes one hypothesis")
            ((not (chk-ctx+? (car hyps) concl (list (binary-left g))))
             "the context must gain the ANTECEDENT and nothing else")
            ((not (chk-same? (chk-goal (car hyps)) (binary-right g)))
             "the hypothesis goal is not the consequent")
            (else #t)))))

;;; not-intro: G = (NOT p); one hypothesis, context gains p, goal FALSITY.
(register-rule-checker! 'not-intro
  (lambda (rule hyps concl)
    (let ((g (chk-goal concl)))
      (cond ((not (and (pair? g) (eq? (car g) 'NOT) (= (length g) 2)))
             "the goal is not a NOT")
            ((not (chk-arity? hyps 1)) "not-intro takes one hypothesis")
            ((not (chk-ctx+? (car hyps) concl (list (not-body g))))
             "the context must gain exactly the negated formula")
            ((not (eq? (chk-goal (car hyps)) 'FALSITY))
             "the hypothesis goal must be FALSITY")
            (else #t)))))

;;; iff-intro: G = (IFF p q); two hypotheses, ctx+p => q and ctx+q => p.
(register-rule-checker! 'iff-intro
  (lambda (rule hyps concl)
    (let ((g (chk-goal concl)))
      (cond ((not (and (pair? g) (eq? (car g) 'IFF) (= (length g) 3)))
             "the goal is not an IFF")
            ((not (chk-arity? hyps 2)) "iff-intro takes exactly two hypotheses")
            ((not (and (chk-ctx+? (car hyps) concl (list (binary-left g)))
                       (chk-same? (chk-goal (car hyps)) (binary-right g))))
             "the first hypothesis is not  ctx, p => q")
            ((not (and (chk-ctx+? (cadr hyps) concl (list (binary-right g)))
                       (chk-same? (chk-goal (cadr hyps)) (binary-left g))))
             "the second hypothesis is not  ctx, q => p")
            (else #t)))))

;;; forall-intro: THE EIGENVARIABLE RULE.
;;;
;;; G is a chain of universals.  The hypothesis is the body of that chain at
;;; eigenvariables y_1 ... y_k, with every guard  (IN y_i A_i)  that the chain
;;; carried moved into the context and nothing else moved.  Each y_i must be a
;;; SYMBOL that is free neither in the context, nor in the formula still being
;;; generalised at that step, nor in a guard already collected, and that is NOT A
;;; CONSTANT (`constant-symbol?', expressions.scm; KREPAIR, 2026-12-15).  The defined
;;; constants, with their definitions, are implicit assumptions of every sequent: a
;;; constant counts as free in the context, where the first two tests do not see it.
;;; This is the eigenvariable condition, and the only thing that makes the
;;; rule sound.
;;;
;;; The y_i are FOUND, never minted: the chain is stripped to a pattern with one
;;; hole per universal, the holes are filled by matching the pattern's guards
;;; against the formulas the context gained and its body against the hypothesis
;;; goal, and the forward walk then re-imposes the side condition at each step.
;;; k is taken as large as possible and then decremented, because a shorter
;;; chain is a sound inference too.
(define (chk-forall-strip g k)
  ;; Strip K leading universals, replacing each bound name by a fresh hole.
  ;; Returns (holes guard-patterns body-pattern) or #f.
  (let loop ((cur g) (i 0) (holes '()) (guards '()))
    (if (= i k)
        (list (reverse holes) (reverse guards) cur)
        (and (pair? cur) (eq? (car cur) 'FORALL) (= (length cur) 3)
             (let* ((x    (quantifier-var cur))
                    (hole (generate-uninterned-symbol))                   ; no name that a formula can hold
                    (body (subst-free x hole (quantifier-body cur))))
               (if (and (pair? body) (eq? (car body) 'IMPLIES) (= (length body) 3)
                        (pair? (binary-left body))
                        (eq? (car (binary-left body)) 'IN)
                        (= (length (binary-left body)) 3)
                        (eq? (cadr (binary-left body)) hole))
                   (loop (binary-right body) (+ i 1) (cons hole holes)
                         (cons (binary-left body) guards))
                   (loop body (+ i 1) (cons hole holes) guards)))))))

(define (chk-forall-depth g)
  (let loop ((cur g) (n 0))
    (if (and (pair? cur) (eq? (car cur) 'FORALL) (= (length cur) 3))
        (let ((body (quantifier-body cur)))
          (loop (if (and (pair? body) (eq? (car body) 'IMPLIES) (= (length body) 3)
                         (pair? (binary-left body))
                         (eq? (car (binary-left body)) 'IN)
                         (= (length (binary-left body)) 3)
                         (eq? (cadr (binary-left body)) (quantifier-var cur)))
                    (binary-right body)
                    body)
                (+ n 1)))
        n)))

;;; Fill the holes: the guards against DELTA (in order), then the body against
;;; the hypothesis goal.
(define (chk-forall-fill holes guards body-pat hyp-goal delta)
  (let loop ((gs guards) (left delta) (bnds '()))
    (if (null? gs)
        (let ((b (chk-match-ext holes body-pat hyp-goal bnds)))
          (and b (null? left) b))
        (let try ((cands left) (skipped '()))
          (and (pair? cands)
               (let ((b (chk-match-ext holes (car gs) (car cands) bnds)))
                 (if b
                     (or (loop (cdr gs) (append (reverse skipped) (cdr cands)) b)
                         (try (cdr cands) (cons (car cands) skipped)))
                     (try (cdr cands) (cons (car cands) skipped)))))))))

;;; The forward walk that re-imposes the eigenvariable condition.
(define (chk-forall-eigen-ok? g k ys ctx)
  (let ((ctx-fvs (chk-ctx-free-vars ctx)))
    (let loop ((cur g) (i 0) (avoid ctx-fvs) (guards '()))
      (if (= i k)
          (list cur (reverse guards))
          (and (pair? cur) (eq? (car cur) 'FORALL)
               (let ((y (list-ref ys i))
                     (x (quantifier-var cur)))
                 (and (symbol? y)
                      (not (constant-symbol? y))
                      (not (memq y avoid))
                      (not (memq y (free-vars cur)))
                      (let ((body (subst-free x y (quantifier-body cur))))
                        (if (and (pair? body) (eq? (car body) 'IMPLIES)
                                 (= (length body) 3)
                                 (pair? (binary-left body))
                                 (eq? (car (binary-left body)) 'IN)
                                 (= (length (binary-left body)) 3)
                                 (eq? (cadr (binary-left body)) y))
                            (loop (binary-right body) (+ i 1)
                                  (append (free-vars (binary-left body)) avoid)
                                  (cons (binary-left body) guards))
                            ;; an UNGUARDED eigenvariable does not enter the
                            ;; context, so it is not added to AVOID (2026-09-24,
                            ;; item 4): a later y equal to it is refused by the
                            ;; free-in-CUR test above exactly when the body still
                            ;; mentions it.  Adding it refused the sound inference
                            ;; the kernel makes on  forall x. forall x. B, where
                            ;; the outer x is vacuous and `di' keeps x twice.
                            (loop body (+ i 1) avoid guards))))))))))

(define (chk-forall-intro-at g k hyp concl)
  (let ((strip (chk-forall-strip g k)))
    (and strip
         (let* ((holes  (car strip))
                (guards (cadr strip))
                (bodyp  (caddr strip))
                (delta  (chk-added hyp concl))
                (bnds   (chk-forall-fill holes guards bodyp (chk-goal hyp) delta)))
           (and bnds
                ;; a hole the pattern never reached is vacuous: name it after
                ;; the bound variable, which the forward walk then accepts.
                (let* ((ys (let fill ((hs holes) (i 0) (acc '()))
                             (if (null? hs)
                                 (reverse acc)
                                 (fill (cdr hs) (+ i 1)
                                       (cons (or (chk-bound (car hs) bnds)
                                                 (chk-vacuous-name g i))
                                             acc)))))
                       (fw (chk-forall-eigen-ok? g k ys (chk-asms concl))))
                  (and fw
                       (chk-same? (car fw) (chk-goal hyp))
                       (chk-ctx+? hyp concl (cadr fw))
                       (begin (for-each dg-note-eigenvariable! ys) #t))))))))

;;; The bound name at depth I of a universal chain (the eigenvariable the
;;; kernel keeps when it does not clash), used only for a hole the match never
;;; reached -- a variable the body does not mention, where the rule is vacuous.
(define (chk-vacuous-name g i)
  (let loop ((cur g) (n 0))
    (cond ((not (and (pair? cur) (eq? (car cur) 'FORALL) (= (length cur) 3))) 'chk-vacuous)
          ((= n i) (let ((v (quantifier-var cur)))      ; a constant is renamed (KREPAIR)
                     (if (constant-symbol? v) (generate-uninterned-symbol v) v)))
          (else
           (let ((body (quantifier-body cur)))
             (loop (if (and (pair? body) (eq? (car body) 'IMPLIES) (= (length body) 3)
                            (pair? (binary-left body))
                            (eq? (car (binary-left body)) 'IN)
                            (= (length (binary-left body)) 3)
                            (eq? (cadr (binary-left body)) (quantifier-var cur)))
                       (binary-right body)
                       body)
                   (+ n 1)))))))

(register-rule-checker! 'forall-intro
  (lambda (rule hyps concl)
    (let ((g (chk-goal concl)))
      (cond
        ((not (and (pair? g) (eq? (car g) 'FORALL) (= (length g) 3)))
         "the goal is not a FORALL")
        ((not (chk-arity? hyps 1)) "forall-intro takes one hypothesis")
        ((not (chk-subset? (chk-asms concl) (chk-asms (car hyps))))
         "forall-intro may not DROP an assumption")
        (else
         (let ((hyp (car hyps)))
           (let loop ((k (chk-forall-depth g)))
             (cond ((< k 1)
                    "no eigenvariable reading of the hypothesis: it is not the body of the universal chain at variables fresh for the context (a name that is a constant is free in the context)")
                   ((chk-forall-intro-at g k hyp concl) #t)
                   (else (loop (- k 1)))))))))))

;;; forsome-intro: G = (FORSOME x p); one hypothesis, same context, whose goal
;;; is p[x := t] for SOME term t (found by matching).
;;; The witness t is defined when the instance p[t] itself says so: a top-level
;;; conjunct of p[t] is a strict atom IN, =, <=, < holding t outside binders.
(define (chk-instance-certifies? inst t)
  (let walk ((f inst))
    (cond ((and (pair? f) (eq? (car f) 'AND) (= (length f) 3))
           (or (walk (cadr f)) (walk (caddr f))))
          (else (chk-atom-certifies? f t 0)))))
(register-rule-checker! 'forsome-intro
  (lambda (rule hyps concl)
    (let ((g (chk-goal concl)))
      (cond
        ((not (and (pair? g) (eq? (car g) 'FORSOME) (= (length g) 3)))
         "the goal is not a FORSOME")
        ((not (or (chk-arity? hyps 1) (chk-arity? hyps 2)))
         "forsome-intro takes one hypothesis, or two with the owed definedness sequent")
        ((not (chk-ctx=? (car hyps) concl)) "the context changed")
        (else
         ;; LUTINS (2026-10-08): the witness must be DEFINED -- certified in the context,
         ;; or owed as the second hypothesis  Gamma => t = t  for that very witness.
         (let ((b (chk-match (list (quantifier-var g))
                             (quantifier-body g) (chk-goal (car hyps)))))
           (if (not b)
               "the hypothesis goal is not an INSTANCE of the existential's body"
               (let ((t (chk-bound (quantifier-var g) b))
                     (side (and (chk-arity? hyps 2) (chk-goal (cadr hyps)))))
                 (cond
                   ((and side
                         (not (and (pair? side) (eq? (car side) '=) (= (length side) 3)
                                   (chk-same? (binary-left side) (binary-right side))
                                   (chk-ctx=? (cadr hyps) concl))))
                    "the second hypothesis is not the owed definedness sequent  Gamma => t = t")
                   ((not t) #t)                                    ; x not in p: vacuous
                   ((not (chk-object-term? t))                     ; FREF, 2026-10-29
                    "forsome-intro: the witness is not an OBJECT term (a head-only symbol or a record outside head position)")
                   (side (if (chk-same? (binary-left side) t) #t
                             "the owed definedness sequent is not  t = t  for the witness"))
                   ((chk-instance-certifies? (chk-goal (car hyps)) t) #t)
                   ((chk-elim-certified? concl t) #t)
                   (else "the witness is not certified defined in the context, and no definedness sequent  t = t  is owed"))))))))))

;;; truth-intro: RETIRED 2026-11-18 with pi-truth!, which had no caller.

;;; --- elimination rules on the CONTEXT ----------------------------------

;;; and-elim: some (AND p q) in the context is replaced by p and q.
(register-rule-checker! 'and-elim
  (lambda (rule hyps concl)
    (if (not (chk-arity? hyps 1))
        "and-elim takes one hypothesis"
        (let ((hyp (car hyps)))
          (if (not (chk-goal=? hyp concl))
              "and-elim may not change the goal"
              (if (chk-any
                   (lambda (f)
                     (and (pair? f) (eq? (car f) 'AND) (= (length f) 3)
                          (chk-ctx-+? hyp concl (list f)
                                      (list (binary-left f) (binary-right f)))))
                   (chk-asms concl))
                  #t
                  "no conjunction in the context was replaced by its two conjuncts"))))))

;;; or-elim: some (OR p q) in the context is replaced, in two branches, by p
;;; and by q; the goal is the same in both.
(register-rule-checker! 'or-elim
  (lambda (rule hyps concl)
    (if (not (chk-arity? hyps 2))
        "or-elim takes exactly two hypotheses"
        (let ((h1 (car hyps)) (h2 (cadr hyps)))
          (if (not (and (chk-goal=? h1 concl) (chk-goal=? h2 concl)))
              "or-elim may not change the goal"
              (if (chk-any
                   (lambda (f)
                     (and (pair? f) (eq? (car f) 'OR) (= (length f) 3)
                          (chk-ctx-+? h1 concl (list f) (list (binary-left f)))
                          (chk-ctx-+? h2 concl (list f) (list (binary-right f)))))
                   (chk-asms concl))
                  #t
                  "no disjunction in the context was split into its two branches"))))))

;;; not-elim: the context holds both (NOT p) and p, so it is contradictory and
;;; the goal is closed outright.  No hypotheses.
(register-rule-checker! 'not-elim
  (lambda (rule hyps concl)
    (let ((asms (chk-asms concl)))
      (cond ((not (null? hyps)) "not-elim takes no hypotheses")
            ((chk-any (lambda (f)
                        (and (pair? f) (eq? (car f) 'NOT) (= (length f) 2)
                             (chk-mem? (not-body f) asms)))
                      asms)
             #t)
            (else "the context holds no pair  p, NOT p")))))

;;; iff-elim: some (IFF p q) in the context is replaced by its two implications.
(register-rule-checker! 'iff-elim
  (lambda (rule hyps concl)
    (if (not (chk-arity? hyps 1))
        "iff-elim takes one hypothesis"
        (let ((hyp (car hyps)))
          (if (not (chk-goal=? hyp concl))
              "iff-elim may not change the goal"
              (if (chk-any
                   (lambda (f)
                     (and (pair? f) (eq? (car f) 'IFF) (= (length f) 3)
                          (chk-ctx-+? hyp concl (list f)
                                      (list (list 'IMPLIES (binary-left f) (binary-right f))
                                            (list 'IMPLIES (binary-right f) (binary-left f))))))
                   (chk-asms concl))
                  #t
                  "no biconditional in the context became its two implications"))))))

;;; forsome-elim: some (FORSOME x p) in the context is replaced by p[x := y]
;;; for an eigenvariable y free nowhere else -- not in the rest of the context,
;;; not in the goal, not in the existential itself -- and not a constant.
(register-rule-checker! 'forsome-elim
  (lambda (rule hyps concl)
    (if (not (chk-arity? hyps 1))
        "forsome-elim takes one hypothesis"
        (let ((hyp (car hyps)))
          (if (not (chk-goal=? hyp concl))
              "forsome-elim may not change the goal"
              (let ((asms (chk-asms concl)))
                (if (chk-adds-nothing? hyp concl)
                    #t             ; the instance was already in the context
                (if (chk-any
                     (lambda (f)
                       (and (pair? f) (eq? (car f) 'FORSOME) (= (length f) 3)
                            (let* ((x    (quantifier-var f))
                                   (body (quantifier-body f))
                                   (rest (chk-minus asms (list f)))
                                   (delta (chk-added hyp concl)))
                              (chk-any
                               (lambda (inst)
                                 (let ((b (chk-match (list x) body inst)))
                                   (and b
                                        (let ((y (chk-bound x b)))
                                          (and (or (not y) (symbol? y))
                                               (or (not y)
                                                   (and (not (constant-symbol? y))
                                                        (not (memq y (chk-ctx-free-vars rest)))
                                                        (not (memq y (free-vars (chk-goal concl))))
                                                        (not (memq y (free-vars f)))))
                                               (chk-ctx-+? hyp concl (list f) (list inst))
                                               (begin (if y (dg-note-eigenvariable! y)) #t))))))
                               delta))))
                     asms)
                    #t
                    "no existential in the context was opened at a fresh eigenvariable (a name that is a constant is free in the context)"))))))))

;;; forall-elim: some (FORALL x p) in the context yields p[x := t] for a term t
;;; (found by matching), which the context gains.
;;;
;;; THE DEFINEDNESS OBLIGATION (2026-09-24, gap 3).  LUTINS instantiation is
;;; forall x. p, t defined |- p[t].  The builder either posts the side sequent
;;; Gamma => t = t, or posts none because its certificate `pi--defined?'
;;; accepted t.  Until this date the checker accepted a side sequent  u = u  for
;;; ANY u, and accepted its absence unconditionally.  Now:
;;;   * the side sequent, when present, must be  t = t  for the t the conclusion
;;;     was instantiated at (read off by matching p against the instance);
;;;   * when absent, t must be certified by `chk-elim-certified?' below.
;;; When x does not occur in p the instance does not depend on t, and nothing is
;;; demanded of it (the class universe is nonempty).  When the instance was
;;; already in the context (`chk-adds-nothing?') the inference adds nothing and
;;; is accepted whatever the side sequent says.
(define (chk-elim-outside-binders? t e)
  (chk-sob t e 0))
;;; The checker's own reading of a registered def-functoid head (2026-10-13, repair R4-F):
;;; the registry entry (PARAMS BODY ...), the body with the actual arguments substituted for
;;; the parameters, or #f when the head is not registered, the arity differs, or a parameter
;;; is not a plain symbol.  Written here, not borrowed from the builder's
;;; `pi--functoid-instance'.  The registry lives in the load's environment (see
;;; `chk-value-may-be-class?', rule-checkers-schema.scm): the lookup catches the unbound case.
;;; A found entry is noted as a definition this check read (CERT-KEY-2, 2026-10-18;
;;; deduction-graphs.scm, dg-note-read-def!): the verdict depends on the body.
(define (chk-functoid-entry name)
  (and (symbol? name)
       (let ((e (call-with-current-continuation
                  (lambda (k)
                    (with-exception-handler (lambda (c) (k #f))
                      (lambda () (hash-table-ref/default *functoid-registry* name #f)))))))
         (if e (dg-note-read-def! name))
         e)))
(define (chk-functoid-unfold e)
  (let ((reg (chk-functoid-entry (car e))))
    (and reg (list? reg) (>= (length reg) 2)
         (list? (car reg)) (= (length (car reg)) (length (cdr e)))
         (chk-every symbol? (car reg))
         (subst-free* (map cons (car reg) (cdr e)) (cadr reg)))))
(define chk--total-head-arities
  '((POWER 1) (COMPLEMENT-IN 2) (IMAGE 2) (ORD-SEGMENT 1) (INJECTION 2) (BIJECTION 2)
    (MATRIX 1) (MAKE-SET 1) (PARTIAL-FUN 1 2) (DOM 1) (RES 2) (SQN 1)
    (succ 1) (succ_ORD 1)))
(define (chk-sob t e depth)
  ;; T occurs in E at a position no binder encloses.  Written here, not
  ;; borrowed: a functoid record counts as a binder throughout (conservative).
  ;; A def-functoid APPLICATION is read through its instantiated body (R4-F,
  ;; 2026-10-13): F(a) denoting is body[a] denoting, nothing more, so a is
  ;; certified only where the body holds its parameter outside binders.  A
  ;; registered head that does not instantiate certifies nothing below it.
  (cond
    ((chk-same? e t) #t)
    ((functoid? e) #f)
    ((not (pair? e)) #f)
    ((not (list? e)) #f)
    ((memq (car e) '(FORALL FORSOME IOTA COMP)) #f)
    ((eq? (car e) 'IF) #f)                    ; IF is not strict (2026-10-08)
    ((and (memq (car e) '(SEP BIG-UNION VNB-LAMBDA)) (= (length e) 4))
     (chk-sob t (caddr e) depth))
    ((chk-functoid-entry (car e))
     (and (< depth 8)
          (let ((b (chk-functoid-unfold e)))
            (and b (chk-sob t b (+ depth 1))))))
    ;; AN APPLIED ANONYMOUS RECORD IS READ THROUGH ITS CONTRACTION (2026-10-21, repair KREC; the
    ;; user's decision on the META-FUN report s.1.2), as R4-F reads a def-functoid head:
    ;; functoid-beta gives R(v) == body[v] at every v, denoting or not, so R(v) denoting certifies
    ;; v only where the body holds its parameter outside binders.  R0 = lambdoid(y). 0 had R0(u) in
    ;; NN certify a non-denoting IOTA u, and FALSITY followed.  A record of the wrong arity
    ;; certifies nothing below it.  `chk-functoid-redex?' / `chk-functoid-contract' are this
    ;; file's own (the functoid-beta checker, below).
    ((and (eq? (car e) 'apply-functoid) (pair? (cdr e)) (functoid? (cadr e)))
     (and (< depth 8)
          (chk-functoid-redex? e)
          (chk-sob t (chk-functoid-contract e) (+ depth 1))))
    ;; A TOTAL HEAD AT A WRONG ARITY CERTIFIES NOTHING BELOW IT (2026-11-23, the user's decision on
    ;; META's K2R5 note M2, checker side).  The core's STRICT-STEP requires HEAD-AR.  The checker's own
    ;; copy of the builder's *pi-total-head-arities* (primitive-inferences.scm), kept separate as the
    ;; checker borrows nothing from the builder; the two must agree.
    ((and (symbol? (car e)) (assq (car e) chk--total-head-arities)
          (not (memv (- (length e) 1) (cdr (assq (car e) chk--total-head-arities)))))
     #f)
    (else (chk-any (lambda (x) (chk-sob t x depth)) e))))

(declare-binder-walker! 'chk-sob
                        '(FORALL FORSOME IOTA COMP SEP BIG-UNION VNB-LAMBDA))

;;; THE MEMBERSHIP CLAUSE, the checker's own reading (2026-10-13, repair R4-F; the builder's is
;;; `pi--atom-certifies?', primitive-inferences.scm).  A TRUE formula F certifies T when F is a strict
;;; atom IN, =, <=, < holding T outside binders, or F is  y IN S  with S a SEP x D P -- literally, or as
;;; the instantiated body of a def-functoid, through nested ones (`chk-functoid-unfold') -- and some
;;; top-level conjunct of P[x := y] (capture-avoiding substitution) is itself a true formula
;;; certifying T by this same test.  Depth 8.
(define (chk-sep-form S depth)
  (cond ((> depth 8) #f)
        ((not (and (pair? S) (list? S))) #f)
        ;; NBGSEP (2026-10-25): an impredicative SEP is not read, as its elimination is refused
        ((and (eq? (car S) 'SEP) (= (length S) 4) (symbol? (cadr S)))
         (and (rcs--binder-nbg? S) S))
        ((chk-functoid-entry (car S))
         (let ((b (chk-functoid-unfold S)))
           (and b (chk-sep-form b (+ depth 1)))))
        (else #f)))
(define (chk-top-conjuncts f)
  (if (and (pair? f) (eq? (car f) 'AND) (= (length f) 3))
      (append (chk-top-conjuncts (cadr f)) (chk-top-conjuncts (caddr f)))
      (list f)))
(define (chk-atom-certifies? f t depth)
  (and (pair? f) (list? f) (memq (car f) '(IN = <= <)) (= (length f) 3)
       (or (chk-elim-outside-binders? t (cadr f))
           (chk-elim-outside-binders? t (caddr f))
           (and (eq? (car f) 'IN) (< depth 8)
                (let ((sep (chk-sep-form (caddr f) 0)))
                  (and sep
                       (chk-any (lambda (c) (chk-atom-certifies? c t (+ depth 1)))
                                (chk-top-conjuncts
                                 (subst-free (cadr sep) (cadr f) (car (cdddr sep)))))))))
       #t))

;;; The number class T certainly lies in, or #f (2026-10-09).  Written here, independently of
;;; the builder's `pi--number-class'.  The classes form the chain  NN < ZZ < QQ < RR < CC,  each
;;; closed under  + and * , ZZ and above under  - .  A numeral is in its own class; a term typed
;;; t in X  (X in the chain) or  POS-RR t  in the context is in X, resp. RR; + and * go to the
;;; join; - (unary or binary) to the join with ZZ; abs of a term at most RR to its class;
;;; min / max of terms at most RR to the join; succ of an NN term to NN; x ^ n with n in NN to
;;; x's class; POWER(x, n) -- the parsed x ^ n -- with n in NN to RR for x at most RR, CC for x
;;; in CC (W1P, 2026-11-07); the one-argument POWER(A) is no number.  Every other term: #f.
(define *chk-number-chain* '(NN ZZ QQ RR CC))
;;; The heads `chk-number-class' reads, NAMED (GUARDDEF item 2, 2026-10-24) so that the
;;; load-end guarded-definition gate (audit.scm) can read them; a head outside this list
;;; is #f below even if a `case' clause names it.
(define *chk-number-class-heads* '(+ * - abs min max succ POWER))   ; POWER: W1P 2026-11-07
(define (chk-class-rank c)
  (let loop ((cs *chk-number-chain*) (i 0))
    (cond ((null? cs) #f) ((eq? (car cs) c) i) (else (loop (cdr cs) (+ i 1))))))
(define (chk-class-max a b) (if (>= (chk-class-rank a) (chk-class-rank b)) a b))
(define (chk-number-class asms t depth)
  (define (typed)
    (let loop ((fs asms) (best #f))
      (if (null? fs)
          best
          (let* ((f (car fs))
                 (c (cond ((and (pair? f) (= (length f) 3) (eq? (car f) 'IN)
                                (chk-class-rank (caddr f)) (chk-same? (cadr f) t))
                           (caddr f))
                          ((and (pair? f) (= (length f) 2) (eq? (car f) 'POS-RR)
                                (chk-same? (cadr f) t))
                           'RR)
                          (else #f))))
            (loop (cdr fs)
                  (if (and c (or (not best) (< (chk-class-rank c) (chk-class-rank best)))) c best))))))
  (cond
    ((and (number? t) (exact-rational? t))
     (cond ((and (exact-integer? t) (>= t 0)) 'NN) ((exact-integer? t) 'ZZ) (else 'QQ)))
    ((typed) => (lambda (c) c))
    ((not (and (pair? t) (list? t) (symbol? (car t)) (pair? (cdr t)) (< depth 12) (arith-shape-ok? t))) #f)
    (else
     (let ((cs (map (lambda (a) (chk-number-class asms a (+ depth 1))) (cdr t)))
           (n  (length (cdr t))))
       (and (not (memq #f cs))
            (memq (car t) *chk-number-class-heads*)
            (case (car t)
              ((+ *)     (and (>= n 2) (fold-left chk-class-max (car cs) (cdr cs))))
              ((-)       (and (<= n 2) (fold-left chk-class-max 'ZZ cs)))
              ((abs)     (and (= n 1) (not (eq? (car cs) 'CC)) (car cs)))     ; rr-abs-def speaks of RR only
              ((min max) (and (= n 2) (<= (chk-class-rank (car cs)) 3) (<= (chk-class-rank (cadr cs)) 3)
                              (chk-class-max (car cs) (cadr cs))))
              ((succ)    (and (= n 1) (eq? (car cs) 'NN) 'NN))
              ;; W1P (2026-11-07): the parsed x ^ n is (POWER x n).  Two arguments, n in NN:
              ;; RR for x at most RR (power-closed-at), CC for x in CC (power-typing-nonneg).
              ;; POWER(A), one argument, the power set: #f.
              ((POWER)   (and (= n 2) (eq? (cadr cs) 'NN)
                              (if (eq? (car cs) 'CC) 'CC 'RR)))
              (else #f)))))))

;;; Is T certified defined in the context of CONCL?  The cases, in order:
;;;   RE-DECIDED HERE, independently of the builder:
;;;   (a) T is an atom: a variable, an atomic constant or a numeral;
;;;   (b) the context holds  T in _,  T = _  or  _ = T  (typed or equated);
;;;   (c) T occurs outside every binder in an atomic hypothesis  IN, =, <=, <
;;;       (these relations are strict: an undefined argument makes them false).
;;;   (d) T is arithmetic over certified numbers, recursively (2026-10-09, the user's
;;;       decision "Yes (b) and (c) together"): `chk-number-class' below, written here.
;;;   ACCEPTED ON THE BUILDER'S WORD: every other case of the certificate --
;;;   ground arithmetic, total class constructors on certified arguments,
;;;   SEP / BIG-UNION / VNB-LAMBDA over a certified domain, COMP, NTH of a
;;;   literal LIST, arithmetic on number-typed arguments, LENGTH of a tuple-typed
;;;   term, accessors and applied operations of a structure in context, the
;;;   application of a context-typed function, functoid instances, and the
;;;   unfolding of predicate hypotheses.  For these the checker calls the
;;;   builder's own certificate `pi--defined?' (primitive-inferences.scm) on the
;;;   conclusion's context: it re-runs the decision rather than trusting that it
;;;   was made, so an instantiation that skipped it is still refused, but the
;;;   decision procedure itself is shared with the builder and is trusted.
;;; W1 (METACORE finding 1, 2026-11-04).  A COMP is CERTIFIED defined only when its condition
;;; is PREDICATIVE: NBG proves that the class {x | p} exists for p with every quantifier
;;; confined to sets.  An impredicative COMP is not thereby non-denoting (its class may exist,
;;; and the kernel rewrites inside such bodies); the certificate simply does not vouch for
;;; it (W2V finding V1, 2026-11-10).  Written here, independently of the builder's COMP clauses in
;;; `pi--defined?' / `term-self-defined?' / `pi--body-shape-total?': where the checker
;;; accepts a certificate on the builder's word, it first walks T through the positions in
;;; which definedness is STRUCTURAL -- the arguments of an application, the DOMAIN of a
;;; SEP / BIG-UNION / VNB-LAMBDA -- and refuses when it meets a COMP whose condition the
;;; checker's own relation (`rcs--comp-unconfined-binder', rule-checkers-schema.scm) finds
;;; impredicative.  A subterm the context itself certifies (typed, equated, or outside
;;; binders in a strict atom) is not read further: its definedness is the context's.
(define (chk-impredicative-comp-certified? asms t)
  (let walk ((u t))
    (cond ((not (pair? u)) #f)
          ((chk-any (lambda (f)
                      (or (and (pair? f) (= (length f) 3)
                               (or (and (eq? (car f) 'IN) (chk-same? (cadr f) u))
                                   (and (eq? (car f) '=)
                                        (or (chk-same? (cadr f) u) (chk-same? (caddr f) u)))))
                          (chk-atom-certifies? f u 0)))
                    asms)
           #f)
          ((and (eq? (car u) 'COMP) (= (length u) 3))
           (and (rcs--comp-unconfined-binder u) #t))
          ((and (memq (car u) '(SEP BIG-UNION VNB-LAMBDA)) (= (length u) 4))
           (walk (caddr u)))
          ((memq (car u) '(FORALL FORSOME IOTA COMP SEP BIG-UNION VNB-LAMBDA)) #f)
          (#t (let loop ((xs (cdr u)))
                (cond ((not (pair? xs)) #f)
                      ((walk (car xs)) #t)
                      (#t (loop (cdr xs)))))))))

(define (chk-elim-certified? concl t)
  (let ((asms (chk-asms concl)))
    (or (and (not (pair? t)) (not (chk-head-only-symbol? t)))    ; (a)  (W2D patch 05, HELD: not a head-only atom)
        (chk-any (lambda (f)                                     ; (b)
                   (and (pair? f) (= (length f) 3)
                        (or (and (eq? (car f) 'IN) (chk-same? (cadr f) t))
                            (and (eq? (car f) '=)
                                 (or (chk-same? (cadr f) t) (chk-same? (caddr f) t))))))
                 asms)
        (chk-any (lambda (f) (chk-atom-certifies? f t 0))       ; (c) + membership
                 asms)
        (and (chk-number-class asms t 0) #t)                     ; (d)
        (and (not (chk-impredicative-comp-certified? asms t))     ; W1: COMP predicative
             (pi--defined? (sequent-assumptions concl) t 0) #t))))  ; builder's word

;;; AN INSTANCE IS AN OBJECT TERM (FREF, 2026-10-29; F-1 / F-2 of meta-report/functoid-argument.tex).
;;; Written here, independently of the builder's `pi--non-object-witness'
;;; (primitive-inferences.scm).  RELATION: every symbol at an ARGUMENT position of T (any
;;; position but the head of an application and the functoid of an apply-functoid, binder
;;; variables excluded, symbols bound at that position excluded) is not HEAD-ONLY, and no
;;; lambdoid record sits at an argument position.  HEAD-ONLY: not a class-name constant, and
;;; a def-functoid name, a structure accessor, or a registered constant head (any kind) that
;;; no installed PRIMITIVE or DEFINITIONAL statement defines as an object -- an atomic
;;; statement  (= s u), (== s u), (= u s), (== u s)  or  (IN s C)  with s a whole side.
;;; The object definition a verdict rests on is noted as read (CERT-KEY-2).
(after-undo! (lambda () (set! *chk-objdef-index* #f)))
(define *chk-objdef-index* #f)              ; s -> the defining statement's name
(define *chk-objdef-size* -1)
(define (chk-objdef-rebuild!)
  (let ((t (make-strong-eqv-hash-table)))
    (hash-table-walk *theorem-table*
      (lambda (name f)
        (if (and (pair? f) (pair? (cdr f)) (pair? (cddr f)) (null? (cdddr f))
                 (memq (provenance-of name) '(primitive definitional)))
            (let ((rel (car f)) (l (cadr f)) (r (caddr f)))
              (for-each (lambda (s) (if (and (symbol? s) (not (hash-table-ref/default t s #f)))
                                        (hash-table-set! t s name)))
                        (cond ((memq rel '(= ==)) (list l r))
                              ((eq? rel 'IN) (list l))
                              (else '())))))))
    (set! *chk-objdef-index* t)
    (set! *chk-objdef-size* (hash-table/count *theorem-table*))))
(define (chk-objdef-of s)
  (if (not *chk-objdef-index*) (chk-objdef-rebuild!))
  (or (hash-table-ref/default *chk-objdef-index* s #f)
      (and (not (= *chk-objdef-size* (hash-table/count *theorem-table*)))
           (begin (chk-objdef-rebuild!)
                  (hash-table-ref/default *chk-objdef-index* s #f)))))
(define (chk-table-has? tbl-thunk s)
  (call-with-current-continuation
    (lambda (k) (with-exception-handler (lambda (c) (k #f))
                  (lambda () (and (hash-table-ref/default (tbl-thunk) s #f) #t))))))
(define (chk-head-only-symbol? s)
  (cond ((memq s *class-name-constants*) #f)
        ((memq s *reserved-symbols*) #t)                  ; a connective is no object (2026-12-15)
        ((chk-table-has? (lambda () *functoid-registry*) s) #t)
        ((chk-table-has? (lambda () *accessor-index*) s) #t)
        ((not (chk-table-has? (lambda () *constant-registry*) s)) #f)
        (else (let ((d (chk-objdef-of s)))
                (if d (begin (dg-note-read-def! d) #f) #t)))))
;;; The parts of a formula F that a term holds, as ((atom . bound) ...): connectives and quantifiers
;;; are read through, TRUTH and FALSITY are formulas there and no arguments (2026-12-15).
(define (chk-formula-parts f bd)
  (cond ((memq f '(TRUTH FALSITY)) '())
        ((not (and (pair? f) (list? f))) (list (cons f bd)))
        ((memq (car f) '(NOT AND OR IMPLIES IFF))
         (append-map (lambda (g) (chk-formula-parts g bd)) (cdr f)))
        ((and (memq (car f) '(FORALL FORSOME)) (= (length f) 3))
         (chk-formula-parts (caddr f) (cons (cadr f) bd)))
        (else (list (cons f bd)))))
;;; the argument-position items of T, as a list of (item . bound-symbols), by an explicit stack
(define (chk-argument-items t)
  (let loop ((todo (list (cons t '()))) (acc '()))
    (if (null? todo)
        acc
        (let* ((e (caar todo)) (bd (cdar todo)) (rest (cdr todo)))
          (cond
            ((or (symbol? e) (functoid? e)) (loop rest (cons (cons e bd) acc)))
            ((not (and (pair? e) (list? e))) (loop rest acc))
            (else
             (let* ((h (car e)) (n (length e))
                    (push (lambda (es b l) (append (map (lambda (x) (cons x b)) es) l)))
                    (head-items                ; what a HEAD contributes: a record's parts, a compound head
                     (lambda (hd l)
                       (cond ((symbol? hd) l)
                             ((functoid? hd)
                              (push (list (functoid-body hd))
                                    (append (map car (functoid-bindings hd)) bd)
                                    (push (map cdr (functoid-bindings hd)) bd l)))
                             (else (cons (cons hd bd) l))))))
               (cond
                 ((and (= n 3) (memq h '(IOTA COMP)))
                  (loop (append (chk-formula-parts (caddr e) (cons (cadr e) bd)) rest) acc))
                 ((and (= n 3) (memq h '(FORALL FORSOME)))
                  (loop (cons (cons (caddr e) (cons (cadr e) bd)) rest) acc))
                 ((and (= n 4) (eq? h 'IF))
                  (loop (append (chk-formula-parts (cadr e) bd) (push (cddr e) bd rest)) acc))
                 ((and (= n 4) (memq h '(SEP BIG-UNION VNB-LAMBDA)))
                  (let ((vs (let ((b (cadr e)))
                              (cond ((symbol? b) (list b))
                                    ((and (pair? b) (eq? (car b) 'LIST)) (cdr b))
                                    ((list? b) b)
                                    (else '())))))
                    (loop (cons (cons (caddr e) bd)
                                (if (eq? h 'SEP)
                                    (append (chk-formula-parts (cadddr e) (append vs bd)) rest)
                                    (cons (cons (cadddr e) (append vs bd)) rest)))
                          acc)))
                 ((and (eq? h 'apply-functoid) (>= n 2))
                  (loop (head-items (cadr e) (push (cddr e) bd rest)) acc))
                 (else
                  (loop (head-items h (push (cdr e) bd rest)) acc))))))))))
(define (chk-object-term? t)
  (chk-every (lambda (it)
               (let ((x (car it)))
                 (cond ((functoid? x) #f)
                       ((memq x (cdr it)) #t)
                       (else (not (chk-head-only-symbol? x))))))
             (chk-argument-items t)))

(register-rule-checker! 'forall-elim
  (lambda (rule hyps concl)
    (cond
      ((not (or (chk-arity? hyps 1) (chk-arity? hyps 2)))
       "forall-elim takes one hypothesis, or two with the owed definedness sequent")
      ((not (chk-goal=? (car hyps) concl)) "forall-elim may not change the goal")
      ((and (chk-arity? hyps 2)
            (let ((side (chk-goal (cadr hyps))))
              (not (and (pair? side) (eq? (car side) '=) (= (length side) 3)
                        (chk-same? (binary-left side) (binary-right side))
                        (chk-ctx=? (cadr hyps) concl)))))
       "the second hypothesis is not the owed definedness sequent  Gamma => t = t")
      ((chk-adds-nothing? (car hyps) concl) #t)   ; the instance was already there
      (else
       (let* ((asms  (chk-asms concl))
              (hyp   (car hyps))
              (delta (chk-added hyp concl))
              (side  (and (chk-arity? hyps 2) (binary-left (chk-goal (cadr hyps)))))
              (instance-seen #f)
              (functoid-seen #f)                ; the instance is a functoid (2026-10-01)
              (ok
               (chk-any
                (lambda (f)
                  (and (pair? f) (eq? (car f) 'FORALL) (= (length f) 3)
                       (chk-any
                        (lambda (inst)
                          (let ((b (chk-match (list (quantifier-var f))
                                              (quantifier-body f) inst)))
                            (and b
                                 (chk-ctx+? hyp concl (list inst))
                                 (begin (set! instance-seen #t) #t)
                                 (let ((t (chk-bound (quantifier-var f) b)))
                                   (or (not t)            ; x not in p: vacuous
                                       ;; a functoid is outside the range of quantification
                                       ;; (the user, 2026-10-01): a lambdoid record, or a
                                       ;; bare registered functoid name -- and that ends
                                       ;; the question; the certificate is not consulted
                                       (if (or (functoid? t)
                                               (and (symbol? t)
                                                    (call-with-current-continuation
                                                      (lambda (k)
                                                        (with-exception-handler (lambda (e) (k #f))
                                                          (lambda () (hash-table-ref/default *functoid-registry* t #f))))))
                                               (not (chk-object-term? t)))      ; FREF, 2026-10-29
                                           (begin (set! functoid-seen #t) #f)
                                           (if side
                                               (chk-same? side t)
                                               (chk-elim-certified? concl t))))))))
                        delta)))
                asms)))
         (cond
           (ok #t)
           (functoid-seen
            "forall-elim: the instance is a functoid, or is not an OBJECT term (a head-only symbol or a record outside head position): outside the range of quantification")
           ((not instance-seen)
            "the context gained no INSTANCE of any universal it holds")
           (side
            "the owed definedness sequent is not  t = t  for the term t the universal was instantiated at")
           (else
            "the instantiation term is not certified defined in the context, and no definedness sequent  t = t  is owed")))))))

;;; --- the discharging rules ---------------------------------------------

;;; assumption: the goal is TRUTH, or is in the context.  No hypotheses.
(register-rule-checker! 'assumption
  (lambda (rule hyps concl)
    (cond ((not (null? hyps)) "assumption takes no hypotheses")
          ((eq? (chk-goal concl) 'TRUTH) #t)
          ((chk-mem? (chk-goal concl) (chk-asms concl)) #t)
          (else "the goal is neither TRUTH nor an assumption of the context"))))

;;; theorem-assumption: the context gains the INSTALLED STATEMENT of some
;;; theorem (searched for in *theorem-table* by statement); the goal is
;;; unchanged.  This is the soundness boundary the kernel already guards by
;;; taking a NAME rather than a formula; the checker confirms the formula that
;;; arrived is one the table holds.
(register-rule-checker! 'theorem-assumption
  (lambda (rule hyps concl)
    (cond
      ((not (chk-arity? hyps 1)) "theorem-assumption takes one hypothesis")
      ((not (chk-goal=? (car hyps) concl)) "theorem-assumption may not change the goal")
      (else
       (let ((hyp (car hyps)))
         (if (chk-adds-nothing? hyp concl)
             #t                          ; the statement was already in the context
             (if (chk-any (lambda (f)
                            (and (chk-installed-theorem-name f)
                                 (chk-ctx+? hyp concl (list f))))
                          (chk-added hyp concl))
                 #t
                 "the formula the context gained is not the statement of any installed theorem")))))))

;;; cut: Gamma => L  and  Gamma, L => G.
(register-rule-checker! 'cut
  (lambda (rule hyps concl)
    (if (not (chk-arity? hyps 2))
        "cut takes exactly two hypotheses"
        (let* ((h1 (car hyps)) (h2 (cadr hyps)) (lemma (chk-goal h1)))
          (cond ((not (chk-ctx=? h1 concl))
                 "the lemma branch must run in the same context")
                ((not (chk-goal=? h2 concl)) "the main branch changed the goal")
                ((not (chk-ctx+? h2 concl (list lemma)))
                 "the main branch's context is not the old one plus the lemma")
                (else #t))))))

;;; weakening: the hypothesis context is INCLUDED in the conclusion's and the
;;; goal is the same.  Dropping assumptions is sound whatever is dropped.
(register-rule-checker! 'weakening
  (lambda (rule hyps concl)
    (cond ((not (chk-arity? hyps 1)) "weakening takes one hypothesis")
          ((not (chk-goal=? (car hyps) concl)) "weakening may not change the goal")
          ((not (chk-subset? (chk-asms (car hyps)) (chk-asms concl)))
           "weakening ADDED an assumption")
          (else #t))))

;;; detach: the context holds (IMPLIES p q) and p, and gains q.
(register-rule-checker! 'detach
  (lambda (rule hyps concl)
    (if (not (chk-arity? hyps 1))
        "detach takes one hypothesis"
        (let ((hyp (car hyps)) (asms (chk-asms concl)))
          (if (not (chk-goal=? hyp concl))
              "detach may not change the goal"
              (if (chk-any
                   (lambda (f)
                     (and (pair? f) (eq? (car f) 'IMPLIES) (= (length f) 3)
                          (chk-mem? (binary-left f) asms)
                          (chk-ctx+? hyp concl (list (binary-right f)))))
                   asms)
                  #t
                  "no context implication has its antecedent in the context and its consequent added"))))))

;;; backchain: the context holds (IMPLIES p G); the goal becomes p.
(register-rule-checker! 'backchain
  (lambda (rule hyps concl)
    (if (not (chk-arity? hyps 1))
        "backchain takes one hypothesis"
        (let ((hyp (car hyps)) (g (chk-goal concl)))
          (if (not (chk-ctx=? hyp concl))
              "backchain may not change the context"
              (if (chk-any
                   (lambda (f)
                     (and (pair? f) (eq? (car f) 'IMPLIES) (= (length f) 3)
                          (chk-same? (binary-right f) g)
                          (chk-same? (binary-left f) (chk-goal hyp))))
                   (chk-asms concl))
                  #t
                  "no context implication has the goal as its consequent and the hypothesis goal as its antecedent"))))))

;;; proof-by-contradiction: the context gains (NOT G) and the goal is FALSITY.
(register-rule-checker! 'proof-by-contradiction
  (lambda (rule hyps concl)
    (cond ((not (chk-arity? hyps 1)) "proof-by-contradiction takes one hypothesis")
          ((not (eq? (chk-goal (car hyps)) 'FALSITY))
           "the hypothesis goal must be FALSITY")
          ((not (chk-ctx+? (car hyps) concl (list (make-not (chk-goal concl)))))
           "the context must gain exactly the NEGATION of the goal")
          (else #t))))

;;; contraposition: RETIRED 2026-10-08 with pi-contraposit!, which had no caller.

;;; --- equality ----------------------------------------------------------

;;; eq-subst: the context holds s = t or s == t (in either orientation, under
;;; either head); the hypothesis goal is the goal with SOME occurrences of s
;;; replaced by t, and differs from it.
(register-rule-checker! 'eq-subst
  (lambda (rule hyps concl)
    (if (not (chk-arity? hyps 1))
        "eq-subst takes one hypothesis"
        (let* ((hyp (car hyps))
               (g   (chk-goal concl))
               (g2  (chk-goal hyp)))
          (cond
            ((not (chk-ctx=? hyp concl)) "eq-subst may not change the context")
            ((chk-same? g g2) "eq-subst changed nothing")
            ((chk-any
              (lambda (f)
                (and (pair? f) (memq (car f) '(= ==)) (= (length f) 3)
                     (or (chk-replaced? g g2 (binary-left f) (binary-right f))
                         (chk-replaced? g g2 (binary-right f) (binary-left f)))))
              (chk-asms concl))
             #t)
            (else "the new goal is not the old one rewritten by a context equation"))))))

;;; reflexivity: the goal is TRUTH, or (= u v) with u and v the same term AND u
;;; certified DEFINED in the conclusion's context.  The strict  t = t  asserts that
;;; t denotes, so the definedness condition is part of the rule, not policy: the
;;; checker re-runs the builder's certificate `pi--defined?', as the forall-elim
;;; checker does (the user's decision, 2026-10-10, META round 3; until then the
;;; checker accepted  t = t  for ANY t, a checker-only gap found 2026-10-09).
(register-rule-checker! 'reflexivity
  (lambda (rule hyps concl)
    (let ((g (chk-goal concl)))
      (cond ((not (null? hyps)) "reflexivity takes no hypotheses")
            ((eq? g 'TRUTH) #t)
            ((not (and (pair? g) (eq? (car g) '=) (= (length g) 3)
                       (chk-same? (binary-left g) (binary-right g))))
             "the goal is not  t = t  for one and the same t")
            ((chk-impredicative-comp-certified? (chk-asms concl) (binary-left g))   ; W1
             "t = t  for a term with an IMPREDICATIVE COMP, whose definedness NBG comprehension does not certify")
            ((pi--defined? (sequent-assumptions concl) (binary-left g) 0) #t)
            (else "t = t  for a term the context does not certify DEFINED")))))

;;; quasi-reflexivity: the goal is (== u v) with u and v the same term.
(register-rule-checker! 'quasi-reflexivity
  (lambda (rule hyps concl)
    (let ((g (chk-goal concl)))
      (cond ((not (null? hyps)) "quasi-reflexivity takes no hypotheses")
            ((and (pair? g) (eq? (car g) '==) (= (length g) 3)
                  (chk-same? (binary-left g) (binary-right g)))
             #t)
            (else "the goal is not  t == t  for one and the same t")))))

;;; --- conditional terms -------------------------------------------------

;;; if-true:  branch 1 proves the condition p; branch 2 keeps the goal and
;;; gains the equation (= (IF p a b) a).  The IF term is read off that equation.
(define (chk-if-rule true?)
  (lambda (rule hyps concl)
    (if (not (chk-arity? hyps 2))
        "the IF rules take exactly two hypotheses"
        (let* ((h1 (car hyps)) (h2 (cadr hyps))
               (cond-goal (chk-goal h1)))
          (cond
            ((not (chk-ctx=? h1 concl)) "the condition branch changed the context")
            ((not (chk-goal=? h2 concl)) "the main branch changed the goal")
            ((and (not true?)
                  (not (and (pair? cond-goal) (eq? (car cond-goal) 'NOT)
                            (= (length cond-goal) 2))))
             "if-false must post the NEGATED condition")
            ((chk-adds-nothing? h2 concl) #t)  ; the equation was already there
            (else
             (let ((p (if true? cond-goal (not-body cond-goal))))
               (if (chk-any
                    (lambda (e)
                      ;; since 2026-10-08: the QUASI-equation, or the strict one when the
                      ;; branch is certified defined (a strict = certifies the branch itself)
                      (and (pair? e) (memq (car e) '(= ==)) (= (length e) 3)
                           (let ((lhs (binary-left e)))
                             (and (pair? lhs) (eq? (car lhs) 'IF) (= (length lhs) 4)
                                  (chk-same? (cadr lhs) p)
                                  (chk-same? (binary-right e)
                                             (if true? (caddr lhs) (cadddr lhs)))
                                  (or (eq? (car e) '==)
                                      (chk-elim-certified? concl (binary-right e)))
                                  (chk-ctx+? h2 concl (list e))))))
                    (chk-added h2 concl))
                   #t
                   "the main branch did not gain the IF equation for the branch proved"))))))))

(register-rule-checker! 'if-true  (chk-if-rule #t))
(register-rule-checker! 'if-false (chk-if-rule #f))

;;; --- the structure eliminators -----------------------------------------

;;; cartesian-intro: goal (IN (LIST e1..en) (CARTESIAN A1..An)); one hypothesis
;;; per component, same context, goal (IN e_i A_i).
(register-rule-checker! 'cartesian-intro
  (lambda (rule hyps concl)
    (let ((g (chk-goal concl)))
      (if (not (and (pair? g) (eq? (car g) 'IN) (= (length g) 3)
                    (pair? (cadr g)) (eq? (car (cadr g)) 'LIST)
                    (pair? (caddr g)) (eq? (car (caddr g)) 'CARTESIAN)))
          "the goal is not  [e1..en] in CARTESIAN(A1..An)"
          (let ((elems (cdr (cadr g))) (sets (cdr (caddr g))))
            (cond
              ((not (= (length elems) (length sets)))
               "the tuple and the product have different lengths")
              ((not (chk-arity? hyps (length elems)))
               "one hypothesis per component is required")
              ((not (chk-every2
                     (lambda (h pair)
                       (and (chk-ctx=? h concl)
                            (chk-same? (chk-goal h)
                                       (list 'IN (car pair) (cdr pair)))))
                     hyps (map cons elems sets)))
               "a hypothesis is not the membership of its component")
              (else #t)))))))

;;; cartesian-elim (k): the context holds [e1..en] in CARTESIAN(A1..An) and
;;; gains (IN e_k A_k); the membership itself stays.
(register-rule-checker! 'cartesian-elim
  (lambda (rule hyps concl)
    (if (not (and (pair? rule) (= (length rule) 2) (exact-integer? (cadr rule))))
        "the cartesian-elim tag must carry the index"
        (let ((k (cadr rule)))
          (if (not (chk-arity? hyps 1))
              "cartesian-elim takes one hypothesis"
              (let ((hyp (car hyps)))
                (if (not (chk-goal=? hyp concl))
                    "cartesian-elim may not change the goal"
                    (if (chk-any
                         (lambda (f)
                           (and (pair? f) (eq? (car f) 'IN) (= (length f) 3)
                                (pair? (cadr f)) (eq? (car (cadr f)) 'LIST)
                                (pair? (caddr f)) (eq? (car (caddr f)) 'CARTESIAN)
                                (let ((elems (cdr (cadr f))) (sets (cdr (caddr f))))
                                  (and (= (length elems) (length sets))
                                       (<= 1 k) (<= k (length elems))
                                       (chk-ctx+? hyp concl
                                                  (list (list 'IN
                                                              (list-ref elems (- k 1))
                                                              (list-ref sets (- k 1)))))))))
                         (chk-asms concl))
                        #t
                        "no CARTESIAN membership in the context yields the component added"))))))))

;;; tuples-intro: goal (IN (LIST e1..en) (TUPLES A)); one hypothesis (IN e_i A)
;;; per component.  K1FIX (2026-11-19, the user's decision): for the EMPTY tuple, the class A must
;;; be certified defined in the context (chk-elim-certified?), or the one hypothesis is the owed
;;; definedness sequent  Gamma => A = A.  (With a component, (IN e1 A) certifies A.)  Without the
;;; condition the empty tuple closed [] in TUPLES(i) for a non-denoting i: FALSITY (K1ARG K1-1).
(define (chk-owed-eq-of? h concl t)       ; h is  Gamma => t = t  in the conclusion's context
  (let ((side (chk-goal h)))
    (and (pair? side) (eq? (car side) '=) (= (length side) 3)
         (chk-same? (binary-left side) t) (chk-same? (binary-right side) t)
         (chk-ctx=? h concl))))
(register-rule-checker! 'tuples-intro
  (lambda (rule hyps concl)
    (let ((g (chk-goal concl)))
      (if (not (and (pair? g) (eq? (car g) 'IN) (= (length g) 3)
                    (pair? (cadr g)) (eq? (car (cadr g)) 'LIST)
                    (pair? (caddr g)) (eq? (car (caddr g)) 'TUPLES)
                    (= (length (caddr g)) 2)))
          "the goal is not  [e1..en] in TUPLES(A)"
          (let ((elems (cdr (cadr g))) (a (cadr (caddr g))))
            (cond
              ((null? elems)
               (cond ((chk-arity? hyps 1)
                      (if (chk-owed-eq-of? (car hyps) concl a) #t
                          "the empty tuple's one hypothesis is not the owed definedness sequent  Gamma => A = A"))
                     ((not (chk-arity? hyps 0))
                      "the empty tuple takes no hypothesis, or the owed  Gamma => A = A")
                     ((chk-elim-certified? concl a) #t)
                     (else "the empty tuple: A is not certified defined in the context, and no definedness sequent  A = A  is owed")))
              ((not (chk-arity? hyps (length elems)))
               "one hypothesis per component is required")
              ((not (chk-every2 (lambda (h e)
                                  (and (chk-ctx=? h concl)
                                       (chk-same? (chk-goal h) (list 'IN e a))))
                                hyps elems))
               "a hypothesis is not the membership of its component in A")
              (else #t)))))))

;;; tuples-elim (k): the context holds [e1..en] in TUPLES(A) and gains
;;; (IN e_k A).
(register-rule-checker! 'tuples-elim
  (lambda (rule hyps concl)
    (if (not (and (pair? rule) (= (length rule) 2) (exact-integer? (cadr rule))))
        "the tuples-elim tag must carry the index"
        (let ((k (cadr rule)))
          (if (not (chk-arity? hyps 1))
              "tuples-elim takes one hypothesis"
              (let ((hyp (car hyps)))
                (if (not (chk-goal=? hyp concl))
                    "tuples-elim may not change the goal"
                    (if (chk-any
                         (lambda (f)
                           (and (pair? f) (eq? (car f) 'IN) (= (length f) 3)
                                (pair? (cadr f)) (eq? (car (cadr f)) 'LIST)
                                (pair? (caddr f)) (eq? (car (caddr f)) 'TUPLES)
                                (= (length (caddr f)) 2)
                                (let ((elems (cdr (cadr f))))
                                  (and (<= 1 k) (<= k (length elems))
                                       (chk-ctx+? hyp concl
                                                  (list (list 'IN (list-ref elems (- k 1))
                                                              (cadr (caddr f)))))))))
                         (chk-asms concl))
                        #t
                        "no TUPLES membership in the context yields the component added"))))))))

;;; union-intro (k): goal (IN x (UNION S1..Sn)); the first hypothesis (IN x S_k).
;;; K1FIX (2026-11-19, the user's decision): every OTHER entry S_j must be S_k itself, certified
;;; defined in the context (chk-elim-certified?), or covered by a further hypothesis, the owed
;;; definedness sequent  Gamma => S_j = S_j; every further hypothesis is such a sequent for some
;;; entry.  Without the condition the rule closed [] in UNION(TUPLES(SET), i) for a non-denoting i,
;;; whose strictness then certified i: FALSITY (K1ARG K1-2).
(register-rule-checker! 'union-intro
  (lambda (rule hyps concl)
    (let ((g (chk-goal concl)))
      (cond
        ((not (and (pair? rule) (= (length rule) 2) (exact-integer? (cadr rule))))
         "the union-intro tag must carry the index")
        ((not (and (pair? g) (eq? (car g) 'IN) (= (length g) 3)
                   (pair? (caddr g)) (eq? (car (caddr g)) 'UNION)))
         "the goal is not a UNION membership")
        ((null? hyps) "union-intro takes the membership hypothesis, then the owed definedness sequents")
        (else
         (let* ((k (cadr rule)) (sets (cdr (caddr g)))
                (sk (and (<= 1 k) (<= k (length sets)) (list-ref sets (- k 1)))))
           (cond ((not sk) "the index is out of range")
                 ((not (chk-ctx=? (car hyps) concl)) "the context changed")
                 ((not (chk-same? (chk-goal (car hyps)) (list 'IN (cadr g) sk)))
                  "the hypothesis is not membership in the k-th set")
                 ((not (chk-every (lambda (h) (chk-any (lambda (s) (chk-owed-eq-of? h concl s)) sets))
                                  (cdr hyps)))
                  "a further hypothesis is not the owed definedness sequent  Gamma => S_j = S_j  of an entry")
                 ((not (chk-every (lambda (s)
                                    (or (chk-same? s sk)
                                        (chk-any (lambda (h) (chk-owed-eq-of? h concl s)) (cdr hyps))
                                        (chk-elim-certified? concl s)))
                                  sets))
                  "an entry other than the k-th is not certified defined in the context, and no definedness sequent  S_j = S_j  is owed")
                 (else #t))))))))

;;; union-elim: the context holds (IN x (UNION S1..Sn)); it is replaced, in one
;;; branch per set, by (IN x S_i); the goal is the same in every branch.
(register-rule-checker! 'union-elim
  (lambda (rule hyps concl)
    (if (chk-any
         (lambda (f)
           (and (pair? f) (eq? (car f) 'IN) (= (length f) 3)
                (pair? (caddr f)) (eq? (car (caddr f)) 'UNION)
                (let ((sets (cdr (caddr f))) (x (cadr f)))
                  (and (= (length hyps) (length sets))
                       (chk-every2
                        (lambda (h s)
                          (and (chk-goal=? h concl)
                               (chk-ctx-+? h concl (list f) (list (list 'IN x s)))))
                        hyps sets)))))
         (chk-asms concl))
        #t
        "no UNION membership in the context was split into one branch per set")))

;;; intersection-intro: goal (IN x (INTERSECTION S1..Sn)); one hypothesis
;;; (IN x S_i) per set.
(register-rule-checker! 'intersection-intro
  (lambda (rule hyps concl)
    (let ((g (chk-goal concl)))
      (if (not (and (pair? g) (eq? (car g) 'IN) (= (length g) 3)
                    (pair? (caddr g)) (eq? (car (caddr g)) 'INTERSECTION)))
          "the goal is not an INTERSECTION membership"
          (let ((sets (cdr (caddr g))) (x (cadr g)))
            (cond
              ((null? sets) "an INTERSECTION of no sets has every object as a member")     ; 2026-12-16
              ((not (chk-arity? hyps (length sets)))
               "one hypothesis per set is required")
              ((not (chk-every2 (lambda (h s)
                                  (and (chk-ctx=? h concl)
                                       (chk-same? (chk-goal h) (list 'IN x s))))
                                hyps sets))
               "a hypothesis is not membership in its set")
              (else #t)))))))

;;; intersection-elim (k): the context holds (IN x (INTERSECTION S1..Sn)) and
;;; gains (IN x S_k).
(register-rule-checker! 'intersection-elim
  (lambda (rule hyps concl)
    (if (not (and (pair? rule) (= (length rule) 2) (exact-integer? (cadr rule))))
        "the intersection-elim tag must carry the index"
        (let ((k (cadr rule)))
          (if (not (chk-arity? hyps 1))
              "intersection-elim takes one hypothesis"
              (let ((hyp (car hyps)))
                (if (not (chk-goal=? hyp concl))
                    "intersection-elim may not change the goal"
                    (if (chk-any
                         (lambda (f)
                           (and (pair? f) (eq? (car f) 'IN) (= (length f) 3)
                                (pair? (caddr f)) (eq? (car (caddr f)) 'INTERSECTION)
                                (let ((sets (cdr (caddr f))))
                                  (and (<= 1 k) (<= k (length sets))
                                       (chk-ctx+? hyp concl
                                                  (list (list 'IN (cadr f)
                                                              (list-ref sets (- k 1)))))))))
                         (chk-asms concl))
                        #t
                        "no INTERSECTION membership in the context yields the component added"))))))))

;;; --- the reduction rules -----------------------------------------------
;;; Each is checked by CONTRACTING INDEPENDENTLY: the contraction is written
;;; here, in three lines, and the relation tested is that the new goal is the
;;; old one with some licensed redexes contracted.  Nothing of the kernel's
;;; reducer is called.  nth-reduce and length-reduce license each contraction
;;; by the definedness of its list (2026-10-12, R4: see `chk-list-reduction').

;;; nth-reduce: (NTH k (LIST a1..an)) -> a_k, anywhere in the goal.
(define (chk-nth-redex? e)
  (and (pair? e) (eq? (car e) 'NTH) (= (length e) 3)
       (exact-integer? (cadr e))
       (pair? (caddr e)) (eq? (car (caddr e)) 'LIST)
       (<= 1 (cadr e)) (<= (cadr e) (length (cdr (caddr e))))))

(define (chk-nth-contract e)
  (list-ref (cdr (caddr e)) (- (cadr e) 1)))

(register-rule-checker! 'nth-reduce
  (lambda (rule hyps concl)
    (chk-list-reduction 'nth-reduce hyps concl chk-nth-redex? chk-nth-contract caddr)))

;;; length-reduce: (LENGTH (LIST a1..an)) -> n, anywhere in the goal.
(define (chk-length-redex? e)
  (and (pair? e) (eq? (car e) 'LENGTH) (= (length e) 2)
       (pair? (cadr e)) (eq? (car (cadr e)) 'LIST)))

(define (chk-length-contract e) (length (cdr (cadr e))))

(register-rule-checker! 'length-reduce
  (lambda (rule hyps concl)
    (chk-list-reduction 'length-reduce hyps concl chk-length-redex? chk-length-contract cadr)))

;;; LIST DEFINEDNESS (2026-10-12, repair R4; the user's decision of 2026-10-12).  A literal list
;;; denotes exactly when every component is a set (the list doctrine, 2026-10-01); NTH and LENGTH
;;; are strict.  THE RELATION, for both rules: the first hypothesis has the conclusion's context and
;;; a goal REACHABLE from the conclusion's goal by contractions of redexes (a created redex
;;; included), each taken at a position where its LIST is
;;;   (i)  certified defined in the LOCAL context of the position, or
;;;   (ii) OWED: one of the further hypotheses is  Gamma => L = L  for that very list, Gamma the
;;;        conclusion's context, and L mentions no variable bound on the path to the position;
;;; and every further hypothesis is such an owed sequent  L = L  for a literal LIST.  The walk, the
;;; local context (formulas mentioning a crossed bound variable dropped, an IMPLIES antecedent
;;; reaching its consequent, the AND / OR increments read off the two sides as for the macete, and
;;; -- under the fluid *rkw--binder-domains?* -- `x in A' in the body of a term binder over A),
;;; the certificate of the position (`rkw--value-certified?') and the bound-variable proviso
;;; (`rkw--mentions-path-bvar?') are the macete checker's, rule-checkers-rewrite.scm, which loads
;;; after this file and is called at check time.  The contraction itself is the one written above.
;;; CONTROL: the inference of nth-r on NTH(1, [0, SET]) = 0 with no owed sequent -- the old
;;; one-hypothesis inference -- is refused (test-suite.scm).
(define *chk-list-red-reason* #f)

(define (chk-owed-list-sequent? h concl)
  (let ((g (chk-goal h)))
    (and (chk-ctx=? h concl)
         (pair? g) (eq? (car g) '=) (= (length g) 3)
         (chk-same? (cadr g) (caddr g))
         (pair? (cadr g)) (eq? (car (cadr g)) 'LIST))))

(define (chk-list-reduction tag hyps concl redex? contract list-of)
  (let ((name (symbol->string tag)))
    (cond
      ((null? hyps) (string-append name " takes at least one hypothesis"))
      ((not (chk-ctx=? (car hyps) concl)) (string-append name " may not change the context"))
      ((chk-same? (chk-goal (car hyps)) (chk-goal concl)) (string-append name " changed nothing"))
      ((not (chk-every (lambda (h) (chk-owed-list-sequent? h concl)) (cdr hyps)))
       (string-append "a further hypothesis of " name
                      " is not an owed definedness sequent  Gamma => L = L  for a literal LIST"))
      (else
       (let ((minors (map chk-goal (cdr hyps))))
         (define (explain a b ctx)
           (if (and (pair? a) (redex? a))
               (let ((L (list-of a)))
                 (if (rkw--value-discharged? L ctx minors)
                     (if (eq? #t (rkw--walk (contract a) b explain ctx)) #t 'no)
                     (begin
                       (set! *chk-list-red-reason*
                             (string-append "the list " (rkw--brief L)
                                            " is not certified defined in the local context of"
                                            " the redex, and no definedness sequent  L = L  is"
                                            " owed for it (or it mentions a variable bound there)"))
                       'no)))
               'no))
         (fluid-let ((*chk-list-red-reason* #f))
           (let ((r (rkw--with-binder-domains
                     (lambda () (rkw--walk (chk-goal concl) (chk-goal (car hyps)) explain (chk-asms concl))))))
             (cond ((eq? r #t) #t)
                   (*chk-list-red-reason* *chk-list-red-reason*)
                   ((string? r) r)
                   (else (string-append "the new goal is not the old one with " name
                                        " redexes contracted"))))))))))

;;; functoid-beta: (apply-functoid <lambdoid> v1..vn) -> body[x_i := v_i],
;;; a PARALLEL substitution, anywhere in the goal.
(define (chk-functoid-redex? e)
  (and (pair? e) (eq? (car e) 'apply-functoid) (>= (length e) 3)
       (functoid? (cadr e))
       (= (length (functoid-bindings (cadr e))) (length (cddr e)))))

(define (chk-functoid-contract e)
  (let ((ftd (cadr e)))
    (subst-free* (map cons (map car (functoid-bindings ftd)) (cddr e))
                 (functoid-body ftd))))

(register-rule-checker! 'functoid-beta
  (lambda (rule hyps concl)
    (cond ((not (chk-arity? hyps 1)) "functoid-beta takes one hypothesis")
          ((not (chk-ctx=? (car hyps) concl)) "functoid-beta may not change the context")
          ((chk-same? (chk-goal (car hyps)) (chk-goal concl)) "functoid-beta changed nothing")
          ((chk-contracts? (chk-goal concl) (chk-goal (car hyps))
                           chk-functoid-redex? chk-functoid-contract) #t)
          (else "the new goal is not the old one with functoid applications contracted"))))

;;; --- the induction schemata --------------------------------------------
;;; These have no choices to make: the hypothesis goals ARE the two (or three)
;;; instances of the schema, and the checker states them from the expression
;;; layer and compares.

;;; W1 (METACORE finding 2, 2026-11-04): THE INDUCTION BODY MUST BE PREDICATIVE.  Each of
;;; the three schemata below is derived in NBG through the class {n | body} (the least
;;; element of its complement in NN, resp. ORD), which NBG has only when every quantifier
;;; of the body is confined to sets.  Induction at an arbitrary class formula is a known
;;; strengthening of NBG, which VNB does not assume.  The test is the checker's own
;;; comprehension relation (`rcs--comp-unconfined-binder', rule-checkers-schema.scm),
;;; applied to COMP(n, body); the builder is not consulted.
(define (chk-induction-body-impredicative v body)
  (rcs--comp-unconfined-binder (list 'COMP v body)))

;;; W1B (2026-11-05; the user's decision 3 of W1-CENSUS-REPORT.md s.6): finding 2 is enforced
;;; WARN-ONLY until the census is empty.  An impredicative induction body is ACCEPTED and
;;; recorded in `*nbg-induction-census*'; the end of the load prints the list
;;; (`;; NBG induction census: N impredicative induction(s)', with file and theorem) and a strict
;;; load stays green.  THE SWITCH: set `*nbg-induction-fatal?*' to #t (the one line below) and
;;; the three checkers refuse again, as patch 11 had them.  A record is the vector
;;; #(RULE VAR OFFENDER-TEXT FILE THEOREM); THEOREM is filled by the `qed' that closes the proof
;;; (`nbg-induction-census-name!', interactive.scm) and stays #f when no qed closed it.
;;; THE SWITCH IS ON (W1N, 2026-11-07; prepared; lands when the census is empty): the census of
;;; the bundle reached 0, so an impredicative induction body is now REFUSED by the three checkers
;;; (nn-induction, transfinite-induction, transfinite-induction-3cases), as patch 11 had them, and
;;; nothing is recorded.  `(fluid-let ((*nbg-induction-fatal?* #f)) ...)' restores the warn-only
;;; mode locally (the suite's warn-only checks bind it so).
(define *nbg-induction-fatal?* #t)
(define *nbg-induction-census* '())

(define (nbg--current-file)
  (call-with-current-continuation
    (lambda (k)
      (with-exception-handler
        (lambda (e) (k #f))
        (lambda () (->namestring (current-load-pathname)))))))

;;; Returns the refusal string when the induction must be refused, else #f (accepted; an
;;; impredicative body is then recorded).
(define (chk-induction-nbg-verdict rule v body)
  (let ((o (chk-induction-body-impredicative v body)))
    (cond ((not o) #f)
          (*nbg-induction-fatal?*
           (string-append (symbol->string rule)
                          ": NBG refuses this induction -- its body has a binder not confined to sets"))
          (#t
           (set! *nbg-induction-census*
                 (cons (vector rule v (rcs--offender-text o) (nbg--current-file) #f)
                       *nbg-induction-census*))
           #f))))

(define (nbg-induction-census-name! name)
  (for-each (lambda (r) (if (not (vector-ref r 4)) (vector-set! r 4 name)))
            *nbg-induction-census*))

(define (nbg-induction-census-close!)
  (nbg-induction-census-name! '|(no qed)|))

;;; One line per distinct (rule, variable, file, theorem): a step tried on a scratch copy
;;; (a probe, a preamble attempt) and then retried records the same site twice.
(define (nbg-induction-census-sites)
  (let loop ((rs (reverse *nbg-induction-census*)) (seen '()) (out '()))
    (if (null? rs) (reverse out)
        (let* ((r (car rs))
               (key (list (vector-ref r 0) (vector-ref r 1) (vector-ref r 3) (vector-ref r 4))))
          (if (member key seen) (loop (cdr rs) seen out)
              (loop (cdr rs) (cons key seen) (cons r out)))))))

(define (report-nbg-induction-census!)
  (let ((rs (nbg-induction-census-sites)))
    (display ";; NBG induction census: ") (display (length rs))
    (display " impredicative induction(s)")
    (if *nbg-induction-fatal?* (display " [fatal: such an induction is REFUSED]")
        (display " [warn-only: accepted and listed]"))
    (newline)
    (for-each (lambda (r)
                (display ";;   ") (display (vector-ref r 0))
                (display " on ") (display (vector-ref r 1))
                (display "  file ") (display (or (vector-ref r 3) "?"))
                (display "  theorem ") (display (or (vector-ref r 4) "(no qed)"))
                (display "  -- ") (display (vector-ref r 2)) (newline))
              rs)
    (length rs)))

;;; nn-induction: goal (FORALL n (IMPLIES (IN n NN) body));
;;;   base  body[n := 0]
;;;   step  (FORALL n (IMPLIES (IN n NN) (IMPLIES body body[n := (succ n)])))
(register-rule-checker! 'nn-induction
  (lambda (rule hyps concl)
    (let ((g (chk-goal concl)))
      (if (not (and (pair? g) (eq? (car g) 'FORALL) (= (length g) 3)
                    (let ((b (quantifier-body g)))
                      (and (pair? b) (eq? (car b) 'IMPLIES) (= (length b) 3)
                           (equal? (binary-left b)
                                   (list 'IN (quantifier-var g) 'NN))))))
          "the goal is not  forall n in NN. body  with n outermost"
       (if (constant-symbol? (quantifier-var g))         ; KREPAIR: NN itself, ...
          "nn-induction: the induction variable is a constant, hence free in the context"
          (let* ((n     (quantifier-var g))
                 (inner (binary-right (quantifier-body g)))
                 (base  (subst-free n 0 inner))
                 (step  (list 'FORALL n
                              (list 'IMPLIES (list 'IN n 'NN)
                                    (list 'IMPLIES inner
                                          (subst-free n (list 'succ n) inner))))))
            (cond
              ((chk-induction-nbg-verdict 'nn-induction n inner) => (lambda (why) why))   ; W1B: warn-only
              ((not (chk-arity? hyps 2)) "nn-induction takes exactly two hypotheses")
              ((not (and (chk-ctx=? (car hyps) concl) (chk-ctx=? (cadr hyps) concl)))
               "nn-induction may not change the context")
              ((not (chk-same? (chk-goal (car hyps)) base))
               "the first hypothesis is not the BASE case body[n := 0]")
              ((not (chk-same? (chk-goal (cadr hyps)) step))
               "the second hypothesis is not the STEP case")
              (else #t))))))))

;;; The induction hypothesis shared by the two transfinite schemata:
;;;   (FORALL b (IMPLIES (ORD-LT b var) P[var := b]))
;;; B is read off the hypothesis the kernel produced, never minted, and must be
;;; a variable that captures nothing: distinct from VAR and not free in P, in
;;; the goal or in the context.
(define (chk-tfi-beta hypg)
  ;; the bound variable of the IH inside a transfinite-induction hypothesis
  (and (pair? hypg) (eq? (car hypg) 'FORALL) (= (length hypg) 3)
       (let ((b (quantifier-body hypg)))
         (and (pair? b) (eq? (car b) 'IMPLIES) (= (length b) 3)
              (let ((ante (binary-left b)))
                (and (pair? ante) (eq? (car ante) 'AND) (= (length ante) 3)
                     (let ((ih (binary-right ante)))
                       (and (pair? ih) (eq? (car ih) 'FORALL) (= (length ih) 3)
                            (quantifier-var ih)))))))))

(define (chk-tfi-goal-parts g)
  ;; (var . P) for a goal  forall var in ORD. P
  (and (pair? g) (eq? (car g) 'FORALL) (= (length g) 3)
       (not (constant-symbol? (quantifier-var g)))       ; KREPAIR: ORD itself, ...
       (let ((b (quantifier-body g)))
         (and (pair? b) (eq? (car b) 'IMPLIES) (= (length b) 3)
              (equal? (binary-left b) (list 'IN (quantifier-var g) 'ORD))
              (cons (quantifier-var g) (binary-right b))))))

(define (chk-tfi-beta-ok? beta var p concl)
  (and (symbol? beta)
       (not (eq? beta var))
       (not (constant-symbol? beta))
       (not (memq beta (free-vars p)))
       (not (memq beta (chk-ctx-free-vars (chk-asms concl))))))

(register-rule-checker! 'transfinite-induction
  (lambda (rule hyps concl)
    (let ((parts (chk-tfi-goal-parts (chk-goal concl))))
      (cond
        ((not parts) "the goal is not  forall var in ORD. P  with var outermost")
        ((chk-induction-nbg-verdict 'transfinite-induction (car parts) (cdr parts)) => (lambda (why) why))   ; W1B: warn-only
        ((not (chk-arity? hyps 1)) "transfinite-induction takes one hypothesis")
        ((not (chk-ctx=? (car hyps) concl)) "the context changed")
        (else
         (let* ((var  (car parts))
                (p    (cdr parts))
                (beta (chk-tfi-beta (chk-goal (car hyps)))))
           (cond
             ((not beta) "the hypothesis does not carry an induction hypothesis")
             ((not (chk-tfi-beta-ok? beta var p concl))
              "the induction variable is not fresh for P and the context")
             ((not (chk-same?
                    (chk-goal (car hyps))
                    (list 'FORALL var
                          (list 'IMPLIES
                                (list 'AND (list 'IN var 'ORD)
                                      (list 'FORALL beta
                                            (list 'IMPLIES (list 'ORD-LT beta var)
                                                  (subst-free var beta p))))
                                p))))
              "the hypothesis is not the strong-induction step for this goal")
             (else #t))))))))

(register-rule-checker! 'transfinite-induction-3cases
  (lambda (rule hyps concl)
    (let ((parts (chk-tfi-goal-parts (chk-goal concl))))
      (cond
        ((not parts) "the goal is not  forall var in ORD. P  with var outermost")
        ((chk-induction-nbg-verdict 'transfinite-induction-3cases (car parts) (cdr parts)) => (lambda (why) why))   ; W1B: warn-only
        ((not (chk-arity? hyps 3))
         "transfinite-induction-3cases takes exactly three hypotheses")
        ((not (chk-every (lambda (h) (chk-ctx=? h concl)) hyps))
         "the context changed")
        (else
         (let* ((var  (car parts))
                (p    (cdr parts))
                (beta (chk-tfi-beta (chk-goal (caddr hyps)))))
           (cond
             ((not beta) "the limit case carries no induction hypothesis")
             ((not (chk-tfi-beta-ok? beta var p concl))
              "the induction variable is not fresh for P and the context")
             ((not (chk-same? (chk-goal (car hyps)) (subst-free var 0 p)))
              "the first hypothesis is not the BASE case P[var := 0]")
             ((not (chk-same?
                    (chk-goal (cadr hyps))
                    (list 'FORALL var
                          (list 'IMPLIES (list 'AND (list 'IN var 'ORD) p)
                                (subst-free var (list 'succ_ORD var) p)))))
              "the second hypothesis is not the SUCCESSOR case")
             ((not (chk-same?
                    (chk-goal (caddr hyps))
                    (list 'FORALL var
                          (list 'IMPLIES
                                (list 'AND (list 'LIMIT-ORD var)
                                      (list 'FORALL beta
                                            (list 'IMPLIES (list 'ORD-LT beta var)
                                                  (subst-free var beta p))))
                                p))))
              "the third hypothesis is not the LIMIT case")
             (else #t))))))))

;;; =======================================================================
;;; ARMING
;;;
;;; Called by load.scm after the last checker file and before the first proof,
;;; and by a probe through the shim.  Every head in TRUSTED-HEADS that has no
;;; checker of its own is registered as ACCEPTED ON TRUST and LISTED, so the
;;; switch can already be on while a group of checkers is still being written.
;;; A silent acceptance would be worse than no check at all.
;;;
;;; The list is passed IN rather than read off *kernel-rule-tags*, because
;;; tactics-help.scm (where that table lives) loads two thousand lines of
;;; load.scm later than the arming, long after the first proof.  On a BAND,
;;; where everything is loaded, `dg-check-arm!' reads the table directly.

(define *dg-trusted-rule-heads* '())

(define (trusted-rule-heads) *dg-trusted-rule-heads*)

(define (dg-check-arm!)
  (dg-check-arm-with! (map car *kernel-rule-tags*)))

(define (dg-check-arm-with! trusted-heads)
  (set! *dg-trusted-rule-heads* '())
  (for-each
   (lambda (tag)
     (if (not (rule-checker-for tag))
         (begin
           (set! *dg-trusted-rule-heads* (cons tag *dg-trusted-rule-heads*))
           (register-rule-checker! tag (lambda (rule hyps concl) #t)))))
   trusted-heads)
  (set! *dg-trusted-rule-heads* (reverse *dg-trusted-rule-heads*))
  (set! *dg-check-inferences?* #t)
  (display ";VNB inference checking: ON, ")
  (display (- (length (registered-rule-checkers))
              (length *dg-trusted-rule-heads*)))
  (display " rule(s) checked")
  (if (null? *dg-trusted-rule-heads*)
      (display ", none accepted on trust.")
      (begin
        (display ", ACCEPTED ON TRUST:")
        (for-each (lambda (t) (display " ") (display t)) *dg-trusted-rule-heads*)
        (display ".")))
  (newline))

(define (dg-check-report!)
  (display ";VNB inference checking: ")
  (display *dg-checked-count*)
  (display " inference(s) verified.")
  (newline)
  *dg-checked-count*)
