;;; ordinals.scm -- ordinal numbers: axioms, ordering, induction, recursion
;;;
;;; ORD is declared as a primitive class constant in library.scm.
;;; IS-ORD predicate: (IS-ORD alpha) <-> (IN alpha ORD)
;;;
;;; New operators introduced here:
;;;   (ORD-LE alpha beta)      ordinal ≤ (total preorder on ORD)
;;;   (ORD-LT  alpha beta)      ordinal < (strict)
;;;   (succ_ORD alpha)         ordinal successor of alpha
;;;   (LIMIT-ORD lambda)       predicate: limit ordinal
;;;   (ORD-SEGMENT alpha)      the set {beta : ORD-LT(beta, alpha)}
;;;   (SUP-ORD A)              least upper bound of a set A of ordinals

;;; =======================================================================
;;; THE ORDINAL AXIOMS ARE FOUNDATIONAL, and are installed as such.
;;;
;;; Everything from here to the end of the transfinite-induction schema is
;;; wrapped in `primitive' provenance.  proof-debt.scm:12 reads that tier as
;;; TRUSTED BASE -- it contributes {} to every bill -- which is the same shelf
;;; library.scm:613 puts the base set theory on.  Without the wrapper these 28
;;; calls took `add-axiom!'s default, `asserted' (macetes.scm:1405), so
;;; every theorem that so much as compared two ordinals reported `trust: none'
;;; and named half this file in its bill.  That was an accident of an absent
;;; fluid-let, not a judgement that ordinals owe anyone an argument.
;;;
;;; Note this is NOT a `warrant!'.  A warrant would move them from `none' to
;;; `well-known' -- a better tier of DEBT.  Foundational means they are not debt.
;;;
;;; The forms below are left at their original indentation; the wrapper is
;;; deliberately the only edit, so the axioms themselves diff clean.
;;; =======================================================================
(fluid-let ((*current-provenance* 'primitive))

;;; -----------------------------------------------------------------------
;;; Burali-Forti: ORD is a proper class

(add-axiom! *library* 'burali-forti
  '(NOT (IN ORD SET)))

;;; -----------------------------------------------------------------------
;;; NN is a subset of ORD (finite ordinals are ordinals)

(add-axiom! *library* 'nn-subset-ord
  '(FORALL n (IMPLIES (IN n NN) (IN n ORD))))

;;; -----------------------------------------------------------------------
;;; Ordering: ORD-LE

;;; ORD-LE is only defined between ordinals
(add-axiom! *library* 'ord-le-closure
  '(FORALL alpha (FORALL beta
      (IMPLIES (ORD-LE alpha beta)
               (AND (IN alpha ORD) (IN beta ORD))))))

(add-axiom! *library* 'ord-le-refl
  '(FORALL alpha (IMPLIES (IN alpha ORD) (ORD-LE alpha alpha))))

(add-axiom! *library* 'ord-le-antisymm
  '(FORALL alpha (FORALL beta
      (IMPLIES (AND (ORD-LE alpha beta) (ORD-LE beta alpha))
               (= alpha beta)))))

(add-axiom! *library* 'ord-le-trans
  '(FORALL alpha (FORALL beta (FORALL gamma
      (IMPLIES (AND (ORD-LE alpha beta) (ORD-LE beta gamma))
               (ORD-LE alpha gamma))))))

(add-axiom! *library* 'ord-le-total
  '(FORALL alpha (FORALL beta
      (IMPLIES (AND (IN alpha ORD) (IN beta ORD))
               (OR (ORD-LE alpha beta) (ORD-LE beta alpha))))))

;;; 0 is the least ordinal (0 ∈ NN ⊆ ORD, so 0 ∈ ORD follows from nn-subset-ord + nn-zero-in)
(add-axiom! *library* 'ord-zero-least
  '(FORALL alpha (IMPLIES (IN alpha ORD) (ORD-LE 0 alpha))))

;;; -----------------------------------------------------------------------
;;; Strict ordering: ORD-LT

;;; ORD-LT(alpha, beta) iff ORD-LE(alpha, beta) and alpha /= beta.  DEFINED in cardinality.scm since
;;; 2026-12-16 (FACTS-107), in front of CARD, which mentions it; `ord-lt-iff', the statement that
;;; stood here, is proven from the definition in theorem-library/set-class-laws.scm.


;;; -----------------------------------------------------------------------
;;; Successor: succ_ORD

(add-axiom! *library* 'ord-succ-in
  '(FORALL alpha (IMPLIES (IN alpha ORD) (IN (succ_ORD alpha) ORD))))

;;; succ_ORD(alpha) is strictly above alpha
(add-axiom! *library* 'ord-succ-above
  '(FORALL alpha (IMPLIES (IN alpha ORD) (ORD-LT alpha (succ_ORD alpha)))))

;;; succ_ORD(alpha) is the immediate successor: any ordinal > alpha is >= succ_ORD(alpha)
;;; Nested binary AND -- VNB's kernel uses binary-left/right (cadr/caddr) on
;;; AND, which silently drops the third conjunct on a flat (AND a b c).
(add-axiom! *library* 'ord-succ-immediate
  '(FORALL alpha (FORALL beta
      (IMPLIES (AND (IN alpha ORD) (AND (IN beta ORD) (ORD-LT alpha beta)))
               (ORD-LE (succ_ORD alpha) beta)))))

;;; succ_ORD is injective
(add-axiom! *library* 'ord-succ-injective
  '(FORALL alpha (FORALL beta
      (IMPLIES (AND (IN alpha ORD) (AND (IN beta ORD)
                                         (= (succ_ORD alpha) (succ_ORD beta))))
               (= alpha beta)))))

;;; succ_ORD agrees with succ on NN
(add-axiom! *library* 'ord-succ-nn
  '(FORALL n (IMPLIES (IN n NN) (= (succ_ORD n) (succ n)))))

;;; ORD-LE restricted to NN matches numeric <=
(add-axiom! *library* 'ord-le-nn-compat
  '(FORALL m (FORALL n
      (IMPLIES (AND (IN m NN) (IN n NN))
               (IFF (ORD-LE m n) (<= m n))))))

;;; -----------------------------------------------------------------------
;;; Limit ordinals

;;; LIMIT-ORD(lambda): lambda is an ordinal that is neither 0 nor a successor
;;; The defining command since 2026-12-16 (FACTS-107); `limit-ord-iff', the same statement, is
;;; proven from it in theorem-library/set-class-laws.scm.
(def-predicate 'LIMIT-ORD '(lambda)
  '(AND (IN lambda ORD)
        (AND (NOT (= lambda 0))
             (NOT (FORSOME alpha
                    (AND (IN alpha ORD)
                         (= lambda (succ_ORD alpha))))))))
(notation! 'LIMIT-ORD 'kind 'predicate 'arity 1 'english "$1 is a limit ordinal")

;;; -----------------------------------------------------------------------
;;; Initial segments: ORD-SEGMENT

;;; (ORD-SEGMENT alpha) is a set for every ordinal alpha
(add-axiom! *library* 'ord-segment-is-set
  '(FORALL alpha (IMPLIES (IN alpha ORD) (IN (ORD-SEGMENT alpha) SET))))

;;; Membership in ORD-SEGMENT: x ∈ ORD-SEGMENT(alpha) <-> ORD-LT(x, alpha)
(add-axiom! *library* 'ord-segment-membership
  '(FORALL alpha (FORALL x
      (IMPLIES (IN alpha ORD)
               (IFF (IN x (ORD-SEGMENT alpha))
                    (ORD-LT x alpha))))))

;;; ORD-SEGMENT(0) = ∅
(add-axiom! *library* 'ord-segment-zero
  '(= (ORD-SEGMENT 0) EMPTY-SET))

;;; ORD-SEGMENT(succ_ORD(alpha)) = ORD-SEGMENT(alpha) ∪ {alpha}
(add-axiom! *library* 'ord-segment-succ
  '(FORALL alpha
      (IMPLIES (IN alpha ORD)
               (FORALL x
                 (IFF (IN x (ORD-SEGMENT (succ_ORD alpha)))
                      (OR (IN x (ORD-SEGMENT alpha))
                          (= x alpha)))))))

;;; For a limit ordinal, ORD-SEGMENT(lambda) = ∪ { ORD-SEGMENT(beta) : ORD-LT(beta, lambda) }
;;; (equivalently: ORD-LT(x, lambda) iff there is a beta with ORD-LT(beta, lambda)
;;; and ORD-LT(x, beta))
(add-axiom! *library* 'ord-segment-limit
  '(FORALL lambda
      (IMPLIES (LIMIT-ORD lambda)
               (FORALL x
                 (IMPLIES (ORD-LT x lambda)
                          (FORSOME beta
                            (AND (ORD-LT x beta) (ORD-LT beta lambda))))))))

;;; -----------------------------------------------------------------------
;;; Supremum: SUP-ORD

;;; SUP-ORD(A) is an ordinal for any set of ordinals A
(add-axiom! *library* 'sup-ord-in
  '(FORALL A
      (IMPLIES (AND (IN A SET)
                    (FORALL x (IMPLIES (IN x A) (IN x ORD))))
               (IN (SUP-ORD A) ORD))))

;;; SUP-ORD(A) is an upper bound
(add-axiom! *library* 'sup-ord-upper
  '(FORALL A
      (IMPLIES (AND (IN A SET)
                    (FORALL x (IMPLIES (IN x A) (IN x ORD))))
               (FORALL alpha
                 (IMPLIES (IN alpha A)
                          (ORD-LE alpha (SUP-ORD A)))))))

;;; SUP-ORD(A) is the least upper bound
(add-axiom! *library* 'sup-ord-least
  '(FORALL A
      (IMPLIES (AND (IN A SET)
                    (FORALL x (IMPLIES (IN x A) (IN x ORD))))
               (FORALL beta
                 (IMPLIES (AND (IN beta ORD)
                               (FORALL alpha
                                 (IMPLIES (IN alpha A) (ORD-LE alpha beta))))
                          (ORD-LE (SUP-ORD A) beta))))))

;;; SUP-ORD(∅) = 0
(add-axiom! *library* 'sup-ord-empty
  '(= (SUP-ORD EMPTY-SET) 0))

;;; For a limit ordinal lambda, SUP-ORD(ORD-SEGMENT(lambda)) = lambda
(add-axiom! *library* 'limit-ord-is-sup
  '(FORALL lambda
      (IMPLIES (LIMIT-ORD lambda)
               (= (SUP-ORD (ORD-SEGMENT lambda)) lambda))))

;;; SUP-ORD(ORD-SEGMENT(succ_ORD(alpha))) = alpha  [the sup of {0..alpha} is alpha]
(add-axiom! *library* 'sup-ord-succ-segment
  '(FORALL alpha
      (IMPLIES (IN alpha ORD)
               (= (SUP-ORD (ORD-SEGMENT (succ_ORD alpha))) alpha))))

;;; -----------------------------------------------------------------------
;;; Transfinite induction schema
;;;
;;; Strong (complete) form: if P(alpha) holds whenever P(beta) holds for
;;; all beta with ORD-LT(beta, alpha), then P holds everywhere on ORD.
;;;
;;; In VNB (with class comprehension), this is a single axiom quantifying
;;; over classes C.  We state it in the class form.

(add-axiom! *library* 'transfinite-induction
  '(FORALL C
      (IMPLIES
        (FORALL alpha
          (IMPLIES
            (AND (IN alpha ORD)
                 (FORALL beta (IMPLIES (ORD-LT beta alpha) (IN beta C))))
            (IN alpha C)))
        (FORALL alpha
          (IMPLIES (IN alpha ORD) (IN alpha C))))))

)   ; end (fluid-let ((*current-provenance* 'primitive)) ... ) -- 28 axioms

;;; -----------------------------------------------------------------------
;;; Well-ordering of ORD -- every nonempty subclass of ORD has a ORD-LE-least
;;; element -- was ASSERTED here, with a warrant of kind `proof' that named no
;;; file.  It is now PROVEN, from the transfinite-induction axiom above and
;;; nothing else: theorem-library/ord-well-ordered-proof.scm, `modulo 0'.  It
;;; installs the same name `ord-well-ordered', so nn-least-element and every
;;; use of minimize! cite it unchanged.

;;; -----------------------------------------------------------------------
;;; Transfinite recursion (axiom schema)
;;;
;;; The three-case form is most convenient for defining functions on ORD:
;;;
;;;   (1) F(0)             = z
;;;   (2) F(succ_ORD(a))   = G(a, F(a))         for all a ∈ ORD
;;;   (3) F(lim)           = H(lim, ORD-SEGMENT) for all limit lim
;;;
;;; Rather than axiomatising the abstract recursion theorem (which would
;;; require higher-order quantification), we provide a Scheme helper that
;;; installs the three defining equations as named axioms for any concrete
;;; function F.  Soundness rests on the transfinite recursion theorem of
;;; VNB set theory; we treat it as an admissible definition principle.

(define (symbol-append . syms)
  (string->symbol (apply string-append (map symbol->string syms))))

;;; (def-by-ord-recursion f-name params base-val succ-spec succ-expr lim-spec lim-expr)
;;;
;;; f-name     : symbol      -- the function constant being defined
;;; params     : (p1 p2 ...) -- extra parameters carried alongside the
;;;                             ordinal; '() for a plain ORD->A function.
;;;                             Mirrors def-by-nn-recursion.
;;; base-val   : S-expression -- value of (f-name p1 p2 ... 0)
;;; succ-spec  : (alpha val)  -- variables for successor step
;;; succ-expr  : S-expression -- value of (f-name p1 p2 ... (succ_ORD alpha)) in
;;;                              terms of p1..., alpha ∈ ORD, and
;;;                              val = (f-name p1... alpha)
;;; lim-spec   : (lambda) -- variable for limit step
;;; lim-expr   : S-expression -- value of (f-name p1 p2 ... lambda) in terms of
;;;                              p1..., lambda (a limit ordinal), and
;;;                              free uses of f-name (which must be written
;;;                              including the parameters, e.g. (f-name p1... beta))
;;;
;;; Installs three characterising axioms, each wrapped in FORALL over the
;;; parameters p1, p2, ...:
;;;   {f-name}-zero : forall p1.... (== (f-name p1... 0) base-val)
;;;   {f-name}-succ : forall p1.... FORALL alpha (IMPLIES (IN alpha ORD)
;;;                     (== (f-name p1... (succ_ORD alpha))
;;;                         succ-expr[val := (f-name p1... alpha)]))
;;;   {f-name}-limit: forall p1.... FORALL lambda (IMPLIES (LIMIT-ORD lambda)
;;;                     (== (f-name p1... lambda) lim-expr))
;;;
;;; QUASI-EQUALITY (GUARDDEF, the user's decision of 2026-10-24).  Until that date the
;;; three equations were STRICT `=', as `def-by-nn-recursion''s had been before it was
;;; changed.  The parameters are unguarded, so a strict equation asserted that its
;;; right-hand side DENOTES for every value of them: `zen-zero' said CHOICE(x) denotes
;;; for every class x, the empty one included, and `zen-succ' / `zen-limit' the same of
;;; CHOICE of a possibly empty separation -- a commitment `choice-axiom' does not make,
;;; carried under a `definitional' stamp that no bill shows (scratchpad/GUARDDEF-REPORT.md
;;; s.B.1).  A guarded definition is read as a DESCRIPTION: off its guards the head
;;; denotes nothing, and on them it is the right-hand side, defined or not.  `==' says
;;; exactly that.  A proof that used a landed equation to certify a term DEFINED now
;;; types the term first.

;;; Only a recursive value may speak of the constant (2026-12-15): never the base; the step and
;;; the limit only through the value variable or as (F p1 .. pn c) for a c that is bounded
;;; below the new argument, in one of the two forms
;;;     forall c. c in ORD => ORD-LE(c, a) => ...     ORD-LE only in the step, ORD-LT in both
;;;     BIG-UNION c in ORD-SEGMENT(a) ...
(define (recursion--below? f-name params bound step? expr)
  (define names (map car (formula-binder-names expr)))
  (define (guarded-var e)                  ; the c of the first form, or #f
    (and (eq? (car e) 'FORALL) (= (length e) 3)
         (let ((c (cadr e)) (b (caddr e)))
           (and (pair? b) (eq? (car b) 'IMPLIES) (equal? (cadr b) (list 'IN c 'ORD))
                (let ((b2 (caddr b)))
                  (and (pair? b2) (eq? (car b2) 'IMPLIES)
                       (or (equal? (cadr b2) (list 'ORD-LT c bound))
                           (and step? (equal? (cadr b2) (list 'ORD-LE c bound))))
                       c))))))
  (or (not (formula-mentions? f-name expr))
      (and (= (length names) (length (delete-duplicates names eq?)))
           (not (any (lambda (v) (or (eq? v bound) (memq v params))) names))
           (let walk ((e expr) (good '()))
             (cond ((symbol? e) (not (eq? e f-name)))
                   ((functoid? e) (not (formula-mentions? f-name e)))
                   ((not (pair? e)) #t)
                   ((not (list? e)) (not (formula-mentions? f-name e)))
                   ((eq? (car e) f-name)
                    (and (= (length e) (+ (length params) 2))
                         (equal? (list-head (cdr e) (length params)) params)
                         (memq (car (last-pair e)) good) #t))
                   ((guarded-var e) => (lambda (c) (walk (caddr (caddr (caddr e))) (cons c good))))
                   ((and (eq? (car e) 'BIG-UNION) (= (length e) 4)
                         (equal? (caddr e) (list 'ORD-SEGMENT bound)))
                    (walk (cadddr e) (cons (cadr e) good)))
                   (else (every (lambda (x) (walk x good)) e)))))))

(define (recursion--check! f-name params base-val succ-spec succ-expr #!optional lim-spec lim-expr)
  (if (or (formula-mentions? f-name base-val)
          (not (recursion--below? f-name params (car succ-spec) (not (default-object? lim-spec)) succ-expr))
          (and (not (default-object? lim-spec))
               (not (recursion--below? f-name params (car lim-spec) #f lim-expr))))
      (definition-fault! "recursion" f-name "occurs in its own base, or at an argument not known to be smaller"))
  (if (or (memq (cadr succ-spec) (cons (car succ-spec) params)) (memq f-name params)
          (memq (car succ-spec) params)
          (and (not (default-object? lim-spec)) (memq (car lim-spec) params)))
      (definition-fault! "recursion" f-name "has two of its variables named alike")))

(define (def-by-ord-recursion f-name params base-val succ-spec succ-expr lim-spec lim-expr)
  (set! base-val (surface->expression "recursion" f-name base-val))
  (set! succ-expr (surface->expression "recursion" f-name succ-expr))
  (set! lim-expr (surface->expression "recursion" f-name lim-expr))
  (recursion--check! f-name params base-val succ-spec succ-expr lim-spec lim-expr)
  (let* ((alpha     (car  succ-spec))
         (val       (cadr succ-spec))
         (lam       (car  lim-spec))
         (succ-body (subst-free val `(,f-name ,@params ,alpha) succ-expr))
         (zero-name (symbol-append f-name '-zero))
         (succ-name (symbol-append f-name '-succ))
         (lim-name  (symbol-append f-name '-limit))
         (zero-core `(== (,f-name ,@params 0) ,base-val))
         (succ-core `(FORALL ,alpha
                       (IMPLIES (IN ,alpha ORD)
                                (== (,f-name ,@params (succ_ORD ,alpha)) ,succ-body))))
         (lim-core  `(FORALL ,lam
                       (IMPLIES (LIMIT-ORD ,lam)
                                (== (,f-name ,@params ,lam) ,lim-expr))))
         (wrap      (lambda (f) (fold-right (lambda (p g) `(FORALL ,p ,g)) f params))))
    ;; The three recursion equations ARE the definition of f-name -- exactly
    ;; what `def-constant' installs, and stamped the same way.  Without this
    ;; fluid-let they inherited the ambient 'asserted provenance and every qed
    ;; that unfolded a transfinitely-defined constant paid debt for its own
    ;; defining equations (e.g. zkept-succ / zkept-limit).
    (let ((axioms (list (cons zero-name (wrap zero-core))
                        (cons succ-name (wrap succ-core))
                        (cons lim-name  (wrap lim-core)))))
      (check-recursion-gives-sets! f-name axioms params base-val alpha val succ-expr 'ORD
                                   (list lam lim-expr))
      (fluid-let ((*current-provenance* 'definitional))
        (library--add-definition! *library* f-name axioms 'recursion)))))
(set! def-by-ord-recursion (atomic def-by-ord-recursion))      ; expressions.scm: all or nothing

;;; -----------------------------------------------------------------------
;;; Primitive recursion on NN  (NN = {0, 1, 2, ...})
;;;
;;; (def-by-nn-recursion f-name params base-val succ-spec succ-expr)
;;;
;;; f-name    : symbol      -- the function constant being defined
;;; params    : (p1 p2 ...) -- extra parameters; '() for a plain NN→A function
;;; base-val  : S-expression -- value of (f-name p1 p2 ... 0)
;;; succ-spec : (n val)     -- variables for the step
;;; succ-expr : S-expression -- value of (f-name p1 p2 ... (succ n))
;;;                            in terms of p1..., n ∈ NN, val = (f-name p1... n)
;;;
;;; Installs two characterising axioms:
;;;   {f-name}-zero : forall p1....(= (f-name p1... 0) base-val)
;;;   {f-name}-succ : forall p1... n∈NN. (= (f-name p1... (succ n))
;;;                                          succ-expr[val := (f-name p1... n)])

(define (def-by-nn-recursion f-name params base-val succ-spec succ-expr)
  (set! base-val (surface->expression "recursion" f-name base-val))
  (set! succ-expr (surface->expression "recursion" f-name succ-expr))
  (recursion--check! f-name params base-val succ-spec succ-expr)
  (let* ((n         (car  succ-spec))
         (val       (cadr succ-spec))
         (succ-body (subst-free val `(,f-name ,@params ,n) succ-expr))
         (zero-name (symbol-append f-name '-zero))
         (succ-name (symbol-append f-name '-succ))
         ;; quasi-equality: the structure params are UNBOUNDED, so off-domain
         ;; (e.g. a non-group ag) both sides are undefined -- strict = would
         ;; assert undefined=undefined (false under partial =).  == is true
         ;; there (both undefined => quasi-equal) and equal on-domain.
         (zero-core `(== (,f-name ,@params 0) ,base-val))
         (succ-core `(FORALL ,n
                       (IMPLIES (IN ,n NN)
                                (== (,f-name ,@params (succ ,n)) ,succ-body))))
         (wrap      (lambda (f) (fold-right (lambda (p g) `(FORALL ,p ,g)) f params))))
    (let ((axioms (list (cons zero-name (wrap zero-core))
                        (cons succ-name (wrap succ-core)))))
      (check-recursion-gives-sets! f-name axioms params base-val n val succ-expr 'NN #f)
      (fluid-let ((*current-provenance* 'definitional))    ; as in def-by-ord-recursion
        (library--add-definition! *library* f-name axioms 'recursion)))))
(set! def-by-nn-recursion (atomic def-by-nn-recursion))
