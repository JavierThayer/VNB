;;; finite-strict-minimal.scm -- MINIMAL ELEMENTS of a transitive irreflexive relation on a
;;; finite set.  Core library.
;;;
;;;   finite-strict-minimal   forall R.  (R transitive) => (forall x. [x, x] not in R) =>
;;;     forall S.  S in SET => CARD(S) in NN => (exists w. w in S) =>
;;;       exists m. m in S and forall z. z in S => [z, m] not in R
;;;
;;; MOVED VERBATIM from theorem-library/strand-space-laws.scm (S-2, 2026-10-06), where the strand
;;; library's bundle-minimal cites it, so that other libraries (the ordered-geometry library of
;;; the Sylvester-Gallai port, scratchpad/sylvester/MAP.md gap G4) can cite it too: a file of the
;;; strand library is outside every other library's import closure.  Name, statement and proof
;;; unchanged; the five file-local helpers it uses are copied with the prefix fstm- (the strand
;;; file keeps its ssl- helpers for its other proofs).  The proof cites core facts only:
;;; finite-set-induction, empty-set-is-set, empty-set-has-no-members, pairing,
;;; union-set-closure, union-membership, pair-self-eq, pair-self-member.  Bills `modulo 0'.
;;;
;;; LOAD WINDOW: after rake-card-star-laws (finite-set-induction) and pair-self-cartesian3
;;; (pair-self-eq, pair-self-member), the latest; before strand-space-laws (bundle-minimal).

;;; -----------------------------------------------------------------------
;;; helpers (prefix fstm-), copied from strand-space-laws.scm's ssl- helpers

(define (fstm-keep-prop! . fs)
  (let ((node (proof-state-focus *ps*)))
    (apply dk-only! fs)
    (if (not (sequent-node-grounded? node)) (prop))))

;; The conjunction of FS (right-nested), from the context.
(define (fstm-and fs) (if (null? (cdr fs)) (car fs) `(AND ,(car fs) ,(fstm-and (cdr fs)))))
(define (fstm-have-and! . fs)
  (let ((c (fstm-and fs)))
    (dk-have! c (lambda () (dk-conj-close! (lambda () (ass)))))
    c))

;;; MINIMAL ELEMENTS, for any transitive irreflexive relation R on a finite set: by
;;; finite-set-induction at the class of the sets that are empty or have an R-minimal member.
;;; The step ADDS a point x to S: if S is empty x is minimal; else S has a minimal m, and
;;; either [x, m] in R -- then x is minimal in S u {x} (a z in S with [z, x] in R would give
;;; [z, m] in R) -- or m stays minimal.

;; The class, with R the relation (a symbol in context).
(define (fstm-min-prop r xs)
  `(IMPLIES (FORSOME mnw_ (IN mnw_ ,xs))
            (FORSOME mnm_ (AND (IN mnm_ ,xs) (FORALL mnz_ (IMPLIES (IN mnz_ ,xs) (NOT (IN (LIST mnz_ mnm_) ,r))))))))
(define (fstm-min-class r) `(COMP mnx_ ,(fstm-min-prop r 'mnx_)))

;; With (IN z (UNION S (PAIR x x))) and (IN x SET) in context: ON-S with (IN z S), ON-EQ
;; with (= z x).
(define (fstm-union-cases! z ss x on-s on-eq)
  (let* ((mem `(IN ,z (UNION ,ss (PAIR ,x ,x))))
         (o `(OR (IN ,z ,ss) (IN ,z (PAIR ,x ,x)))))
    (dk-have! o (lambda () (fact 'union-membership ss `(PAIR ,x ,x) z) (fstm-keep-prop! (iff-for mem) mem)))
    (dk-each-leaf! (lambda () (ai o))
      (lambda ()
        (if (dk-asm? `(IN ,z ,ss))
            (on-s)
            (begin (fact 'pair-self-eq x z) (on-eq)))))))

;; The goal (IN v (UNION S (PAIR x x))) from (IN v S), or v = x with (IN x SET).
(define (fstm-union-in! v ss x)
  (let ((g `(IN ,v (UNION ,ss (PAIR ,x ,x)))))
    (fact 'union-membership ss `(PAIR ,x ,x) v)
    (if (dk-asm? `(IN ,v ,ss))
        (fstm-keep-prop! (iff-for g) `(IN ,v ,ss))
        (begin (fact 'pair-self-member x)
               (fstm-keep-prop! (iff-for g) `(IN ,x (PAIR ,x ,x)))))))

;; With (= z x) and the formula F(z) in context, land F(x) (no hypothesis-side subst: the
;; implication F(z) => F(x) is proved by rewriting z to x in its goal).
(define (fstm-transport! fz z x)
  (let* ((fx (subst-free z x fz))
         (imp `(IMPLIES ,fz ,fx)))
    (dk-have! imp (lambda () (subst `(= ,z ,x)) (di) (ass)))
    (detach! imp)
    fx))

(sp (make-wff '(FORALL R (IMPLIES (FORALL x (FORALL y (FORALL z (IMPLIES (IN (LIST x y) R)
                                   (IMPLIES (IN (LIST y z) R) (IN (LIST x z) R))))))
   (IMPLIES (FORALL x (NOT (IN (LIST x x) R)))
     (FORALL S (IMPLIES (IN S SET) (IMPLIES (IN (CARD S) NN) (IMPLIES (FORSOME w (IN w S))
       (FORSOME m (AND (IN m S) (FORALL z (IMPLIES (IN z S) (NOT (IN (LIST z m) R)))))))))))))))
(let* ((landed (dk-peel!))
       (g0 (dk-goal))
       (ss (caddr (cadr (caddr g0))))                   ; read S off (FORSOME m (AND (IN m S) ...))
       (h-trans (find-first (lambda (f) (and (dk-head-is? f 'FORALL) (dk-contains? f 'IMPLIES))) landed))
       (h-irr (find-first (lambda (f) (and (dk-head-is? f 'FORALL) (not (dk-contains? f 'IMPLIES)))) landed))
       (r (caddr (cadr (caddr h-irr))))                  ; (FORALL x (NOT (IN (LIST x x) R)))
       (cc (fstm-min-class r))
       (ind0 (lookup-theorem 'finite-set-induction))
       (ind (subst-free (quantifier-var ind0) cc (quantifier-body ind0)))
       (prem (cadr ind))
       (h-base (cadr prem))
       (h-step (caddr prem)))
  ;; base: the empty set has no member
  (dk-have! h-base
    (lambda ()
      (dk-each-leaf! (lambda () (comp-mi))
        (lambda ()
          (if (dk-head-is? (dk-goal) 'IN)
              (begin (fact 'empty-set-is-set) (ass))
              (begin
                (di)
                (let* ((ex (dk-pick (lambda (f) (dk-head-is? f 'FORSOME)) "the member"))
                       (w (dk-skolem! ex)))
                  (fact 'empty-set-has-no-members w)
                  (ai `(NOT (IN ,w EMPTY-SET))))))))))
  ;; step: S finite with the property, x a new point
  (dk-have! h-step
    (lambda ()
      (dk-peel!)
      (dk-split-all!)
      (let* ((g (dk-goal))                                   ; (IN (UNION S (PAIR x x)) C)
             (un (cadr g)) (s1 (cadr un)) (x (cadr (caddr un))))
        (comp-me `(IN ,s1 ,cc))
        (dk-each-leaf! (lambda () (comp-mi))
          (lambda ()
            (if (dk-head-is? (dk-goal) 'IN)
                ;; S u {x} is a set
                (begin
                  (fstm-have-and! `(IN ,x SET) `(IN ,x SET))
                  (fact 'pairing x x)
                  (fstm-have-and! `(IN ,s1 SET) `(IN (PAIR ,x ,x) SET))
                  (fact 'union-set-closure s1 `(PAIR ,x ,x))
                  (ass))
                ;; the property at S u {x}
                (begin
                  (di)
                  (let ((nonempty `(FORSOME mnw_ (IN mnw_ ,s1)))
                        (min-of (lambda (m)                 ; claim: m is minimal in S u {x}
                                  `(FORALL mnz_ (IMPLIES (IN mnz_ ,un) (NOT (IN (LIST mnz_ ,m) ,r)))))))
                    (use-em nonempty
                      ;; S nonempty: its minimal m0
                      (lambda ()
                        (let* ((pS (dk-pick (lambda (f) (and (dk-head-is? f 'IMPLIES) (alpha-equiv? (cadr f) nonempty)))
                                            "the property at S"))
                               (ex (dk-landed-1 (lambda () (detach! pS))))
                               (m0 (dk-skolem! ex))
                               (minS (dk-pick (lambda (f) (and (dk-head-is? f 'FORALL) (dk-contains? f m0)))
                                              "m0 minimal in S")))
                          (use-em `(IN (LIST ,x ,m0) ,r)
                            ;; [x, m0] in R: x is minimal
                            (lambda ()
                              (ew x)
                              (dk-conj-close!
                                (lambda ()
                                  (if (dk-head-is? (dk-goal) 'IN)
                                      (fstm-union-in! x s1 x)
                                      (begin
                                        (dk-peel!)
                                        (di)                         ; [z, x] in R; goal FALSITY
                                        (let ((z (cadr (cadr (find-first (lambda (f) (and (dk-head-is? f 'IN) (dk-head-is? (cadr f) 'LIST)
                                                                                         (equal? (caddr (cadr f)) x) (equal? (caddr f) r)))
                                                                          (dk-asms))))))
                                          (fstm-union-cases! z s1 x
                                            (lambda ()
                                              (dk-apply! h-trans z x m0)
                                              (ai (dk-apply! minS z)))
                                            (lambda ()
                                              (fstm-transport! `(IN (LIST ,z ,x) ,r) z x)
                                              (ai (dk-apply! h-irr x))))))))))
                            ;; [x, m0] not in R: m0 stays minimal
                            (lambda ()
                              (ew m0)
                              (dk-conj-close!
                                (lambda ()
                                  (if (dk-head-is? (dk-goal) 'IN)
                                      (fstm-union-in! m0 s1 x)
                                      (begin
                                        (dk-peel!)
                                        (let ((z (cadr (find-first (lambda (f) (and (dk-head-is? f 'IN) (equal? (caddr f) un)))
                                                                   (dk-asms)))))
                                          (fstm-union-cases! z s1 x
                                            (lambda () (dk-apply! minS z) (ass))
                                            (lambda ()
                                              (dk-have! `(IMPLIES (NOT (IN (LIST ,x ,m0) ,r)) (NOT (IN (LIST ,z ,m0) ,r)))
                                                (lambda () (subst `(= ,z ,x)) (di) (ass)))
                                              (detach! `(IMPLIES (NOT (IN (LIST ,x ,m0) ,r)) (NOT (IN (LIST ,z ,m0) ,r))))
                                              (ass))))))))))))
                      ;; S empty: x is minimal
                      (lambda ()
                        (ew x)
                        (dk-conj-close!
                          (lambda ()
                            (if (dk-head-is? (dk-goal) 'IN)
                                (fstm-union-in! x s1 x)
                                (begin
                                  (dk-peel!)
                                  (let ((z (cadr (find-first (lambda (f) (and (dk-head-is? f 'IN) (equal? (caddr f) un)))
                                                             (dk-asms)))))
                                    (fstm-union-cases! z s1 x
                                      (lambda ()
                                        (dk-have! nonempty (lambda () (ew z) (ass)))
                                        (ai `(NOT ,nonempty)))
                                      (lambda ()
                                        (dk-have! `(IMPLIES (NOT (IN (LIST ,x ,x) ,r)) (NOT (IN (LIST ,z ,x) ,r)))
                                          (lambda () (subst `(= ,z ,x)) (di) (ass)))
                                        (dk-apply! h-irr x)
                                        (detach! `(IMPLIES (NOT (IN (LIST ,x ,x) ,r)) (NOT (IN (LIST ,z ,x) ,r))))
                                        (ass))))))))))))))))))
  (dk-have! prem (lambda () (dk-conj-close! (lambda () (ass)))))
  (fstm-have-and! `(IN ,ss SET) `(IN (CARD ,ss) NN))
  (let* ((all (dk-cite! 'finite-set-induction cc))
         (inS (dk-apply! all ss)))
    (comp-me inS)
    (dk-apply! (dk-pick (lambda (f) (and (dk-head-is? f 'IMPLIES) (dk-head-is? (cadr f) 'FORSOME)
                                         (dk-contains? (cadr f) ss)))
                        "the property at S")
               )
    (dk-ass!)))
(qed 'finite-strict-minimal)
(topic! 'finite-strict-minimal 'constructions)
