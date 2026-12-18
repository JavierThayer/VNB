;;; det-equations.scm -- the two equations of DET, det-zero and det-cofactor, from its definition
;;; (structure-library/determinant.scm), and the typing of DET.
;;;   det-fn-type: over a ring, DET-FN(R, n) is a function from MAT(n, n, CARR R) to CARR R.
;;;   det-in-carrier-ind, det-in-carrier: moved here unchanged from rake-mat-typing, whose minor-type,
;;;   mat-is-set and rmm-carr this file needs.
;;; Helper prefix: dte-.

(define dte-rmm  '(RING-MULTIPLICATIVE-MONOID R))
(define dte-sign '((NEG R) (ONE R)))

;; split on the condition of the IF in the goal (IN (IF c a b) X); K closes each branch
(define (dte-if-cases! ift k)
  (define (branch! true?)
    (let* ((want (if true? (cadr ift) (list 'NOT (cadr ift))))
           (val  (if true? (caddr ift) (cadddr ift)))
           (ls   (dk-opened (lambda () (if true? (if-true ift) (if-false ift))))))
      (for-each (lambda (l)
                  (dk-focus! l)
                  (if (alpha-equiv? (dk-goal) want)
                      (ass)
                      (begin (subst (list '= ift val)) (k true?))))
                ls)))
  (use-em (cadr ift) (lambda () (branch! #t)) (lambda () (branch! #f))))

;; IS-RING R, N in NN, A in MAT(succ N, succ N, CARR R), DET-FN(R, N) typed, all in context:
;; land the typing of the expansion of A in CARR R
(define (dte-sum-type! n a)
  (let* ((sn (list 'succ n)) (ivl (list 'INTERVAL 1 sn)) (c '(CARR R))
         (fn (list 'DET-FN 'R n))
         (sum (det--cofactor-sum n a (lambda (m) (det--value n fn m)))) (lam (caddr sum)))
    (fact 'nn-succ-closed n)
    (fact 'interval-in-set 1 sn)
    (fact 'interval-card-in-nn 1 sn)
    (fact 'ring-one-in 'R)
    (fact 'ring-neg-in-carr 'R '(ONE R))
    (fact 'ring-multiplicative-monoid-is-monoid 'R)
    (fact 'rmm-carr 'R)
    (fact 'nn-one-in)
    (fact 'nn-one-le-succ n)
    (fact 'nn-le-refl 1)
    (fact 'interval-mem-intro 1 sn 1)
    (dk-have! (list 'IN dte-sign (list 'CARR dte-rmm))
      (lambda () (subst (list '= (list 'CARR dte-rmm) c)) (ass)))
    (dk-have! (list 'IN lam (list 'FUN ivl c))
      (lambda ()
        (for-each
          (lambda (l)
            (dk-focus! l)
            (if (dk-asm? (dk-goal))
                (ass)
                (let* ((j   (dk-di-var!))
                       (m   (list 'MINOR a 1 j n))
                       (ift (det--value n fn m))
                       (pw  (list 'MPOW dte-rmm dte-sign (list 'succ j)))
                       (en  (list 'ENTRY a 1 j)))
                  (fact 'interval-elt-in-nn 1 sn j)
                  (fact 'nn-succ-closed j)
                  (fact 'mpow-type dte-rmm dte-sign (list 'succ j))
                  (dk-have! (list 'IN pw c)
                    (lambda () (fact 'eq-sym (list 'CARR dte-rmm) c)
                               (subst (list '= c (list 'CARR dte-rmm))) (ass)))
                  (fact 'entry-in-carrier sn sn c a 1 j)
                  (fact 'minor-type 'R a 1 j n)
                  (fact 'fun-apply-type-c fn (list 'MAT n n c) c m)
                  (dk-have! (list 'IN ift c)
                    (lambda () (dte-if-cases! ift (lambda (true?) (ass)))))
                  (fact 'ring-carrier-closed-mul 'R en ift)
                  (fact 'ring-carrier-closed-mul 'R pw (list '(MUL R) en ift))
                  (ass))))
          (dk-opened (lambda () (lam-t))))))
    (fact 'finsum-type-ring-additive-ag 'R ivl lam)))

;;; ---- DET-FN(R, n) is a function on the n by n matrices -------------------
(sp (make-wff
  '(FORALL R (IMPLIES (IS-RING R) (FORALL n (IMPLIES (IN n NN)
     (IN (DET-FN R n) (FUN (MAT n n (CARR R)) (CARR R)))))))))
(di) (di)
(define dte-ind (use-induction))
(define (dte-lam! eq n k)                    ; the goal at the recursion equation EQ
  (subst eq)
  (fact 'ring-carr-in-set 'R)
  (fact 'mat-is-set '(CARR R) n n)
  (for-each (lambda (l)
              (dk-focus! l)
              (if (dk-asm? (dk-goal)) (ass) (begin (k (dk-di-var!)) (ass))))
            (dk-opened (lambda () (lam-t)))))
(dk-focus! (cdr (assq 'base dte-ind)))
(fact 'ring-one-in 'R)
(dte-lam! (dk-fact! 'DET-FN-zero 'R) 0 (lambda (a) #t))
(dk-focus! (cdr (assq 'step dte-ind)))
(define dte-v (cdr (assq 'var dte-ind)))
(dte-lam! (dk-fact! 'DET-FN-succ 'R dte-v) (list 'succ dte-v) (lambda (a) (dte-sum-type! dte-v a)))
(qed 'det-fn-type)

;;; ---- the two equations ---------------------------------------------------
(define (dte-if! ift val)                     ; the goal, with IFT resolved to its branch VAL
  (for-each (lambda (l)
              (dk-focus! l)
              (if (eq? (car (dk-goal)) '==) (subst (list '= ift val)) (if (dk-asm? (dk-goal)) (ass) (rfl))))
            (dk-opened (lambda () (if (equal? val (caddr ift)) (if-true ift) (if-false ift))))))

(sp (make-wff (forall-guarded '(R A) '() '(== (DET R 0 A) (ONE R)))))
(dk-peel!)
(let ((eq (dk-fact! 'det-def 'R 0 'A)))
  (subst eq)
  (dte-if! (caddr eq) '(ONE R))
  (dk-close-all! (lambda () (qrfl))))
(qed 'det-zero)

;; the two sums agree term by term: at a minor M, DET(R, n, M) is read off det-def
(sp (make-wff
  (forall-guarded '(R n A)
    (list '(IS-RING R) '(IN n NN) '(IN A (MAT (succ n) (succ n) (CARR R))))
    (list '== '(DET R (succ n) A) (det--cofactor-sum 'n 'A (lambda (m) (list 'DET 'R 'n m)))))))
(dk-peel!)
(fact 'det-fn-type 'R 'n)
(dte-sum-type! 'n 'A)
(fact 'nn-succ-nonzero 'n)
(define dte-ivl '(INTERVAL 1 (succ n)))
(define dte-s1 (caddr (det--cofactor-sum 'n 'A (lambda (m) (det--value 'n '(DET-FN R n) m)))))
(define dte-s2 (caddr (det--cofactor-sum 'n 'A (lambda (m) (list 'DET 'R 'n m)))))
(dk-have! (list 'FORALL 'z (list 'IMPLIES (list 'IN 'z dte-ivl) (list '= (list dte-s1 'z) (list dte-s2 'z))))
  (lambda ()
    (let* ((z  (dk-di-var!))
           (t1 (subst-free 'j z (cadddr dte-s1)))
           (t2 (subst-free 'j z (cadddr dte-s2)))
           (at-minor (begin (fact 'interval-elt-in-nn 1 '(succ n) z)
                         (fact 'minor-type 'R 'A 1 z 'n)
                         (dk-fact! 'det-def 'R 'n (list 'MINOR 'A 1 z 'n)))))
      (lam-b-h (dk-fact! 'fun-apply-type-c dte-s1 dte-ivl '(CARR R) z))
      (dk-have! (list '= t1 t2) (lambda () (subst at-minor) (rfl)))
      (dk-have! (list 'IN t2 '(CARR R)) (lambda () (subst (list '= t2 t1)) (ass)))
      (dk-lam-b!)
      (ass))))
(fact 'ring-additive-ag-is-abelian-group 'R)
(fact 'interval-in-set 1 '(succ n))
(fact 'interval-card-in-nn 1 '(succ n))
(fact 'finsum-congruence-q '(RING-ADDITIVE-AG R) dte-ivl dte-s1 dte-s2)
(subst (dk-fact! 'det-def 'R '(succ n) 'A))
(let ((ift (cadr (dk-goal))))
  (dte-if! ift (cadddr ift)))
(dk-close-all!
  (lambda ()
    (subst (dk-fact! 'DET-FN-succ 'R 'n))
    (dk-lam-b!)
    (ass)))
(qed 'det-cofactor)
(gloss! 'det-cofactor
  "Cofactor (Laplace) expansion along row 1: det(A) = sum_j (-1)^(1+j) A(1,j)
   det(minor_{1,j}), over a ring.")

;;; =====================================================================
;;; det-in-carrier -- NN induction on the SIZE, with the matrix
;;; universally quantified INSIDE the induction (the minor of A is a different
;;; matrix, so the IH has to be available at every n-by-n matrix).  The
;;; support's own binder order (R n A, guards after) does not have the NN
;;; variable outermost, so `ni' cannot see it: the induction is run on a
;;; COMPANION statement and the support's statement is `fact'ed off it.
;;;
;;; Base: DET(R,0,A) == ONE(R) (det-zero).
;;; Step: det-cofactor turns DET(R,succ n,A) into a FINSUM over [1,succ n] in
;;; RING-ADDITIVE-AG(R); finsum-type-ring-additive-ag types it once the summand
;;; is a function into CARR(R), which `lam-t' reduces to typing
;;;    (-1)^(1+j) * (A_{1j} * det(minor)),
;;; i.e. mpow-type (through rmm-carr), entry-in-carrier, minor-type and the IH.
;;;
;;; mpow-type is proven in theorem-library/rake-algebra2.scm.
;;; =====================================================================

(sp (make-wff
  '(FORALL R (IMPLIES (IS-RING R)
     (FORALL n (IMPLIES (IN n NN)
       (FORALL A (IMPLIES (IN A (MAT n n (CARR R)))
         (IN (DET R n A) (CARR R))))))))))
(di) (di)
(define dte-ind (use-induction))

;; ---- base ----
(dk-focus! (cdr (assq 'base dte-ind)))
(let ((a0 (dk-di-var!)))
  (fact 'det-zero 'R a0)
  (fact 'ring-one-in 'R)
  (subst (list '== (list 'DET 'R 0 a0) '(ONE R)))
  (ass))

;; ---- step ----
(dk-focus! (cdr (assq 'step dte-ind)))
(let ((a0 (dk-di-var!))
      (ih (cdr (assq 'ih dte-ind))))
  (mac 'det-cofactor)
  (fact 'nn-succ-closed 'n)
  (fact 'interval-in-set 1 '(succ n))
  (fact 'interval-card-in-nn 1 '(succ n))
  (fact 'ring-one-in 'R)
  (fact 'ring-neg-in-carr 'R '(ONE R))
  (fact 'ring-multiplicative-monoid-is-monoid 'R)
  (fact 'rmm-carr 'R)
  (fact 'eq-sym (list 'CARR dte-rmm) '(CARR R))
  (fact 'nn-one-in)
  (fact 'nn-le-refl 1)
  (fact 'nn-one-le-succ 'n)
  (fact 'interval-mem-intro 1 '(succ n) 1)      ; row 1 is a legal row index
  (have! (list 'IN dte-sign (list 'CARR dte-rmm))
    (lambda () (subst (list '= (list 'CARR dte-rmm) '(CARR R))) (ass)))
  (dk-focus-having! (list 'IN dte-sign (list 'CARR dte-rmm)))
  (let ((lam (caddr (cadr (dk-goal)))))         ; the FINSUM's summand
    (have! (list 'IN lam (list 'FUN '(INTERVAL 1 (succ n)) '(CARR R)))
      (lambda ()
        (let* ((opened (dk-opened (lambda () (lam-t))))   ; TWO leaves: SET, pointwise
               (sets (filter (lambda (l) (let ((g (dk-goal-of l)))
                                           (and (pair? g) (eq? (car g) 'IN) (eq? (caddr g) 'SET))))
                             opened))
               (typs (filter (lambda (l) (not (memq l sets))) opened)))
          (if (not (and (= 1 (length sets)) (= 1 (length typs))))
              (error "det-in-carrier: lam-t opened"
                     (map (lambda (l) (expression->string (dk-goal-of l))) opened)))
          (dk-focus! (car sets)) (ass)
          (dk-focus! (car typs))
          (let ((j (dk-di-var!)))
            (fact 'interval-elt-in-nn 1 '(succ n) j)
            (fact 'nn-succ-closed j)
            (fact 'mpow-type dte-rmm dte-sign (list 'succ j))
            (have! (list 'IN (list 'MPOW dte-rmm dte-sign (list 'succ j)) '(CARR R))
              (lambda () (subst (list '= '(CARR R) (list 'CARR dte-rmm))) (ass)))
            (dk-focus-having! (list 'IN (list 'MPOW dte-rmm dte-sign (list 'succ j)) '(CARR R)))
            (fact 'entry-in-carrier '(succ n) '(succ n) '(CARR R) a0 1 j)
            (fact 'minor-type 'R a0 1 j 'n)
            (dk-apply! ih (list 'MINOR a0 1 j 'n))       ; the IH at the minor
            (fact 'ring-carrier-closed-mul 'R (list 'ENTRY a0 1 j)
                  (list 'DET 'R 'n (list 'MINOR a0 1 j 'n)))
            (fact 'ring-carrier-closed-mul 'R (list 'MPOW dte-rmm dte-sign (list 'succ j))
                  (list '(MUL R) (list 'ENTRY a0 1 j)
                        (list 'DET 'R 'n (list 'MINOR a0 1 j 'n))))
            (ass)))))
    (dk-focus-having! (list 'IN lam (list 'FUN '(INTERVAL 1 (succ n)) '(CARR R))))
    (fact 'finsum-type-ring-additive-ag 'R '(INTERVAL 1 (succ n)) lam)
    (ass)))
(qed 'det-in-carrier-ind)
(topic! 'det-in-carrier-ind 'algebra)

;;; the support's own statement, binders and guards in ITS order
(sp (make-wff
  '(FORALL R (FORALL n (FORALL A
     (IMPLIES (IS-RING R)
     (IMPLIES (IN n NN)
     (IMPLIES (IN A (MAT n n (CARR R)))
       (IN (DET R n A) (CARR R))))))))))
(dk-peel!)
(fact 'det-in-carrier-ind 'R 'n 'A)
(ass)
(qed 'det-in-carrier)
(topic! 'det-in-carrier 'algebra)
