;;; fbf-lp-vector-space.scm -- construction-of-measures Definition 2.22: for 1 <= p < inf the measurable f with
;;; |f|^p integrable form a vector space (closed under sums and real scalar multiples), seminormed by ||f||_p.
;;;
;;; "|f|^p integrable" is INTEGRAL(omega, ca, mu, PTWISE-EPOW(omega, ABS-FN(omega, f), p)) in RR, the form of
;;; lp-norm-finite-iff.  No quotient by null functions (the user's decision): the classes are represented by
;;; their members.
;;;
;;; lp-closed-add     f, g in L^p => f + g measurable, |f + g|^p integrable, ||f + g||_p <= ||f||_p + ||g||_p
;;; lp-closed-scalar  f in L^p, c in RR => c f measurable, |c f|^p integrable, ||c f||_p = |c| ||f||_p
;;; lp-vector-space   both closures in one statement
;;;
;;; Route: lp-norm-finite-iff turns integrability into ||.||_p in RR; Minkowski (lp-norm-triangle) and
;;; homogeneity (lp-norm-homogeneous) bound ||f + g||_p and compute ||c f||_p by real numbers; a value of
;;; [0, +inf] below a real is real (rps-below-real-is-real); lp-norm-finite-iff back.  Mechanics copied from
;;; lp-complete.scm (lp-norm-sub-le).
;;;
;;; Library: measure.  Load window: after theorem-library/lp-complete (load.scm 3950, the end of the L^p block);
;;; the citations' latest file is lp-convergence (lp-norm-finite-iff, 3926).

(define (fbl-LP h) (list 'LP-NORM 'omega 'ca 'mu 'p h))
(define (fbl-I h) (list 'INTEGRAL 'omega 'ca 'mu (list 'PTWISE-EPOW 'omega (list 'ABS-FN 'omega h) 'p)))
(define fbl-sum '(VNB-LAMBDA sx_ omega (+ (f sx_) (g sx_))))
(define fbl-sc '(VNB-LAMBDA sx_ omega (* c (f sx_))))
(define (fbl-has-lam? g)
  (and (pair? g)
       (or (and (pair? (car g)) (eq? (caar g) 'VNB-LAMBDA))
           (let loop ((l g)) (and (pair? l) (or (fbl-has-lam? (car l)) (loop (cdr l))))))))
(define (fbl-beta!) (if (fbl-has-lam? (dk-goal)) (dk-lam-b!)))
(define (fbl-open?) (not (sequent-node-grounded? (proof-state-focus *ps*))))
(define (fbl-split! c)
  (if (and (pair? c) (eq? (car c) 'AND) (dk-asm? (cadr c)) (dk-asm? (caddr c))) c (dk-split! c)))
(define (fbl-setup!)
  (fact 'rr-zero-in)
  (dk-project! '(IS-SIGMA-ALGEBRA omega ca) 'is-measure '(IS-MEASURE omega ca mu))
  (dk-cite! 'sigma-algebra-ambient-set 'omega 'ca)
  (if (not (dk-asm? '(< 0 p))) (dk-have! '(< 0 p) (lambda () (dk-ineq! '(IN p RR) '(<= 1 p))))))
(define (fbl-recip-p!)
  (if (not (dk-asm? '(IN (recip p) RR)))
      (begin
        (dk-have! '(NOT (= p 0)) (lambda () (di) (dk-absurd! '(IN p RR) '(= p 0) '(< 0 p))))
        (dk-have! '(AND (IN p RR) (NOT (= p 0))) (lambda () (dk-conj-close! (lambda () (dk-ass!)))))
        (dk-cite! 'rr-recip-closed 'p)
        (dk-cite! 'rr-recip-pos 'p))))
;; h real measurable in context: (IN (LP h) RR-POS-STAR)
(define (fbl-lp-rps! h)
  (if (not (dk-asm? (list 'IN (fbl-LP h) 'RR-POS-STAR)))
      (begin
        (fbl-recip-p!)
        (fbl-split! (dk-cite! 'integral-abs-fn 'omega 'ca 'mu h))
        (dk-cite! 'measurable-fn-epow 'omega 'ca (list 'ABS-FN 'omega h) 'p)
        (dk-cite! 'integral-in 'omega 'ca 'mu (list 'PTWISE-EPOW 'omega (list 'ABS-FN 'omega h) 'p))
        (dk-cite! 'epow-in (fbl-I h) '(recip p))
        (let ((e (dk-cite! 'lp-norm-as-epow 'omega 'ca 'mu 'p h)))
          (dk-have! (list 'IN (fbl-LP h) 'RR-POS-STAR) (lambda () (subst e) (dk-ass!)))))))
;; h real measurable, (I h) in RR in context: (IN (LP h) RR)
(define (fbl-lp-real-of-int! h)
  (let ((iff (dk-cite! 'lp-norm-finite-iff 'omega 'ca 'mu 'p h)))
    (ai iff)
    (detach! (list 'IMPLIES (caddr iff) (cadr iff)))))
;; h real measurable, (LP h) in RR in context: (IN (I h) RR)
(define (fbl-int-of-lp-real! h)
  (let ((iff (dk-cite! 'lp-norm-finite-iff 'omega 'ca 'mu 'p h)))
    (ai iff)
    (detach! (list 'IMPLIES (cadr iff) (caddr iff)))))

(define fbl-hyps-f
  '((IS-MEASURE omega ca mu) (IN p RR) (<= 1 p)
    (IS-REAL-MEASURABLE-FN omega ca f) (IN (INTEGRAL omega ca mu (PTWISE-EPOW omega (ABS-FN omega f) p)) RR)))
(define fbl-hyps-g
  '((IS-REAL-MEASURABLE-FN omega ca g) (IN (INTEGRAL omega ca mu (PTWISE-EPOW omega (ABS-FN omega g) p)) RR)))
(define (fbl-alls vars body) (fold-right (lambda (v acc) (list 'FORALL v acc)) body vars))
(define (fbl-imps hyps concl) (fold-right (lambda (h acc) (list 'IMPLIES h acc)) concl hyps))

;;; ---------------------------------------------------------------- sums
(define fbl-add-concl
  `(AND (IS-REAL-MEASURABLE-FN omega ca ,fbl-sum)
   (AND (IN ,(fbl-I fbl-sum) RR)
        (<= ,(fbl-LP fbl-sum) (+ ,(fbl-LP 'f) ,(fbl-LP 'g))))))
(sp (make-wff (fbl-alls '(omega ca mu p f g) (fbl-imps (append fbl-hyps-f fbl-hyps-g) fbl-add-concl))))
(dk-peel!)
(fbl-setup!)
(let ((lf (fbl-LP 'f)) (lg (fbl-LP 'g)) (ls (fbl-LP fbl-sum)))
  (dk-cite! 'real-measurable-add 'omega 'ca 'f 'g)
  (fbl-lp-real-of-int! 'f)
  (fbl-lp-real-of-int! 'g)
  (fbl-lp-rps! 'f) (fbl-lp-rps! 'g) (fbl-lp-rps! fbl-sum)
  (dk-cite! 'rr-pos-star-nonneg lf) (dk-cite! 'rr-pos-star-nonneg lg)
  (let ((tri (dk-cite! 'lp-norm-triangle 'omega 'ca 'mu 'p 'f 'g)))
    (dk-cite! 'eplus-real-defined lf lg)
    (dk-cite! 'binplus-apply lf lg)
    (let ((t2 (dk-rewrite-h! tri (list 'eplus lf lg) (list 'binplus lf lg))))
      (dk-rewrite-h! t2 (list 'binplus lf lg) (list '+ lf lg))))
  (dk-have! (list 'IN (list '+ lf lg) 'RR) (lambda () (dk-type! (list '+ lf lg))))
  (dk-cite! 'rps-below-real-is-real ls (list '+ lf lg))
  (fbl-int-of-lp-real! fbl-sum)
  (dk-conj-close! (lambda () (dk-ass!))))
(qed 'lp-closed-add)

;;; ---------------------------------------------------------------- scalar multiples
(define fbl-sc-concl
  `(AND (IS-REAL-MEASURABLE-FN omega ca ,fbl-sc)
   (AND (IN ,(fbl-I fbl-sc) RR)
        (= ,(fbl-LP fbl-sc) (* (abs c) ,(fbl-LP 'f))))))
(sp (make-wff (fbl-alls '(omega ca mu p f c) (fbl-imps (append fbl-hyps-f '((IN c RR))) fbl-sc-concl))))
(dk-peel!)
(fbl-setup!)
(let* ((lf (fbl-LP 'f)) (ls (fbl-LP fbl-sc))
       (kc '(VNB-LAMBDA cx_ omega c))
       (pr '(VNB-LAMBDA sx_ omega (* ((VNB-LAMBDA cx_ omega c) sx_) (f sx_)))))
  ;; measurability: c * f is the product of the constant c and f, pointwise
  (dk-project! '(IN f (FUN omega RR)) 'is-real-measurable-fn '(IS-REAL-MEASURABLE-FN omega ca f))
  (dk-cite! 'real-measurable-const 'omega 'ca 'c)
  (dk-cite! 'real-measurable-mul 'omega 'ca kc 'f)
  (dk-project! (list 'IN pr '(FUN omega RR)) 'is-real-measurable-fn (list 'IS-REAL-MEASURABLE-FN 'omega 'ca pr))
  (dk-have! (list 'IN fbl-sc '(FUN omega RR))
    (lambda () (dk-lam-type! (lambda () (let ((x (dk-di-var!))) (dk-cite! 'fun-apply-type-c 'f 'omega 'RR x)
                                          (let ((n (proof-state-focus *ps*)))
                                            (dk-type! (cadr (dk-goal)))
                                            (if (not (sequent-node-grounded? n)) (dk-ass!)))))
                             (lambda () (dk-ass!)))))
  (dk-have! (list 'FORALL 'ex_ (list 'IMPLIES '(IN ex_ omega) (list '= (list pr 'ex_) (list fbl-sc 'ex_))))
    (lambda () (let ((x (dk-di-var!))) (dk-cite! 'fun-apply-type-c 'f 'omega 'RR x) (fbl-beta!) (if (fbl-open?) (rfl)))))
  (dk-cite! 'real-measurable-ptwise-eq 'omega 'ca pr fbl-sc)
  ;; the norm
  (fbl-lp-real-of-int! 'f)
  (fbl-lp-rps! 'f)
  (dk-cite! 'rr-pos-star-nonneg lf)
  (dk-cite! 'rr-abs-closed 'c)
  (dk-cite! 'rr-abs-nonneg 'c)
  (let ((hm (dk-cite! 'lp-norm-homogeneous 'omega 'ca 'mu 'p 'f 'c)))
    (fbl-split! (dk-cite! 'etimes-real-in '(abs c) lf))
    (dk-cite! 'etimes-real-defined '(abs c) lf)
    (dk-cite! 'bintimes-apply '(abs c) lf)
    (let* ((h2 (dk-rewrite-h! hm (list 'etimes '(abs c) lf) (list 'bintimes '(abs c) lf)))
           (h3 (dk-rewrite-h! h2 (list 'bintimes '(abs c) lf) (list '* '(abs c) lf))))
      (dk-have! (list 'IN (list '* '(abs c) lf) 'RR) (lambda () (dk-type! (list '* '(abs c) lf))))
      (dk-have! (list 'IN ls 'RR) (lambda () (subst h3) (dk-ass!)))))
  (fbl-int-of-lp-real! fbl-sc)
  (dk-conj-close! (lambda () (dk-ass!))))
(qed 'lp-closed-scalar)

;;; ---------------------------------------------------------------- Definition 2.22: L^p is a vector space
(define fbl-vs-concl
  `(AND (AND (IS-REAL-MEASURABLE-FN omega ca ,fbl-sum) (IN ,(fbl-I fbl-sum) RR))
        (FORALL c (IMPLIES (IN c RR)
          (AND (IS-REAL-MEASURABLE-FN omega ca ,fbl-sc) (IN ,(fbl-I fbl-sc) RR))))))
(sp (make-wff (fbl-alls '(omega ca mu p f g) (fbl-imps (append fbl-hyps-f fbl-hyps-g) fbl-vs-concl))))
(dk-peel!)
(fbl-split! (dk-cite! 'lp-closed-add 'omega 'ca 'mu 'p 'f 'g))
(dk-conj-close!
  (lambda ()
    (cond
      ((dk-ass!) #t)
      ((dk-head-is? (dk-goal) 'AND) (dk-conj-close! (lambda () (dk-ass!))))
      (#t
       (let ((cv (dk-di-var!)))
         (let ((r (dk-cite! 'lp-closed-scalar 'omega 'ca 'mu 'p 'f cv)))
           (fbl-split! r)
           (dk-conj-close! (lambda () (dk-ass!)))))))))
(qed 'lp-vector-space)

(display ";; FBF qed failures: ") (display *vnb-qed-failures*) (newline)
