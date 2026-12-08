;;; ccm-meas.scm -- CC-MULT (wave FT1, 2026-12-06): the algebra of complex measurable functions and the
;;; square-integrable functions that the multiplication operator needs.  Agent CC-MULT.
;;; DESTINATION: theorem-library/ccm-meas.scm.  Library: operator-algebras (it cites complex-measurable-intro and
;;; complex-measurable-parts, ba-spec3, and rx-im-conj, schwarz-reflection; measure does not import them).
;;; Load window: after theorem-library/ba-spec3 (complex-measurable-intro, -parts), theorem-library/sip-c,
;;; theorem-library/lp-seminorm (real-measurable-mul/-add/-sub/-const/-ptwise-eq) and theorem-library/
;;; schwarz-reflection (rx-im-conj); before theorem-library/ccm-mult, which cites all four theorems.
;;;
;;;   ccm-cmeas-mul      u, v complex measurable => x |-> u(x) v(x) complex measurable
;;;   ccm-cmeas-conj     u complex measurable => x |-> conj(u(x)) complex measurable
;;;   ccm-cmeas-sub      u, v complex measurable => x |-> u(x) - v(x) complex measurable
;;;   ccm-magsq-measurable  u complex measurable => x |-> |u(x)|^2 real measurable
;;;
;;; Helper prefix ccmm-.  Binders in the statements: cmw_ (used by no other file); cmy_ in the drivers.

(define (ccmm-iff->! iff)
  (if (not (dk-asm? (caddr iff)))
      (begin (ai iff) (detach! (list 'IMPLIES (cadr iff) (caddr iff)))))
  (caddr iff))
(define (ccmm-qed! name)
  (if (not (proof-done? *ps*))
      (begin
        (display "\n*** CCMM: ") (display name) (display " did NOT close.  Open leaves:\n")
        (for-each (lambda (l) (display "  ") (display (expression->string (dk-goal-of l))) (newline))
                  (dk-open-leaves))))
  (qed name))
(define (ccmm-show tag)
  (display "\n--- CCMM AT ") (display tag) (display " leaves=") (display (length (dk-open-leaves)))
  (display " GOAL: ") (display (expression->string (dk-goal))) (newline)
  (for-each (lambda (a) (display "      asm: ") (display (expression->string a)) (newline))
            (list-head (dk-asms) (min 25 (length (dk-asms)))))
  (flush-output))
(define (ccmm-close! tag)
  (if (and *ps* (not (proof-done? *ps*)) (not (dk-ass!)))
      (let ((g (dk-goal)))
        (if (and (dk-head-is? g '=) (dk-asm? (list '= (caddr g) (cadr g))))
            (begin (subst (list '= (caddr g) (cadr g))) (rfl))
            (ccmm-show tag)))))

(define (ccmm-re u) (list 'VNB-LAMBDA 'crx_ 'omega (list 'real-part (list u 'crx_))))
(define (ccmm-im u) (list 'VNB-LAMBDA 'crx_ 'omega (list 'imag-part (list u 'crx_))))
;;; the real-measurable function term a citation landed: (IS-REAL-MEASURABLE-FN omega ca F) -> F
(define (ccmm-fn f) (cadddr f))
;;; land u in FUN(omega, CC) from (IS-COMPLEX-MEASURABLE-FN omega ca u)
(define (ccmm-cfun! u)
  (let ((g (list 'IN u '(FUN omega CC))))
    (if (not (dk-asm? g))
        (dk-split! (ccmm-iff->! (dk-cite! 'is-complex-measurable-fn 'omega 'ca u))))
    g))
;;; the parts of u, real measurable; returns (RE IM) as terms
(define (ccmm-parts! u)
  (if (not (dk-asm? (list 'IS-REAL-MEASURABLE-FN 'omega 'ca (ccmm-re u))))
      (dk-split! (dk-cite! 'complex-measurable-parts 'omega 'ca u)))
  (list (ccmm-re u) (ccmm-im u)))
;;; type (f y) in CC from f in FUN(omega, CC), y in omega
(define (ccmm-app-cc! f y) (dk-cite! 'fun-apply-type-c f 'omega 'CC y))
;;; prove (FORALL cmy_ (IMPLIES (IN cmy_ omega) (= LHS[cmy_] RHS[cmy_]))) on a lane, typing the
;;; applications of FNS, reducing every redex, then running CLOSE! on the reduced goal (y passed)
(define (ccmm-ptwise! lhs rhs fns close!)
  (let ((claim (list 'FORALL 'cmy_ (list 'IMPLIES '(IN cmy_ omega) (list '= (lhs 'cmy_) (rhs 'cmy_))))))
    (dk-have! claim
      (lambda ()
        (let* ((lk (dk-peel!))
               (y (cadr (car (filter (lambda (f) (and (dk-head-is? f 'IN) (eq? (caddr f) 'omega))) lk)))))
          (for-each (lambda (f) (ccmm-app-cc! f y)) fns)
          (if (dk--redex? (dk-goal)) (dk-lam-b!))
          (close! y))))
    claim))
;;; goal (IN (VNB-LAMBDA x omega body) (FUN omega CC)); FNS are typed in FUN(omega, CC)
(define (ccmm-lam-cc! fns typer)
  (dk-cite! 'fun-domain-in-set 'omega 'CC (car fns))
  (dk-lam-type!
    (lambda ()
      (let* ((lk (dk-peel!))
             (y (cadr (car (filter (lambda (f) (and (dk-head-is? f 'IN) (eq? (caddr f) 'omega))) lk)))))
        (for-each (lambda (f) (ccmm-app-cc! f y)) fns)
        (typer y)))
    (lambda () (dk-ass!))))
(define (ccmm-cc-close!)
  (if (not (dk-ass!)) (dk-have! (dk-goal) (lambda () (type-term)))))

;;; ---- products, conjugates, differences (pointwise form: w is any function on omega with the
;;; given values, so that no beta-redex is left inside a lambda) --------------------------------------
(define (ccmm-hyp op) (list 'FORALL 'cmy_ (list 'IMPLIES '(IN cmy_ omega) (list '= '(w_ cmy_) (op 'cmy_)))))
(define (ccmm-stmt3 op)
  (list 'FORALL 'omega (list 'FORALL 'ca (list 'FORALL 'u_ (list 'FORALL 'v_ (list 'FORALL 'w_
    (list 'IMPLIES '(IS-SIGMA-ALGEBRA omega ca) (list 'IMPLIES '(IS-COMPLEX-MEASURABLE-FN omega ca u_)
    (list 'IMPLIES '(IS-COMPLEX-MEASURABLE-FN omega ca v_) (list 'IMPLIES '(IN w_ (FUN omega CC))
    (list 'IMPLIES (ccmm-hyp op) '(IS-COMPLEX-MEASURABLE-FN omega ca w_))))))))))))
;;; rewrite (w_ y) by the hypothesis, then run CLOSE!
(define (ccmm-w-close! op y close!)
  (dk-apply! (ccmm-hyp op) y)
  (subst (list '= (list 'w_ y) (op y)))
  (close!))
(define (ccmm-mul-op y) (list '* (list 'u_ y) (list 'v_ y)))
(define (ccmm-sub-op y) (list '- (list 'u_ y) (list 'v_ y)))
(define (ccmm-conj-op y) (list 'conjugate (list 'u_ y)))

(sp (make-wff (ccmm-stmt3 ccmm-mul-op)))
(dk-peel!)
(ccmm-cfun! 'u_) (ccmm-cfun! 'v_)
(let* ((pu (ccmm-parts! 'u_)) (pv (ccmm-parts! 'v_))
       (m1 (dk-cite! 'real-measurable-mul 'omega 'ca (car pu) (car pv)))
       (m2 (dk-cite! 'real-measurable-mul 'omega 'ca (cadr pu) (cadr pv)))
       (pp (dk-cite! 'real-measurable-sub 'omega 'ca (ccmm-fn m1) (ccmm-fn m2)))
       (m3 (dk-cite! 'real-measurable-mul 'omega 'ca (car pu) (cadr pv)))
       (m4 (dk-cite! 'real-measurable-mul 'omega 'ca (cadr pu) (car pv)))
       (qq (dk-cite! 'real-measurable-add 'omega 'ca (ccmm-fn m3) (ccmm-fn m4)))
       (p (ccmm-fn pp)) (q (ccmm-fn qq)))
  (ccmm-ptwise! (lambda (y) (list 'real-part (list 'w_ y))) (lambda (y) (list p y)) '(u_ v_)
    (lambda (y) (ccmm-w-close! ccmm-mul-op y
                  (lambda () (dk-cite! 'cc-re-mul (list 'u_ y) (list 'v_ y)) (ccmm-close! 'mul-re)))))
  (ccmm-ptwise! (lambda (y) (list 'imag-part (list 'w_ y))) (lambda (y) (list q y)) '(u_ v_)
    (lambda (y) (ccmm-w-close! ccmm-mul-op y
                  (lambda () (dk-cite! 'cc-im-mul (list 'u_ y) (list 'v_ y)) (ccmm-close! 'mul-im)))))
  (dk-cite! 'complex-measurable-intro 'omega 'ca 'w_ p q)
  (ccmm-close! 'mul-end))
(ccmm-qed! 'ccm-cmeas-mul)

(sp (make-wff (ccmm-stmt3 ccmm-sub-op)))
(dk-peel!)
(ccmm-cfun! 'u_) (ccmm-cfun! 'v_)
(let* ((pu (ccmm-parts! 'u_)) (pv (ccmm-parts! 'v_))
       (pp (dk-cite! 'real-measurable-sub 'omega 'ca (car pu) (car pv)))
       (qq (dk-cite! 'real-measurable-sub 'omega 'ca (cadr pu) (cadr pv)))
       (p (ccmm-fn pp)) (q (ccmm-fn qq)))
  (ccmm-ptwise! (lambda (y) (list 'real-part (list 'w_ y))) (lambda (y) (list p y)) '(u_ v_)
    (lambda (y) (ccmm-w-close! ccmm-sub-op y
                  (lambda () (dk-cite! 'cc-re-sub (list 'u_ y) (list 'v_ y)) (ccmm-close! 'sub-re)))))
  (ccmm-ptwise! (lambda (y) (list 'imag-part (list 'w_ y))) (lambda (y) (list q y)) '(u_ v_)
    (lambda (y) (ccmm-w-close! ccmm-sub-op y
                  (lambda () (dk-cite! 'cc-im-sub (list 'u_ y) (list 'v_ y)) (ccmm-close! 'sub-im)))))
  (dk-cite! 'complex-measurable-intro 'omega 'ca 'w_ p q)
  (ccmm-close! 'sub-end))
(ccmm-qed! 'ccm-cmeas-sub)

(define ccmm-Z '(VNB-LAMBDA cx_ omega 0))
(sp (make-wff (list 'FORALL 'omega (list 'FORALL 'ca (list 'FORALL 'u_ (list 'FORALL 'w_
    (list 'IMPLIES '(IS-SIGMA-ALGEBRA omega ca) (list 'IMPLIES '(IS-COMPLEX-MEASURABLE-FN omega ca u_)
    (list 'IMPLIES '(IN w_ (FUN omega CC))
    (list 'IMPLIES (ccmm-hyp ccmm-conj-op) '(IS-COMPLEX-MEASURABLE-FN omega ca w_)))))))))))
(dk-peel!)
(ccmm-cfun! 'u_)
(dk-cite! 'rr-zero-in)
(let* ((pu (ccmm-parts! 'u_))
       (z0 (dk-cite! 'real-measurable-const 'omega 'ca 0))
       (qq (dk-cite! 'real-measurable-sub 'omega 'ca ccmm-Z (cadr pu)))
       (p (car pu)) (q (ccmm-fn qq)))
  (ccmm-ptwise! (lambda (y) (list 'real-part (list 'w_ y))) (lambda (y) (list p y)) '(u_)
    (lambda (y) (ccmm-w-close! ccmm-conj-op y
                  (lambda () (dk-cite! 'cc-re-conj (list 'u_ y)) (ccmm-close! 'conj-re)))))
  (ccmm-ptwise! (lambda (y) (list 'imag-part (list 'w_ y))) (lambda (y) (list q y)) '(u_)
    (lambda (y) (ccmm-w-close! ccmm-conj-op y
                  (lambda ()
                    (subst (dk-cite! 'rx-im-conj (list 'u_ y)))
                    (dk-cite! 'imag-part-in-rr (list 'u_ y))
                    (if (not (dk-ass!)) (crs))))))
  (dk-cite! 'complex-measurable-intro 'omega 'ca 'w_ p q)
  (ccmm-close! 'conj-end))
(ccmm-qed! 'ccm-cmeas-conj)

;;; ---- |u|^2 is real measurable -----------------------------------------------------------------
(define ccmm-MSQ '(VNB-LAMBDA cmw_ omega (* (magnitude (u_ cmw_)) (magnitude (u_ cmw_)))))
(sp (make-wff '(FORALL omega (FORALL ca (FORALL u_ (IMPLIES (IS-COMPLEX-MEASURABLE-FN omega ca u_)
    (IS-REAL-MEASURABLE-FN omega ca (VNB-LAMBDA cmw_ omega (* (magnitude (u_ cmw_)) (magnitude (u_ cmw_)))))))))))
(dk-peel!)
(ccmm-cfun! 'u_)
(let* ((pu (ccmm-parts! 'u_))
       (m1 (dk-cite! 'real-measurable-mul 'omega 'ca (car pu) (car pu)))
       (m2 (dk-cite! 'real-measurable-mul 'omega 'ca (cadr pu) (cadr pu)))
       (ff (dk-cite! 'real-measurable-add 'omega 'ca (ccmm-fn m1) (ccmm-fn m2)))
       (f (ccmm-fn ff)))
  (dk-split! (ccmm-iff->! (dk-cite! 'is-real-measurable-fn 'omega 'ca f)))
  (dk-cite! 'fun-domain-in-set 'omega 'CC 'u_)
  (dk-have! (list 'IN ccmm-MSQ '(FUN omega RR))
    (lambda ()
      (dk-lam-type!
        (lambda ()
          (let* ((lk (dk-peel!))
                 (y (cadr (car (filter (lambda (h) (and (dk-head-is? h 'IN) (eq? (caddr h) 'omega))) lk)))))
            (ccmm-app-cc! 'u_ y)
            (dk-cite! 'cc-magnitude-closed (list 'u_ y))
            (ccmm-cc-close!)))
        (lambda () (dk-ass!)))))
  (dk-have! (list 'FORALL 'cmy_ (list 'IMPLIES '(IN cmy_ omega) (list '= (list f 'cmy_) (list ccmm-MSQ 'cmy_))))
    (lambda ()
      (let* ((lk (dk-peel!))
             (y (cadr (car (filter (lambda (h) (and (dk-head-is? h 'IN) (eq? (caddr h) 'omega))) lk)))))
        (ccmm-app-cc! 'u_ y)
        (dk-lam-b!)
        (dk-cite! 'cc-magnitude-sq (list 'u_ y))
        (ccmm-close! 'msq-pt))))
  (dk-cite! 'real-measurable-ptwise-eq 'omega 'ca f ccmm-MSQ)
  (ccmm-close! 'msq-end))
(ccmm-qed! 'ccm-magsq-measurable)
