;;; ca8-mtest.scm -- the Weierstrass M-test in the form IS-NORMALLY-CONVERGENT reads.
;;; Agent CA-8B, 2026-11-07.  Library: complex-analysis (it states with CC-SUP-NORM / IS-NORMALLY-CONVERGENT).
;;;
;;;   cc-weierstrass-m-test   u in FUN(NN, FUN(D, CC)), xs subset D, |u_i(x)| <= M_i for all x in xs,
;;;                           M_i >= 0, sum M_i convergent  =>  IS-NORMALLY-CONVERGENT(u, xs)
;;;
;;; The proof is the one of cps-normally-convergent (cc-power-series-laws), with the bound a hypothesis:
;;; cc-sup-norm-bound puts each ||u_i||_sup in [0, M_i], and comparison-test gives the convergence.
;;; Helper prefix c8m-.

(define c8m-ty '(IN cmtu_ (FUN NN (FUN cmtd_ CC))))
(define c8m-bd '(FORALL cpsi_ (IMPLIES (IN cpsi_ NN) (FORALL cpsx_ (IMPLIES (IN cpsx_ cmtx_)
                   (<= (magnitude ((cmtu_ cpsi_) cpsx_)) (cmtm_ cpsi_)))))))
(define c8m-nn '(FORALL cpsi_ (IMPLIES (IN cpsi_ NN) (<= 0 (cmtm_ cpsi_)))))
(define (c8m-open?) (not (sequent-node-grounded? (proof-state-focus *ps*))))
(define (c8m-ass!) (if (c8m-open?) (ass)))

(sp (make-wff (list 'FORALL 'cmtd_ (list 'FORALL 'cmtu_ (list 'IMPLIES c8m-ty (list 'FORALL 'cmtx_ (list 'IMPLIES '(SUBSET cmtx_ cmtd_)
  (list 'FORALL 'cmtm_ (list 'IMPLIES '(IN cmtm_ (FUN NN RR)) (list 'IMPLIES '(SERIES-CONVERGES cmtm_)
    (list 'IMPLIES c8m-bd (list 'IMPLIES c8m-nn '(IS-NORMALLY-CONVERGENT cmtu_ cmtx_)))))))))))))
(dk-peel!)
(let* ((u (cadr (dk-goal))) (xs (caddr (dk-goal)))
       (dd 'cmtd_)
       (hbd (dk-pick (lambda (f) (and (dk-head-is? f 'FORALL) (dk-contains? f 'magnitude))) "bound"))
       (hnn (dk-pick (lambda (f) (and (dk-head-is? f 'FORALL) (not (dk-contains? f 'cpsx_)) (dk-contains? f '<=))) "nonnegativity"))
       (mm 'cmtm_)
       ;; ||u_i||_sup in RR, 0 <= it, it <= M_i
       (core! (lambda (i)
                (dk-cite! 'fun-apply-type-c mm 'NN 'RR i)
                (dk-apply! hnn i)
                (dk-cite! 'fun-apply-type-c u 'NN (list 'FUN dd 'CC) i)
                (let ((ty (list 'FORALL 'cpsx_ (list 'IMPLIES (list 'IN 'cpsx_ xs) (list 'IN (list (list u i) 'cpsx_) 'CC)))))
                  (if (not (dk-asm? ty))
                      (dk-have! ty (lambda () (let ((x (dk-di-var!)))
                                                (fact 'subset-mem-fwd xs dd x)
                                                (dk-cite! 'fun-apply-type-c (list u i) dd 'CC x)
                                                (c8m-ass!))))))
                (dk-apply! hbd i)
                (dk-split-all! (list (dk-cite! 'cc-sup-norm-bound (list u i) xs (list mm i))))))
       (snf (list 'VNB-LAMBDA 'cpsi_ 'NN (list 'CC-SUP-NORM (list u 'cpsi_) xs))))
  (dk-have! (list 'FORALL 'cpsi_ (list 'IMPLIES '(IN cpsi_ NN) (list 'IN (list 'CC-SUP-NORM (list u 'cpsi_) xs) 'RR)))
    (lambda () (let ((i (dk-di-var!))) (core! i) (c8m-ass!))))
  (dk-have! (list 'IN snf '(FUN NN RR))
    (lambda () (dk-lam-type! (lambda () (let ((i (dk-di-var!))) (core! i) (c8m-ass!))))))
  (let ((tw (list 'FORALL 'n (list 'IMPLIES '(IN n NN) (list 'AND (list '<= 0 (list snf 'n)) (list '<= (list snf 'n) (list mm 'n)))))))
    (dk-have! tw
      (lambda () (let ((i (dk-di-var!)))
                   (core! i)
                   (dk-lam-b!)
                   (dk-conj-close! (lambda () (c8m-ass!))))))
    (dk-have! (list 'AND tw (list 'SERIES-CONVERGES mm)) (lambda () (dk-conj-close! (lambda () (c8m-ass!))))))
  (dk-cite! 'comparison-test snf mm)
  (mac 'IS-NORMALLY-CONVERGENT)
  (dk-conj-close! (lambda () (c8m-ass!))))
(qed 'cc-weierstrass-m-test)
(topic! 'cc-weierstrass-m-test 'analysis)
