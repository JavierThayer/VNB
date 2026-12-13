;;; partial-b2b-gauss.scm -- th-main Obs 7.7 without hypothesis: the Fourier transform of Phi_{z, sigma}
;;; (PARTIAL-B2b, 2026-12-12).  gauss-fourier (FT-L1B) takes the complex Gaussian integral of Prop 7.5 as a
;;; curried hypothesis; that hypothesis is FT-GAUSS2's fg2-gauss-phi-rn-complex, verbatim, and is discharged here.
;;; Library: compact-groups (beside flb2-l1b).  Load window: after theorem-library/flb2-l1b (gauss-fourier) and
;;; theorem-library/fg2-zhol (fg2-gauss-phi-rn-complex).  Helper prefix pbg-.  Nothing is asserted.
(define (pbg-qed! name) (qed name) (topic! name 'analysis))
(define (pbg-sp vars hyps concl) (sp (make-wff (dk-foralls vars (dk-curry hyps concl)))))
(define (pbg-done?) (sequent-node-grounded? (proof-state-focus *ps*)))

;;; Obs 7.7: F Phi_{z, s}(t) = lambda(z, s) Phi_{-i z / s, 1/s}(t), z in CC^n, s > 0, n >= 1
(pbg-sp '(n s zc t)
  (list '(IN n NN) '(<= 1 n) '(IN s RR) '(< 0 s)
        '(FORALL zk_ (IMPLIES (IN zk_ (INTERVAL 1 n)) (IN (zc zk_) CC)))
        '(IN t (FUN (INTERVAL 1 n) RR)))
  '(= ((FOURIER n (GAUSS-PHI n zc s)) t)
      (* (* (POWER (RECIP (SQRT s)) n)
            (CC-EXP (* 1/2 (* (FINSUM (NORMED-AG-AS-ABELIAN-GROUP CC-NAG)
                                      (VNB-LAMBDA gphk_ (INTERVAL 1 n) (* (zc gphk_) (zc gphk_)))
                                      (INTERVAL 1 n))
                              (RECIP s)))))
         ((GAUSS-PHI n (VNB-LAMBDA flb2k_ (INTERVAL 1 n) (* (* (* -1 +i) (RECIP s)) (zc flb2k_))) (RECIP s)) t))))
(dk-peel!)
(dk-cite! 'fg2-gauss-phi-rn-complex)
(dk-chain! (dk-cite! 'gauss-fourier 'n 's 'zc 't) '())
(if (not (pbg-done?)) (ass))
(pbg-qed! 'gauss-fourier-hypothesis-free)
