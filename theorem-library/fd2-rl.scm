;;; fd2-rl.scm -- THE RIEMANN-LEBESGUE LEMMA ON L^1(R^n), unconditional (FT-DENSE2).
;;; Agent FT-DENSE2, wave FT3 (2026-12-07).  Destination: theorem-library/fd2-rl.scm.  Helper prefix fd2q-.
;;; Load window: after theorem-library/fl1-l1 (FT-L1: riemann-lebesgue-of-translation-continuity) and
;;; theorem-library/fd2-tr (translation-continuity-l1, which is FT-L1's hypothesis TC verbatim).

(define (fd2q-sp vars hyps concl) (sp (make-wff (dk-foralls vars (dk-curry hyps concl)))))
(define (fd2q-qed! name) (qed name) (topic! name 'analysis))
(define fd2q-V '(FUN (INTERVAL 1 n) RR))
(fd2q-sp '(n f) (list '(IN n NN) '(<= 1 n) (list 'IS-C-INTEGRABLE fd2q-V '(BOREL-SETS (RN-MS n)) '(LEB n) 'f))
  (list 'FORALL 'eps (list 'IMPLIES '(POS-RR eps)
    (list 'FORSOME 'rad (list 'AND '(IN rad RR)
      (list 'FORALL 'th (list 'IMPLIES (list 'IN 'th fd2q-V)
        (list 'IMPLIES '(<= rad (RN-DOT n th th)) '(<= (magnitude ((FOURIER n f) th)) eps)))))))))
(dk-peel!)
(dk-cite! 'translation-continuity-l1 'n 'f)
(let ((rl (dk-chain! (dk-cite! 'riemann-lebesgue-of-translation-continuity 'n 'f) '()))
      (eps (cadr (find-first (lambda (a) (dk-head-is? a 'POS-RR)) (dk-asms)))))
  (dk-chain! (dk-apply! rl eps) '()))
(if (not (sequent-node-grounded? (proof-state-focus *ps*))) (ass))
(fd2q-qed! 'riemann-lebesgue)
