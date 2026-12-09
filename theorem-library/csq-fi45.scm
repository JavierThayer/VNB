;;; ====================================================================
;;; csq-fi45.scm -- FI Prop 4.5 with v^(-1/2) written 1 / CC-SQRT(v), as the notes write it:
;;;   u in CC, Re v > 0  =>  int_RR exp(-(u x + 1/2 v x^2)) dx = sqrt(2 pi) (1 / CC-SQRT(v)) exp(1/2 u^2 (1/v)).
;;; One citation of FT-GAUSS2's fg2-gauss-fi45 (kept: declared alternative, v^(-1/2) = CC-EXP(-1/2 CC-LOG(v)))
;;; plus the bridge cc-sqrt-recip-exp (csq-sqrt.scm) on the right half-plane (right-half-plane-in-slit).
;;; Agent CC-SQRT, wave FT3 (2026-12-07).  Destination: theorem-library/csq-fi45.scm.  Library: operator-algebras
;;; (beside fg2-vcont).  Load window: after theorem-library/fg2-vcont and theorem-library/csq-sqrt.
;;; Helper prefix cfi-.  Nothing asserted.
;;; ====================================================================
(define cfi-H '(SEP gmu_ CC (< 0 (REAL-PART gmu_))))
(define cfi-B '(BOREL-SETS RR-MS))
(define (cfi-done?) (sequent-node-grounded? (proof-state-focus *ps*)))
(define (cfi-chain! r)
  (if (dk-head-is? r 'IMPLIES) (dk-chain! r (lambda (a) (lambda () (ass)))) r))
(define (cfi-R v) (list '* '(SQRT (* 2 PI)) (list '* (list 'RECIP (list 'CC-SQRT v))
                                                  (list 'CC-EXP (list '* 1/2 (list '* '(* cfu_ cfu_) (list 'RECIP v)))))))
(sp (make-wff (list 'FORALL 'cfu_ (list 'IMPLIES '(IN cfu_ CC) (list 'FORALL 'cfv_ (list 'IMPLIES (list 'IN 'cfv_ cfi-H)
  (list 'AND (list 'IS-C-INTEGRABLE 'RR cfi-B 'LEB-LINE '(GAUSS-PHI1 cfu_ cfv_))
             (list '= (list 'COMPLEX-INTEGRAL 'RR cfi-B 'LEB-LINE '(GAUSS-PHI1 cfu_ cfv_)) (cfi-R 'cfv_)))))))))
(dk-peel!)
(dk-split-all! (list (cfi-chain! (dk-apply! (cfi-chain! (dk-cite! 'fg2-gauss-fi45 'cfu_)) 'cfv_))))
(dk-split-all! (list (cfi-chain! (dk-cite! 'right-half-plane-in-slit 'cfv_))))
(dk-have! '(IN cfv_ CC) (lambda () (sep-me (list 'IN 'cfv_ cfi-H)) (if (not (cfi-done?)) (ass))))
(define cfi-br (cfi-chain! (dk-cite! 'cc-sqrt-recip-exp 'cfv_)))
(dk-conj-close!
  (lambda ()
    (if (dk-asm? (dk-goal)) (ass)
        (begin (subst (list '= '(RECIP (CC-SQRT cfv_)) '(CC-EXP (* -1/2 (CC-LOG cfv_)))))
               (ass)))))
(qed 'gauss-fi45-cc-sqrt)
