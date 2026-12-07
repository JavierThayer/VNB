;;; fcl-cl2d.scm -- THE PAIRING ON CL2D: f, g in CL2D-SET(omega, ca, mu) give f conj(g) integrable, with the
;;; Cauchy-Schwarz bound.  Agent FT-CL1, wave FT1.  DESTINATION: theorem-library/fcl-cl2d.scm.
;;; Library: compact-groups (CL2D-SET lives there, structure-library/cl2-direct-vocab).
;;; Load window: after theorem-library/cl2-direct (cl2d-out) and theorem-library/fcl-l1 (c-integrable-pairing).
;;; Nothing is asserted.  The content is c-integrable-pairing (fcl-l1.scm) read through cl2d-out.
;;; Helper prefix fclq-.

(define (fclq-sq f) (list 'VNB-LAMBDA 'c2dx_ 'omega (list '* (list 'magnitude (list f 'c2dx_)) (list 'magnitude (list f 'c2dx_)))))
(define fclq-F '(VNB-LAMBDA c2dx_ omega (* (f c2dx_) (conjugate (g c2dx_)))))
(define (fclq-ri h) (list 'RINTEGRAL 'omega 'ca 'mu h))
(define fclq-CI (list 'COMPLEX-INTEGRAL 'omega 'ca 'mu fclq-F))
(define fclq-N (list 'CL1-NORM 'omega 'ca 'mu fclq-F))
(define fclq-AB (list '* (fclq-ri (fclq-sq 'f)) (fclq-ri (fclq-sq 'g))))

(sp (make-wff (dk-foralls '(omega ca mu f g)
  (dk-curry (list '(IS-MEASURE omega ca mu) '(IN f (CL2D-SET omega ca mu)) '(IN g (CL2D-SET omega ca mu)))
    (list 'AND (list 'IS-C-INTEGRABLE 'omega 'ca 'mu fclq-F)
      (list 'AND (list '<= (list '* fclq-N fclq-N) fclq-AB)
                 (list '<= (list '* (list 'magnitude fclq-CI) (list 'magnitude fclq-CI)) fclq-AB)))))))
(dk-peel!)
(let ((out (dk-cite! 'cl2d-out 'omega 'ca 'mu)))
  (for-each (lambda (h)
              (let ((l (dk-landed (lambda () (inst*! out h)))))
                (dk-split-all! l)))
            '(f g)))
(fact 'c-integrable-pairing 'omega 'ca 'mu 'f 'g)
(dk-split-all!)
(dk-conj-close! (lambda () (ass)))
(qed 'c-integrable-pairing-cl2d)
(topic! 'c-integrable-pairing-cl2d 'analysis)
