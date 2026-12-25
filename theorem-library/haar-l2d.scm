;;; haar-l2d.scm -- the direct complex L^2 of the Haar measure of a compact metric group, HAAR-L2D(g)
;;; (structure-library/haar-l2d-vocab.scm): its unfold, it is a Hilbert space, the unitary bridge from HAAR-L2,
;;; and the density of the continuous functions.
;;; MOVED (cut, not copied) by agent E0 (bundle D-0 of Operadores 10.2), 2026-12-23, from the tail of
;;; theorem-library/cl2-direct.scm (part J), so that cl2-direct.scm, which is general, could be assigned to library
;;; operator-algebras.  Names, statements and proofs unchanged; helpers copied and renamed dz0i- (cl2-direct).
;;; Library: compact-groups (HAAR-MEASURE, cg-haar.scm).  Load window: after theorem-library/cl2-direct and
;;; theorem-library/cg-haar; before theorem-library/uconj (the first citer).  Nothing asserted.

;;; ---------------------------------------------------------------------------------------------
;;; helpers copied from theorem-library/cl2-direct.scm (no proof step); renamed c2d- -> dz0i-, c2dx- -> dz0ix-, c2dm- -> dz0im-, c2h- -> dz0ih-, c2j- -> dz0ij-

(define (dz0i-qed! name)
  (if (not (proof-done? *ps*))
      (for-each (lambda (l)
                  (display ";; C2D OPEN ") (display (expression->string (dk-goal-of l))) (newline)
                  (for-each (lambda (a) (display ";; C2D    asm: ") (display (expression->string a)) (newline))
                            (list-head (dk-asms-of l) (min 40 (length (dk-asms-of l))))))
                (dk-open-leaves)))
  (qed name) (topic! name 'analysis))
(define (dz0i-done?) (sequent-node-grounded? (proof-state-focus *ps*)))
(define (dz0i-close!) (if (not (dz0i-done?)) (if (dk-asm? (dk-goal)) (ass) (rfl))))
(define (dz0ij-gp om u v) (list 'VNB-LAMBDA 'c2dx_ om (list '+ (list u 'c2dx_) (list '* '+i (list v 'c2dx_)))))
;; the classes of u + i v, u and v continuous on the compact space S
(define (dz0ij-bb s om ca mu)
  (list 'SEP 'c2dk_ (list 'VEC (list 'CL2D-HILBERT om ca mu))
    (list 'FORSOME 'c2dka_ (list 'AND (list 'IN 'c2dka_ (list 'CONT-FNS s))
      (list 'FORSOME 'c2dkb_ (list 'AND (list 'IN 'c2dkb_ (list 'CONT-FNS s))
        (list '= 'c2dk_ (list 'CL2D-CLASS om ca mu (dz0ij-gp om 'c2dka_ 'c2dkb_)))))))))

;;; ---------------------------------------------------------------------------------------------
;;; moved from theorem-library/cl2-direct.scm (cut, proof text unchanged)

;;; ---- the direct Haar L^2 ----------------------------------------------------------------------
(define dz0ij-gm '(METRIC-GROUP-MS hg))
(define dz0ij-gpt (list 'PTS dz0ij-gm))
(define dz0ij-gbs (list 'BOREL-SETS dz0ij-gm))
(define dz0ij-hm '(HAAR-MEASURE hg))
(define dz0ij-ld '(HAAR-L2D hg))
(define dz0ij-ldexp (list 'CL2D-HILBERT dz0ij-gpt dz0ij-gbs dz0ij-hm))
(define (dz0ij-gst body)
  (list 'FORALL 'hg (list 'IMPLIES '(IS-METRIC-GROUP hg) (list 'IMPLIES (list 'IS-COMPACT dz0ij-gm) body))))
(define (dz0ij-gbase!)
  (dk-cite! 'haar-measure-finite 'hg)
  (dk-iff-parts! (dk-cite! 'is-finite-measure dz0ij-gpt dz0ij-gbs dz0ij-hm))
  (dk-cite! 'haar-l2d-unfold 'hg))

(sp (make-wff (list 'FORALL 'hg (list '== dz0ij-ld dz0ij-ldexp))))
(dk-peel!)
(mac 'HAAR-L2D)
(qrfl)
(dz0i-qed! 'haar-l2d-unfold)

(sp (make-wff (dz0ij-gst (list 'IS-HILBERT-SPACE dz0ij-ld))))
(dk-peel!)
(dz0ij-gbase!)
(dk-cite! 'cl2d-hilbert-is-hilbert-space dz0ij-gpt dz0ij-gbs dz0ij-hm)
(subst (list '== dz0ij-ld dz0ij-ldexp))
(dz0i-close!)
(dz0i-qed! 'haar-l2d-hilbert)

(sp (make-wff (dz0ij-gst (list 'IS-UNITARY-OP '(HAAR-L2 hg) dz0ij-ld (list 'CL2-TO-CL2D dz0ij-gpt dz0ij-gbs dz0ij-hm)))))
(dk-peel!)
(dz0ij-gbase!)
(dk-cite! 'haar-l2-unfold 'hg)
(dk-cite! 'cl2d-bridge-unitary dz0ij-gpt dz0ij-gbs dz0ij-hm)
(subst (list '== dz0ij-ld dz0ij-ldexp))
(subst (list '== '(HAAR-L2 hg) (list 'CL2-HILBERT dz0ij-gpt dz0ij-gbs dz0ij-hm)))
(dz0i-close!)
(dz0i-qed! 'haar-l2d-bridge-unitary)

(sp (make-wff (dz0ij-gst (list 'IS-DENSE (list 'IP-METRIC-SPACE dz0ij-ld) (dz0ij-bb dz0ij-gm dz0ij-gpt dz0ij-gbs dz0ij-hm)))))
(dk-peel!)
(dz0ij-gbase!)
(dk-cite! 'cl2d-cont-dense dz0ij-gm dz0ij-hm)
(subst (list '== dz0ij-ld dz0ij-ldexp))
(dz0i-close!)
(dz0i-qed! 'haar-l2d-cont-dense)
