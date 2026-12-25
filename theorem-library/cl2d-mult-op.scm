;;; cl2d-mult-op.scm -- the representative law of the direct complex L^2 and the multiplication operator on it:
;;;   cl2d-choice-rep      for z in CL2D-HILBERT(om, cA, mu): CHOICE z is in CL2D-SET and z is its class;
;;;   cl2d-mult-op-unfold  the defining equation of CL2D-MULT-OP(om, ca, rho, h), [f] |-> [h f] through the
;;;                        representative CHOICE z (structure-library/cl2-direct-vocab.scm).
;;; MOVED (cut, not copied) by agent E0 (bundle D-0 of Operadores 10.2), 2026-12-23, out of library compact-groups:
;;; cl2d-choice-rep from theorem-library/uconj.scm, cl2d-mult-op-unfold from theorem-library/sc2m-scales.scm.
;;; Names, statements and proofs unchanged; helpers copied and renamed dz0g- (uconj), dz0h- (sc2m-scales).
;;; Library: operator-algebras.  Load window: after theorem-library/cl2-direct (the CL2D laws it cites) and
;;; structure-library/cl2-direct-vocab (CL2D-MULT-OP); before theorem-library/uconj (the first citer).
;;; Nothing asserted.

;;; ---------------------------------------------------------------------------------------------
;;; helpers copied from theorem-library/uconj.scm (no proof step); renamed ucj- -> dz0g-

(define (dz0g-open?) (and *ps* (not (proof-done? *ps*)) (not (sequent-node-grounded? (proof-state-focus *ps*)))))
(define (dz0g-show! tag)
  (display "\n--- UCJ ") (display tag) (display " GOAL: ") (display (expression->string (dk-goal))) (newline)
  (for-each (lambda (a) (display "      asm: ") (display (expression->string a)) (newline))
            (list-head (dk-asms) (min 30 (length (dk-asms))))))
(define (dz0g-done! name)
  (if (not (proof-done? *ps*))
      (begin
        (display ";; ucj: OPEN LEAVES before qed ") (display name) (newline)
        (for-each (lambda (l)
                    (display ";;   GOAL ") (display (expression->string (dk-goal-of l))) (newline)
                    (for-each (lambda (a) (display ";;     | ") (display (expression->string a)) (newline))
                              (list-head (dk-asms-of l) (min 24 (length (dk-asms-of l))))))
                  (dk-open-leaves))))
  (qed name)
  (topic! name 'analysis))
(define (dz0g-close!)
  (cond ((not (dz0g-open?)) #t)
        ((dk-asm? (dk-goal)) (ass))
        ((dk-head-is? (dk-goal) '==) (qrfl))
        ((and (dk-head-is? (dk-goal) '=) (equal? (cadr (dk-goal)) (caddr (dk-goal)))) (rfl))
        ((and (dk-head-is? (dk-goal) '=) (dk-asm? (list '= (caddr (dk-goal)) (cadr (dk-goal)))))
         (dk-cite! 'eq-sym (caddr (dk-goal)) (cadr (dk-goal))) (ass))
        (#t (dz0g-show! "close failed") (error "ucj-close!: cannot close" (expression->string (dk-goal))))))
(define (dz0g-ass!) (if (dz0g-open?) (dz0g-close!)))
(define (dz0g-st vars hyps body) (make-wff (forall-guarded vars hyps body)))
(define dz0g-d '(CL2D-HILBERT om cA mu))
(define dz0g-s '(CL2D-SET om cA mu))
(define dz0g-m '(CL2D-MODULE om cA mu))
(define dz0g-f '(CL2D-FORM om cA mu))
(define dz0g-nl (list 'FORM-NULL dz0g-m dz0g-f))
(define dz0g-qs (list 'QMOD-SETOID dz0g-m dz0g-nl))
(define (dz0g-dcl f) (list 'CL2D-CLASS 'om 'cA 'mu f))
(define (dz0g-dbase!)
  (if (not (dk-asm? (list 'IS-SETOID dz0g-qs)))
      (begin
        (dk-cite! 'cl2d-module-is-module 'om 'cA 'mu)
        (dk-cite! 'cl2d-module-scal 'om 'cA 'mu)
        (dk-cite! 'cl2d-form-psd 'om 'cA 'mu)
        (dk-cite! 'form-null-submodule dz0g-m dz0g-f)
        (dk-cite! 'qmod-setoid-is-setoid dz0g-m dz0g-nl)
        (dk-cite! 'cl2d-hilbert-vec 'om 'cA 'mu)
        (dk-cite! 'cl2d-module-vec 'om 'cA 'mu)
        (dk-cite! 'qmod-setoid-pts dz0g-m dz0g-nl))))

;;; ---------------------------------------------------------------------------------------------
;;; moved from theorem-library/uconj.scm (cut, proof text unchanged)

;;; (D1) the CHOICE of a class is a representative of it
(sp (dz0g-st '(om cA mu z) (list '(IS-MEASURE om cA mu) (list 'IN 'z (list 'VEC dz0g-d)))
      (list 'AND (list 'IN '(CHOICE z) dz0g-s) (list '= (dz0g-dcl '(CHOICE z)) 'z))))
(dk-peel!) (dz0g-dbase!)
(let* ((ex (dk-cite! 'cl2d-rep 'om 'cA 'mu 'z)) (w0 (dk-skolem! ex)))
  (dk-cite! 'cl2d-class-unfold 'om 'cA 'mu w0)
  (dk-have! (list 'IN w0 (list 'PTS dz0g-qs))
    (lambda () (subst (list '= (list 'PTS dz0g-qs) (list 'VEC dz0g-m))) (subst (list '= (list 'VEC dz0g-m) dz0g-s)) (dz0g-ass!)))
  (dk-cite! 'class-self dz0g-qs w0)
  (dk-have! '(FORSOME ucjx_ (IN ucjx_ z))
    (lambda ()
      (ew w0)
      (subst (list '= 'z (dz0g-dcl w0)))
      (subst (list '= (dz0g-dcl w0) (list 'CLASS dz0g-qs w0)))
      (dz0g-ass!)))
  (dk-cite! 'choice-axiom 'z)
  (dk-have! (list 'IN 'z (list 'QUOTIENT dz0g-qs))
    (lambda () (subst (list '= (list 'QUOTIENT dz0g-qs) (list 'VEC dz0g-d))) (dz0g-ass!)))
  (dk-split! (dk-cite! 'class-of-member dz0g-qs 'z '(CHOICE z)))
  (dk-cite! 'cl2d-class-unfold 'om 'cA 'mu '(CHOICE z))
  (dk-conj-close!
    (lambda ()
      (cond ((dk-head-is? (dk-goal) 'IN)
             (subst (list '= dz0g-s (list 'VEC dz0g-m)))
             (subst (list '= (list 'VEC dz0g-m) (list 'PTS dz0g-qs)))
             (dz0g-ass!))
            (#t (subst (list '= (dz0g-dcl '(CHOICE z)) (list 'CLASS dz0g-qs '(CHOICE z)))) (dz0g-ass!))))))
(dz0g-ass!)
(dz0g-done! 'cl2d-choice-rep)

;;; ---------------------------------------------------------------------------------------------
;;; helpers copied from theorem-library/sc2m-scales.scm (no proof step); renamed s2m- -> dz0h-


;;; ---------------------------------------------------------------------------------------------
;;; moved from theorem-library/sc2m-scales.scm (cut, proof text unchanged)

(sp (make-wff '(FORALL om (FORALL ca (FORALL rho (FORALL h (== (CL2D-MULT-OP om ca rho h)
    (VNB-LAMBDA s2z_ (VEC (CL2D-HILBERT om ca rho)) (CL2D-CLASS om ca rho (VNB-LAMBDA s2x_ om (* (h s2x_) ((CHOICE s2z_) s2x_))))))))))))
(di) (mac 'CL2D-MULT-OP) (qrfl)
(qed 'cl2d-mult-op-unfold) (topic! 'cl2d-mult-op-unfold 'analysis)
