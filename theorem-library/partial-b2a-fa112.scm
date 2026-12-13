;;; partial-b2a-fa112.scm -- functional-analysis Corollary 1.12 (PARTIAL-B2a, 2026-12-12).
;;; All PROVEN modulo 0.
;;;
;;; The notes (functional-analysis, Corollary 1.12): if sesquilinear forms B and B' satisfy
;;; B(x,x) = B'(x,x) for all x, then B = B'.  Proof as in the notes: by the polarization
;;; identity (Proposition 1.23, ses-polarization) 4 B(x,y) and 4 B'(x,y) are the same
;;; combination of diagonal values, hence equal, and 4 a = 4 b cancels (cc-four-cancel).
;;;
;;;   ses-diagonal-unique   -- the pointwise form: B(x,y) = B'(x,y) for all x, y;
;;;   ses-diagonal-equal    -- B = B' as members of FUN(VEC v x VEC v, CC).
;;;
;;; Setting: the forms of IS-SESQUILINEAR-FORM (structure-library/sip-complex-vocab.scm), on a
;;; complex semi-inner-product space.  Helper prefix: pb2s-.
;;; LOAD WINDOW: after theorem-library/sip-b (ses-polarization, ses-type, cc-four-cancel).
;;; Library: analysis.

(define (pb2s-qed! name)
  (if (proof-done? *ps*)
      (begin (qed name) (topic! name 'analysis))
      (begin
        (display "\n*** partial-b2a-fa112: ") (display name) (display " did NOT close.  Open goals:\n")
        (for-each (lambda (l)
                    (display "   GOAL: ") (display (expression->string (dk-goal-of l))) (newline))
                  (dk-open-leaves))
        (qed name))))

;;; type a vector expression over a complex semi-inner-product space v
(define (pb2s-vt x)
  (let ((want (list 'IN x '(VEC v))))
    (cond ((dk-asm? want) x)
          ((and (pair? x) (equal? (car x) '(VADD v)))
           (pb2s-vt (cadr x)) (pb2s-vt (caddr x))
           (dk-cite! 'module-vadd-type-sip-as-module-csip-as-sip 'v (cadr x) (caddr x)) x)
          ((and (pair? x) (equal? (car x) '(VNEG v)))
           (pb2s-vt (cadr x))
           (dk-cite! 'module-vneg-type-sip-as-module-csip-as-sip 'v (cadr x)) x)
          ((and (pair? x) (equal? (car x) '(CACT v)))
           (pb2s-vt (caddr x))
           (dk-cite! 'csip-cact-type-pt 'v (cadr x) (caddr x)) x)
          (#t (error "pb2s-vt: cannot type" (expression->string x))))))

(define pb2s-iy '((CACT v) +i sy_))
(define pb2s-p '((VADD v) sx_ sy_))
(define pb2s-m '((VADD v) sx_ ((VNEG v) sy_)))
(define pb2s-pi (list '(VADD v) 'sx_ pb2s-iy))
(define pb2s-mi (list '(VADD v) 'sx_ (list '(VNEG v) pb2s-iy)))

(define (pb2s-stmt concl)
  (list 'FORALL 'v (list 'IMPLIES '(IS-COMPLEX-SEMI-INNER-PRODUCT-SPACE v)
    (list 'FORALL 'sqf (list 'IMPLIES '(IS-SESQUILINEAR-FORM v sqf)
      (list 'FORALL 'sqg (list 'IMPLIES '(IS-SESQUILINEAR-FORM v sqg)
        (list 'IMPLIES '(FORALL ux_ (IMPLIES (IN ux_ (VEC v)) (= (sqf ux_ ux_) (sqg ux_ ux_))))
          concl))))))))

;;; ---- Corollary 1.12, pointwise --------------------------------------------------------------
(sp (make-wff (pb2s-stmt '(FORALL sx_ (IMPLIES (IN sx_ (VEC v)) (FORALL sy_ (IMPLIES (IN sy_ (VEC v))
  (= (sqf sx_ sy_) (sqg sx_ sy_)))))))))
(di) (di) (di) (di) (di) (di)
(let ((diag (dk-landed-1 (lambda () (di)))))
  (dk-peel!)
  (fact 'sip-scal-pin-csip-as-sip 'v)
  (fact 'cc-i-in)
  (let* ((e1 (dk-cite! 'ses-polarization 'v 'sqf 'sx_ 'sy_))
         (e2 (dk-cite! 'ses-polarization 'v 'sqg 'sx_ 'sy_))
         (ws (list pb2s-p pb2s-m pb2s-pi pb2s-mi)))
    (for-each pb2s-vt ws)
    (let loop ((ws ws) (f1 e1))
      (if (null? ws)
          (begin
            (dk-have! '(= (* 4 (sqf sx_ sy_)) (* 4 (sqg sx_ sy_)))
              (lambda ()
                (subst (list '= '(* 4 (sqf sx_ sy_)) (caddr f1)))
                (subst (list '= '(* 4 (sqg sx_ sy_)) (caddr e2)))
                (for-each (lambda (w) (dk-cite! 'ses-type 'v 'sqg w w)) ws)
                (if (not (sequent-node-grounded? (proof-state-focus *ps*))) (rfl))))
            (fact 'ses-type 'v 'sqf 'sx_ 'sy_)
            (fact 'ses-type 'v 'sqg 'sx_ 'sy_)
            (fact 'cc-four-cancel '(sqf sx_ sy_) '(sqg sx_ sy_))
            (ass))
          (let ((w (car ws)))
            (dk-apply! diag w)
            (loop (cdr ws) (dk-rewrite-h! f1 (list 'sqf w w) (list 'sqg w w))))))))
(pb2s-qed! 'ses-diagonal-unique)

;;; ---- the typing conjunct of IS-SESQUILINEAR-FORM as a citable theorem ------------------------
(sp (make-wff '(FORALL v (IMPLIES (IS-COMPLEX-SEMI-INNER-PRODUCT-SPACE v)
  (FORALL sqf (IMPLIES (IS-SESQUILINEAR-FORM v sqf) (IN sqf (FUN (CARTESIAN (VEC v) (VEC v)) CC))))))))
(di) (di) (di) (di)
(mac-h 'IS-SESQUILINEAR-FORM '(IS-SESQUILINEAR-FORM v sqf))
(dk-split-all!)
(ass)
(pb2s-qed! 'ses-fun-type)

;;; ---- Corollary 1.12 as stated: B = B' -------------------------------------------------------
(sp (make-wff (pb2s-stmt '(= sqf sqg))))
(di) (di) (di) (di) (di) (di)
(let ((diag (dk-landed-1 (lambda () (di))))
      (cart '(CARTESIAN (VEC v) (VEC v))))
  (dk-cite! 'ses-fun-type 'v 'sqf)
  (dk-cite! 'ses-fun-type 'v 'sqg)
  (begin
    (dk-fun-ext! 'sqf 'sqg cart 'CC #f #f
      (lambda (pv)
        (dk-split-all! (list (dk-cite! 'cartesian-nth pv '(VEC v) '(VEC v))))
        (dk-cite! 'cartesian-pair-eq pv '(VEC v) '(VEC v))
        (let ((a (list 'NTH 1 pv)) (b (list 'NTH 2 pv)))
          (dk-cite! 'ses-diagonal-unique 'v 'sqf 'sqg a b)
          (dk-cite! 'apply-tupling-2 'sqf a b)
          (dk-cite! 'apply-tupling-2 'sqg a b)
          (subst (list '= pv (list 'LIST a b)))
          (subst (list '= (list 'sqf (list 'LIST a b)) (list 'sqf a b)))
          (subst (list '= (list 'sqg (list 'LIST a b)) (list 'sqg a b)))
          (ass))))))
(pb2s-qed! 'ses-diagonal-equal)
