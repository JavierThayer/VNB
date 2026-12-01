;;; unitary-op-laws.scm -- the four basic laws of a unitary operator u : v -> w (IS-UNITARY-OP of
;;; structure-library/ba-unitary-equiv-vocab.scm): linear, preserves inner products, onto, and maps VEC v into VEC w.
;;; MOVED (cut, not copied) from theorem-library/cg-rep.scm by WIRE-1130, 2026-11-30, so that operator-algebras
;;; files may cite them (CL2-DIRECT-REPORT.md finding 2).  The proofs are cg-rep's text unchanged; the cgr- helpers
;;; they use are copied from the head of cg-rep.scm (this file loads in its own environment).
;;; Library: operator-algebras.  Nothing asserted.

(define (cgr-open?) (not (sequent-node-grounded? (proof-state-focus *ps*))))
(define (cgr-done! name)
  (if (not (proof-done? *ps*))
      (begin
        (display ";; cgr: OPEN LEAVES before qed ") (display name) (newline)
        (for-each (lambda (l)
                    (display ";;   GOAL ") (display (expression->string (dk-goal-of l))) (newline)
                    (for-each (lambda (a) (display ";;     | ") (display (expression->string a)) (newline))
                              (list-head (dk-asms-of l) (min 16 (length (dk-asms-of l))))))
                  (dk-open-leaves))))
  (qed name)
  (topic! name 'analysis))
(define (cgr-show! tag)
  (display "\n--- CGR ") (display tag) (display " GOAL: ") (display (expression->string (dk-goal))) (newline)
  (for-each (lambda (a) (display "      asm: ") (display (expression->string a)) (newline)) (dk-asms)))
(define (cgr-close!)
  (cond ((not (cgr-open?)) #t)
        ((dk-asm? (dk-goal)) (ass))
        ((dk-head-is? (dk-goal) '==) (qrfl))
        ((and (dk-head-is? (dk-goal) '=) (equal? (cadr (dk-goal)) (caddr (dk-goal)))) (rfl))
        (#t (cgr-show! "close failed") (error "cgr-close!: cannot close" (expression->string (dk-goal))))))
(define (cgr-ass!) (if (cgr-open?) (cgr-close!)))
(define (cgr-st vars hyps body) (make-wff (forall-guarded vars hyps body)))
(define (cgr-iff-r! iff) (dk-meta-iff-r! iff) (caddr iff))
(define (cgr-eqn e) (list '= (cadr e) (caddr e)))
(define (cgr-has-redex? e)
  (cond ((and (pair? e) (pair? (car e)) (eq? (caar e) 'VNB-LAMBDA)) #t)
        ((pair? e) (let loop ((l e)) (and (pair? l) (or (cgr-has-redex? (car l)) (loop (cdr l))))))
        (#t #f)))
(define (cgr-beta!) (if (cgr-has-redex? (dk-goal)) (dk-lam-b!)))

;;; the conjuncts of IS-UNITARY-OP(v, w, u) in context
(define (cgr-unitary-parts! v w u)
  (dk-split-all! (list (cgr-iff-r! (dk-cite! 'is-unitary-op v w u)))))

;;; ---- the three conjuncts of IS-UNITARY-OP, as citable facts ----
(sp (cgr-st '(v w u_) '((IS-UNITARY-OP v w u_)) '(IS-LINEAR-OP v w u_)))
(dk-peel!) (cgr-unitary-parts! 'v 'w 'u_) (cgr-close!)
(cgr-done! 'unitary-op-linear)

(sp (cgr-st '(v w u_ x_ y_) '((IS-UNITARY-OP v w u_) (IN x_ (VEC v)) (IN y_ (VEC v)))
      '(= ((IP w) (u_ x_) (u_ y_)) ((IP v) x_ y_))))
(dk-peel!) (cgr-unitary-parts! 'v 'w 'u_)
(let ((h (find-first (lambda (f) (and (dk-head-is? f 'FORALL) (dk-contains? f '(IP w)))) (dk-asms))))
  (dk-apply! h 'x_ 'y_))
(cgr-close!)
(cgr-done! 'unitary-op-ip)

(sp (cgr-st '(v w u_ z_) '((IS-UNITARY-OP v w u_) (IN z_ (VEC w)))
      '(FORSOME cgrx_ (AND (IN cgrx_ (VEC v)) (= (u_ cgrx_) z_)))))
(dk-peel!) (cgr-unitary-parts! 'v 'w 'u_)
(let ((h (find-first (lambda (f) (and (dk-head-is? f 'FORALL) (dk-contains? f 'FORSOME))) (dk-asms))))
  (dk-apply! h 'z_))
(cgr-close!)
(cgr-done! 'unitary-op-onto)

(sp (cgr-st '(v w u_ x_) '((IS-UNITARY-OP v w u_) (IN x_ (VEC v)))
      '(IN (u_ x_) (VEC w))))
(dk-peel!)
(dk-cite! 'unitary-op-linear 'v 'w 'u_)
(dk-split-all! (list (cgr-iff-r! (dk-cite! 'is-linear-op 'v 'w 'u_))))
(dk-cite! 'fun-apply-type-c 'u_ '(VEC v) '(VEC w) 'x_)
(cgr-close!)
(cgr-done! 'unitary-op-type)
