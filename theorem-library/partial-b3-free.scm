;;; partial-b3-free.scm -- ccr Lemma 8.19 and Corollary 8.22 (PARTIAL-B3, 2026-12-12).
;;; All PROVEN modulo 0.
;;;
;;; MD is a module over any ring; a sequence of n elements of MD is an n x 1 matrix, U . xs is
;;; MATACT(MD, U, xs).
;;;
;;;   generates-matact-iff     8.19, first sentence: xs generates iff U . xs does
;;;   rel-free-matact-iff      8.19, second sentence: xs is free iff U . xs is
;;;   free-generating-action   8.22: the invertible n x n matrices act on the free generating
;;;     sequences of length n (I . xs = xs, P . (Q . xs) = (P Q) . xs, P . xs is again free generating),
;;;     the action is free (P . xs = Q . xs only for P = Q) and transitive.
;;;
;;; The forward halves are the tree's generates-transport and free-transport; the converses apply them to
;;; U . xs and U^-1.
;;;
;;; Helper prefix: pb3f-.  LOAD WINDOW: after theorem-library/la-z2-action (free-generating-action-*).
;;; Library: linear-algebra.

(define (pb3f-done?) (sequent-node-grounded? (proof-state-focus *ps*)))
(define (pb3f-ass!) (if (not (pb3f-done?)) (dk-ass!)))
(define (pb3f-qed! name)
  (if (not (proof-done? *ps*))
      (begin
        (display "\n*** partial-b3-free: ") (display name) (display " did NOT close.  Open goals:\n")
        (for-each (lambda (l) (display "   GOAL: ") (display (expression->string (dk-goal-of l))) (newline))
                  (dk-open-leaves))))
  (qed name)
  (topic! name 'algebra))
(define (pb3f-act p) (list 'MATACT 'md p 'xs))
(define (pb3f-mm a b) (list 'MATMUL '(SCAL md) a b))
(define pb3f-I '(IDENTMAT (SCAL md) n))
(define pb3f-sq '(MAT n n (CARR (SCAL md))))
(define pb3f-row '(MAT 1 n (CARR (SCAL md))))
(define pb3f-col '(MAT n 1 (VEC md)))

;; context IS-MODULE(md), xs, um invertible: land V = um^-1, invertible, with V . (um . xs) = xs; return V
(define pb3f-ex '(FORSOME V (AND (IN V (MAT n n (CARR (SCAL md)))) (AND (= (MATMUL (SCAL md) um V) (IDENTMAT (SCAL md) n)) (= (MATMUL (SCAL md) V um) (IDENTMAT (SCAL md) n))))))
(define (pb3f-setup!)
  (dk-cite! 'module-scalar-ring 'md)
  (dk-cite! 'invertible-mat-is-mat '(SCAL md) 'n 'um)
  (dk-cite! 'mat-rows-in-nn 'n 1 '(VEC md) 'xs)
  (dk-have! pb3f-ex
    (lambda () (mac-h 'IS-INVERTIBLE-MAT '(IS-INVERTIBLE-MAT (SCAL md) n um)) (dk-split-all!) (pb3f-ass!)))
  (let ((v (dk-skolem! pb3f-ex)))
    (dk-cite! 'inverse-is-invertible '(SCAL md) 'n 'um v)
    (dk-have-prop! '(IMPLIES (= n 0) (OR (= n 0) (= 1 0))))
    (dk-cite! 'matact-type 'md 'n 'n 1 'um 'xs)
    (dk-have-prop! '(IMPLIES (= n 0) (OR (= n 0) (AND (= n 0) (= 1 0)))))
    (dk-have-prop! '(IMPLIES (= n 0) (OR (= 1 0) (AND (= n 0) (= n 0)))))
    (let* ((e (dk-cite! 'matact-assoc 'md 'n 'n 'n 1 v 'um 'xs))
          (i (dk-cite! 'matact-identmat 'md 'n 1 'xs)))
      (dk-have! (list '= (list 'MATACT 'md v (pb3f-act 'um)) 'xs)
        (lambda ()
          (subst (list '= (caddr e) (cadr e)))
          (subst (list '= (pb3f-mm v 'um) pb3f-I))
          (pb3f-ass!))))
    v))
(define (pb3f-iff! head thm name)
  (sp (make-wff (list 'FORALL 'md (list 'IMPLIES '(IS-MODULE md)
    (forall-guarded '(n um xs) (list (list 'IN 'xs pb3f-col) '(IS-INVERTIBLE-MAT (SCAL md) n um))
      (list 'IFF (list head 'md 'n 'xs) (list head 'md 'n (pb3f-act 'um))))))))
  (dk-peel!)
  (let* ((v (pb3f-setup!)) (ux (pb3f-act 'um)) (b (list head 'md 'n 'xs)) (a (list head 'md 'n ux)))
    (dk-iff! (lambda (g) (equal? g a))
      (lambda () (dk-cite! thm 'md 'n 'xs 'um) (pb3f-ass!))
      (lambda ()
        (let ((r (dk-cite! thm 'md 'n ux v)))
          (dk-rewrite-h! r (list 'MATACT 'md v ux) 'xs)
          (pb3f-ass!)))))
  (pb3f-qed! name))
(pb3f-iff! 'GENERATES 'generates-transport 'generates-matact-iff)
(pb3f-iff! 'REL-FREE 'free-transport 'rel-free-matact-iff)

;;; ---- 8.22 ----
(define pb3f-fg (lambda (zs) (list 'AND (list 'GENERATES 'md 'n zs) (list 'REL-FREE 'md 'n zs))))
(define (pb3f-all v body) (list 'FORALL v (list 'IMPLIES (list 'IS-INVERTIBLE-MAT '(SCAL md) 'n v) body)))
(sp (make-wff (list 'FORALL 'md (list 'IMPLIES '(IS-MODULE md)
  (forall-guarded '(n xs) (list (list 'IN 'xs pb3f-col) '(GENERATES md n xs) '(REL-FREE md n xs))
    (dk-and (list
      (list '= (pb3f-act pb3f-I) 'xs)
      (pb3f-all 'pm (pb3f-all 'qm (list 'AND (list 'IS-INVERTIBLE-MAT '(SCAL md) 'n (pb3f-mm 'pm 'qm))
                                     (list '= (list 'MATACT 'md 'pm (pb3f-act 'qm)) (pb3f-act (pb3f-mm 'pm 'qm))))))
      (pb3f-all 'pm (pb3f-fg (pb3f-act 'pm)))
      (pb3f-all 'pm (pb3f-all 'qm (list 'IMPLIES (list '= (pb3f-act 'pm) (pb3f-act 'qm)) '(= pm qm))))
      (list 'FORALL 'ys (list 'IMPLIES (list 'IN 'ys pb3f-col) (list 'IMPLIES (pb3f-fg 'ys)
        (list 'FORSOME 'pmx_ (list 'AND (list 'IS-INVERTIBLE-MAT '(SCAL md) 'n 'pmx_) (list '= 'ys (pb3f-act 'pmx_))))))))))))))
(dk-peel!)
(dk-cite! 'module-scalar-ring 'md)
(dk-cite! 'mat-rows-in-nn 'n 1 '(VEC md) 'xs)
(dk-cite! 'matact-identmat 'md 'n 1 'xs)
(dk-conj-close!
  (lambda ()
    (if (not (pb3f-ass!))
        (let ((g (dk-goal)))
          (dk-peel!)
          (cond
            ((dk-contains? g 'pmx_)
             (dk-split-all!)
             (dk-cite! 'free-generating-action-transitive 'md 'n 'xs 'ys)
             (pb3f-ass!))
            ((dk-contains? g 'qm)
             (dk-cite! 'invertible-mat-is-mat '(SCAL md) 'n 'pm)
             (dk-cite! 'invertible-mat-is-mat '(SCAL md) 'n 'qm)
             (if (dk-head-is? (dk-goal) '=)
                 (begin (dk-cite! 'free-generating-action-free 'md 'n 'xs 'pm 'qm) (pb3f-ass!))
                 (begin
                   (dk-cite! 'product-of-invertibles-is-invertible '(SCAL md) 'n 'pm 'qm)
                   (dk-have-prop! '(IMPLIES (= n 0) (OR (= n 0) (AND (= n 0) (= 1 0)))))
                   (dk-have-prop! '(IMPLIES (= n 0) (OR (= 1 0) (AND (= n 0) (= n 0)))))
                   (let ((e (dk-cite! 'matact-assoc 'md 'n 'n 'n 1 'pm 'qm 'xs)))
                     (dk-conj-close! (lambda ()
                       (if (not (pb3f-ass!)) (begin (subst (list '= (caddr e) (cadr e))) (rfl)))))))))
            (#t (dk-cite! 'free-generating-action-closed 'md 'n 'xs 'pm) (dk-split-all!) (dk-conj-close! pb3f-ass!)))))))
(pb3f-qed! 'free-generating-action)
