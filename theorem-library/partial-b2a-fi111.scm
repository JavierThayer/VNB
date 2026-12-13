;;; partial-b2a-fi111.scm -- fourier-integrals Proposition 1.11 (PARTIAL-B2a, 2026-12-12).
;;; All PROVEN modulo 0.
;;;
;;; The notes (fourier-integrals, s.1.2, Proposition 1.11): for a norm-closed convex C in a Hilbert
;;; space and xi there is a UNIQUE a in C minimising norm(a - xi).  Existence for a nonempty closed
;;; set closed under midpoints is hilbert-closest-point-midpoint (hilbert-projection.scm); this file
;;; adds the uniqueness, by the notes' estimate (2.6) (cips-midpoint-estimate-midpoint): for two
;;; minimisers p, q with minimal value d^2,
;;;     ||p - q||^2 <= 2 ||p - xi||^2 + 2 ||q - xi||^2 - 4 d^2 = 0.
;;;
;;;   hilbert-closest-point-unique-midpoint -- two minimisers over a set closed under midpoints agree;
;;;   hilbert-convex-closest-point-unique   -- the proposition: C convex (IS-CONVEX-SUBSET, real
;;;     coefficients), nonempty, closed: a minimiser exists and every minimiser is it.
;;; norm(a - xi) is minimal exactly when <a - xi | a - xi> is (both sides are the squares), and the
;;; statements are written with <a - xi | a - xi>, as hilbert-closest-point-midpoint is.
;;;
;;; Helper prefix: pb2h-.  LOAD WINDOW: after structure-library/sip-hilbert-vocab (IS-CONVEX-SUBSET); hilbert-projection
;;; (hilbert-closest-point-midpoint, cips-midpoint-estimate-midpoint, cips-eq-of-dist-sq-zero).
;;; Library: analysis (as hilbert-projection).

(define (pb2h-done?) (sequent-node-grounded? (proof-state-focus *ps*)))
(define (pb2h-ass!) (if (not (pb2h-done?)) (dk-ass!)))
(define (pb2h-qed! name)
  (if (not (proof-done? *ps*))
      (begin
        (display "\n*** partial-b2a-fi111: ") (display name) (display " did NOT close.  Open goals:\n")
        (for-each (lambda (l) (display "   GOAL: ") (display (expression->string (dk-goal-of l))) (newline))
                  (dk-open-leaves))))
  (qed name)
  (topic! name 'analysis))

(define (pb2h-sub a b) (list '(VADD v) a (list '(VNEG v) b)))
(define (pb2h-q a) (list '(IP v) a a))
(define (pb2h-qd p) (pb2h-q (pb2h-sub p 'xi)))
(define (pb2h-min p ks)                 ; p minimises <. - xi | . - xi> over ks
  (list 'FORALL 'hdp_ (list 'IMPLIES (list 'IN 'hdp_ ks) (list '<= (pb2h-qd p) (pb2h-qd 'hdp_)))))
(define (pb2h-midclosed ks)
  (list 'FORALL 'hm1_ (list 'IMPLIES (list 'IN 'hm1_ ks) (list 'FORALL 'hm2_ (list 'IMPLIES (list 'IN 'hm2_ ks)
    (list 'IN (list '(ACT v) 1/2 '((VADD v) hm1_ hm2_)) ks))))))
(define (pb2h-vt! e)                    ; land e in VEC v
  (let ((g (list 'IN e '(VEC v))))
    (cond ((dk-asm? g) g)
          ((and (pair? e) (equal? (car e) '(VADD v))) (pb2h-vt! (cadr e)) (pb2h-vt! (caddr e))
           (dk-cite! 'cips-vadd-type 'v (cadr e) (caddr e)) g)
          ((and (pair? e) (equal? (car e) '(VNEG v))) (pb2h-vt! (cadr e))
           (dk-cite! 'cips-vneg-type 'v (cadr e)) g)
          (#t (error "pb2h-vt!: no typing" (expression->string e))))))
(define (pb2h-q-facts! u)
  (pb2h-vt! u)
  (dk-cite! 'cips-ip-self-real 'v u)
  (dk-cite! 'cips-ip-self-nonneg 'v u))

;;; ---- uniqueness over a set closed under midpoints --------------------------------------------
(sp (make-wff (list 'FORALL 'v (list 'FORALL 'kk (list 'FORALL 'xi (list 'FORALL 'hpa_ (list 'FORALL 'hpb_
  (dk-curry (list '(IS-HILBERT-SPACE v) '(SUBSET kk (VEC v)) (pb2h-midclosed 'kk) '(IN xi (VEC v))
                  '(IN hpa_ kk) '(IN hpb_ kk) (pb2h-min 'hpa_ 'kk) (pb2h-min 'hpb_ 'kk))
    '(= hpa_ hpb_)))))))))
(dk-peel!)
(dk-cite! 'hilbert-space-is-cips 'v)
(let* ((ma (dk-pick (lambda (f) (alpha-equiv? f (pb2h-min 'hpa_ 'kk))) "a minimal"))
       (mb (dk-pick (lambda (f) (alpha-equiv? f (pb2h-min 'hpb_ 'kk))) "b minimal"))
       (d12 (pb2h-q (pb2h-sub 'hpa_ 'hpb_)))
       (da (pb2h-qd 'hpa_)) (db (pb2h-qd 'hpb_)))
  (dk-cite! 'subset-mem-fwd 'kk '(VEC v) 'hpa_)
  (dk-cite! 'subset-mem-fwd 'kk '(VEC v) 'hpb_)
  (for-each pb2h-q-facts! (list (pb2h-sub 'hpa_ 'hpb_) (pb2h-sub 'hpa_ 'xi) (pb2h-sub 'hpb_ 'xi)))
  (let* ((est (dk-cite! 'cips-midpoint-estimate-midpoint 'v 'kk 'xi da 'hpa_ 'hpb_))
         (le (dk-apply! mb 'hpa_)))
  (dk-have! (list '= d12 0)
    (lambda ()
      (dk-have! (list '<= d12 0)
        (lambda () (dk-ineq! (list 'IN d12 'RR) (list 'IN da 'RR) (list 'IN db 'RR) est le)))
      (dk-have! '(IN 0 RR) (lambda () (arith)))
      (dk-have! (list 'AND (list 'IN d12 'RR) '(IN 0 RR)) (lambda () (dk-conj-close! pb2h-ass!)))
      (dk-have! (list 'AND (list '<= d12 0) (list '<= 0 d12)) (lambda () (dk-conj-close! pb2h-ass!)))
      (dk-cite! 'rr-leq-antisymmetric d12 0)
      (pb2h-ass!))))
  (dk-cite! 'cips-eq-of-dist-sq-zero 'v 'hpa_ 'hpb_)
  (pb2h-ass!))
(pb2h-qed! 'hilbert-closest-point-unique-midpoint)

;;; ---- the proposition: closed convex sets ------------------------------------------------------
(sp (make-wff (list 'FORALL 'v (list 'FORALL 'cs (list 'FORALL 'xi
  (dk-curry (list '(IS-HILBERT-SPACE v) '(IS-CONVEX-SUBSET v cs) '(FORSOME hke_ (IN hke_ cs))
                  '(IS-CLOSED (IP-METRIC-SPACE v) cs) '(IN xi (VEC v)))
    (list 'FORSOME 'hpa_ (list 'AND '(IN hpa_ cs)
      (list 'AND (pb2h-min 'hpa_ 'cs)
        (list 'FORALL 'hpb_ (list 'IMPLIES '(IN hpb_ cs) (list 'IMPLIES (pb2h-min 'hpb_ 'cs) '(= hpb_ hpa_)))))))))))))
(dk-peel!)
(dk-cite! 'hilbert-space-is-cips 'v)
(let ((cv (dk-cite! 'IS-CONVEX-SUBSET 'v 'cs)))
  (dk-have! (caddr cv) (lambda () (mac-h 'IS-CONVEX-SUBSET '(IS-CONVEX-SUBSET v cs)) (pb2h-ass!)))
  (dk-split-all! (list (caddr cv))))
(let ((cl (dk-pick (lambda (f) (and (dk-head-is? f 'FORALL) (dk-contains? f 'sxt_))) "convexity")))
  (dk-have! (pb2h-midclosed 'cs)
    (lambda ()
      (let* ((xs (map cadr (filter (lambda (f) (and (dk-head-is? f 'IN) (symbol? (cadr f)))) (dk-peel!))))
             (m1 (car xs)) (m2 (cadr xs)))
        (dk-cite! 'subset-mem-fwd 'cs '(VEC v) m1)
        (dk-cite! 'subset-mem-fwd 'cs '(VEC v) m2)
        (dk-have! '(IN 1/2 RR) (lambda () (arith)))
        (dk-have! '(<= 0 1/2) (lambda () (arith)))
        (dk-have! '(<= 1/2 1) (lambda () (arith)))
        (dk-have! '(= (- 1 1/2) 1/2) (lambda () (arith)))
        (let* ((h0 (dk-apply! cl m1 m2 1/2))
               (h1 (dk-rewrite-h! h0 '(- 1 1/2) 1/2)))
          (dk-cite! 'cips-scal-carrier 'v)
          (dk-have! '(IN 1/2 CC) (lambda () (arith)))
          (dk-rewrite-h! '(IN 1/2 CC) 'CC '(CARR (SCAL v)))
          (let ((de (dk-cite! 'module-act-distrib-vec-complex-inner-product-space-as-module 'v 1/2 m1 m2)))
            (subst de)
            (pb2h-ass!)))))))
(let* ((ex (dk-cite! 'hilbert-closest-point-midpoint 'v 'cs 'xi))
       (a (dk-skolem! ex)))
  (dk-split-all!)
  (ew a)
  (dk-conj-close!
    (lambda ()
      (cond ((pb2h-done?) #t)
            ((dk-asm? (dk-goal)) (pb2h-ass!))
            ((dk-head-is? (dk-goal) 'FORALL)
             (let* ((pl (dk-peel!))
                    (b (cadr (car (filter (lambda (f) (and (dk-head-is? f 'IN) (symbol? (cadr f)))) pl)))))
               (dk-cite! 'hilbert-closest-point-unique-midpoint 'v 'cs 'xi b a)
               (pb2h-ass!)))
            (#t (pb2h-ass!))))))
(pb2h-qed! 'hilbert-convex-closest-point-unique)
