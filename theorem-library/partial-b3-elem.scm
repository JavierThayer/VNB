;;; partial-b3-elem.scm -- ccr Proposition 8.5 and Corollary 8.6 (PARTIAL-B3, 2026-12-12).
;;; All PROVEN modulo 0.
;;;
;;;   elem-column-operations  8.5 (a)-(c): for an m x n matrix A and k /= l, A F_kl is A with the
;;;     columns k and l interchanged, A G_kl(r) is A with r times column k added to column l, and
;;;     A H_k(r) is A with column k multiplied by r -- entry by entry, over any ring (the notes: a field).
;;;   elem-inverses-over-field  8.6: over a field, F_kl^-1 = F_lk, G_kl(r)^-1 = G_kl(-r) and, for r /= 0,
;;;     H_k(r)^-1 = H_k(r^-1); each is a two-sided inverse and the three matrices are invertible.
;;;     A field here is IS-FIELD-RING (no inverse operation in the structure): r^-1 is any s with r s = 1,
;;;     and such an s is asserted to exist.
;;;
;;; Helper prefix: pb3e-.  LOAD WINDOW: after theorem-library/la-elem-gen (elem-f/g/h-inverse,
;;; elem-f/g-invertible, matmul-assoc).  Library: linear-algebra.

(define (pb3e-done?) (sequent-node-grounded? (proof-state-focus *ps*)))
(define (pb3e-ass!) (if (not (pb3e-done?)) (dk-ass!)))
(define (pb3e-qed! name)
  (if (not (proof-done? *ps*))
      (begin
        (display "\n*** partial-b3-elem: ") (display name) (display " did NOT close.  Open goals:\n")
        (for-each (lambda (l) (display "   GOAL: ") (display (expression->string (dk-goal-of l))) (newline))
                  (dk-open-leaves))))
  (qed name)
  (topic! name 'algebra))
(define (pb3e-ent m i c) (list 'ENTRY m i c))
(define (pb3e-mm a b) (list 'MATMUL 'R a b))
(define pb3e-I '(IDENTMAT R n))

;;; ---- 8.5 ----
(define (pb3e-ptwise rhs e)
  (list 'FORALL 'i (list 'IMPLIES '(IN i (INTERVAL 1 m)) (list 'FORALL 'c (list 'IMPLIES '(IN c (INTERVAL 1 n))
    (list '= (pb3e-ent (pb3e-mm 'A e) 'i 'c) rhs))))))
(define pb3e-85f (pb3e-ptwise '(IF (= c k) (ENTRY A i l) (IF (= c l) (ENTRY A i k) (ENTRY A i c))) '(ELEM-F R n k l)))
(define pb3e-85g (pb3e-ptwise '(IF (= c l) ((ADD R) (ENTRY A i l) ((MUL R) (ENTRY A i k) r1)) (ENTRY A i c)) '(ELEM-G R n r1 k l)))
(define pb3e-85h (pb3e-ptwise '(IF (= c k) ((MUL R) (ENTRY A i k) r1) (ENTRY A i c)) '(ELEM-H R n r1 k)))
(sp (make-wff
  (list 'FORALL 'R (list 'IMPLIES '(IS-RING R)
    (forall-guarded '(m n A k l)
      '((IN A (MAT m n (CARR R))) (IN k (INTERVAL 1 n)) (IN l (INTERVAL 1 n)) (NOT (= k l)))
      (list 'AND pb3e-85f
        (list 'FORALL 'r1 (list 'IMPLIES '(IN r1 (CARR R)) (list 'AND pb3e-85g pb3e-85h)))))))))
(dk-peel!)
(dk-cite! 'elem-f-action 'R 'm 'n 'A 'k 'l)
(dk-conj-close! (lambda ()
  (if (not (pb3e-ass!))
      (begin
        (dk-peel!)
        (dk-cite! 'elem-g-action 'R 'm 'n 'A 'r1 'k 'l)
        (dk-cite! 'elem-h-action 'R 'm 'n 'A 'r1 'k)
        (dk-conj-close! pb3e-ass!)))))
(pb3e-qed! 'elem-column-operations)

;;; ---- 8.6 ----
(define (pb3e-two a b) (list 'AND (list '= (pb3e-mm a b) pb3e-I) (list '= (pb3e-mm b a) pb3e-I)))
(define (pb3e-inv e) (list 'IS-INVERTIBLE-MAT 'R 'n e))
(sp (make-wff
  (list 'FORALL 'R (list 'IMPLIES '(IS-FIELD-RING R)
    (forall-guarded '(n k l)
      '((IN n NN) (IN k (INTERVAL 1 n)) (IN l (INTERVAL 1 n)) (NOT (= k l)))
      (dk-and (list (pb3e-inv '(ELEM-F R n k l))
              (pb3e-two '(ELEM-F R n k l) '(ELEM-F R n l k))
              (list 'FORALL 'r1 (list 'IMPLIES '(IN r1 (CARR R))
                (dk-and (list (pb3e-inv '(ELEM-G R n r1 k l))
                        (pb3e-two '(ELEM-G R n r1 k l) '(ELEM-G R n ((NEG R) r1) k l))))))
              (list 'FORALL 'r1 (list 'IMPLIES '(IN r1 (CARR R)) (list 'IMPLIES '(NOT (= r1 (ZERO R)))
                (dk-and (list (pb3e-inv '(ELEM-H R n r1 k))
                        '(FORSOME fis_ (AND (IN fis_ (CARR R)) (= ((MUL R) r1 fis_) (ONE R))))
                        (list 'FORALL 's1 (list 'IMPLIES '(IN s1 (CARR R)) (list 'IMPLIES '(= ((MUL R) r1 s1) (ONE R))
                          (pb3e-two '(ELEM-H R n r1 k) '(ELEM-H R n s1 k)))))))))))))))))
(dk-peel!)
(dk-cite! 'field-ring-is-integral-domain 'R)
(dk-cite! 'integral-domain-is-commutative-ring 'R)
(dk-cite! 'commutative-ring-is-ring 'R)
(dk-have! '(NOT (= l k)) (lambda () (di) (dk-have! '(= k l) (lambda () (subst '(= l k)) (rfl))) (ai '(NOT (= k l)))))
(dk-cite! 'elem-f-inverse 'R 'n 'k 'l)
(dk-cite! 'elem-f-inverse 'R 'n 'l 'k)
(dk-cite! 'elem-f-invertible 'R 'n 'k 'l)
(dk-have! (caddr (caddr (caddr (dk-goal))))
  (lambda ()
    (dk-peel!)
    (dk-have! '(FORSOME fis_ (AND (IN fis_ (CARR R)) (= ((MUL R) r1 fis_) (ONE R))))
      (lambda () (dk-cite! 'ladet-field-inverse 'R 'r1) (pb3e-ass!)))
    (dk-have! (list 'FORALL 's1 (list 'IMPLIES '(IN s1 (CARR R)) (list 'IMPLIES '(= ((MUL R) r1 s1) (ONE R))
                          (pb3e-two '(ELEM-H R n r1 k) '(ELEM-H R n s1 k)))))
      (lambda ()
        (dk-peel!)
        (dk-cite! 'elem-h-inverse 'R 'n 'r1 's1 'k)
        (dk-have! '(= ((MUL R) s1 r1) (ONE R))
          (lambda () (dk-have! '(= ((MUL R) s1 r1) ((MUL R) r1 s1)) (lambda () (crs)))
                     (subst '(= ((MUL R) s1 r1) ((MUL R) r1 s1))) (pb3e-ass!)))
        (dk-cite! 'elem-h-inverse 'R 'n 's1 'r1 'k)
        (dk-conj-close! pb3e-ass!)))
    (dk-conj-close!
      (lambda ()
        (if (not (pb3e-ass!))
            (let ((s (dk-skolem! '(FORSOME fis_ (AND (IN fis_ (CARR R)) (= ((MUL R) r1 fis_) (ONE R)))))))
              (dk-cite! 'elem-h-type 'R 'n 'r1 'k)
              (dk-cite! 'elem-h-type 'R 'n s 'k)
              (dk-apply! (list 'FORALL 's1 (list 'IMPLIES '(IN s1 (CARR R)) (list 'IMPLIES '(= ((MUL R) r1 s1) (ONE R))
                          (pb3e-two '(ELEM-H R n r1 k) '(ELEM-H R n s1 k))))) s)
              (dk-split-all!)
              (mac 'IS-INVERTIBLE-MAT)
              (dk-conj-close! (lambda ()
                (if (not (pb3e-ass!))
                    (begin (ew (list 'ELEM-H 'R 'n s 'k)) (dk-conj-close! pb3e-ass!)))))))))))
(dk-conj-close! (lambda ()
  (if (not (pb3e-ass!))
      (begin
        (dk-peel!)
        (dk-cite! 'ring-neg-in-carr 'R 'r1)
        (dk-cite! 'elem-g-invertible 'R 'n 'r1 'k 'l)
        (dk-cite! 'elem-g-inverse 'R 'n 'r1 'k 'l)
        (let ((e (dk-cite! 'elem-g-inverse 'R 'n '((NEG R) r1) 'k 'l))
              (nn '(= ((NEG R) ((NEG R) r1)) r1)))
          (dk-have! nn (lambda () (crs)))
          (dk-rewrite-h! e '((NEG R) ((NEG R) r1)) 'r1))
        (dk-conj-close! pb3e-ass!)))))
(pb3e-qed! 'elem-inverses-over-field)
