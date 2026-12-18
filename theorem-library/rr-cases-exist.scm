;;; rr-cases-exist -- functions on RR with the properties that define |x|, max(x, y), min(x, y).
;;;
;;; PROVEN 2026-12-16 (FACTS-107).  rr-abs-def, rr-max-def and rr-min-def (number-systems.scm) say
;;; what the three symbols do on RR and nothing more; these theorems show that something does it.

(define (rce-value! lhs iff p?)        ; (== lhs (IF p a b)) in the context: the branch
  (subst (list '== lhs iff))
  (dk-each-leaf! (lambda () (if p? (if-true iff) (if-false iff))) dk-ass!))

(let ((l '(VNB-LAMBDA u RR (IF (<= 0 u) u (- u)))) (i '(IF (<= 0 x) x (- x))))
  (sp (make-wff '(FORSOME f (FORALL x (IMPLIES (IN x RR)
       (AND (IMPLIES (<= 0 x) (= (f x) x))
            (IMPLIES (NOT (<= 0 x)) (= (f x) (- x)))))))))
  (ew l) (dk-peel!)
  (fact 'rr-neg-closed 'x)
  (dk-have! (list '== (list l 'x) i) (lambda () (dk-lam-b!) (qrfl)))
  (dk-each-leaf! (lambda () (di)) (lambda () (di) (rce-value! (list l 'x) i (dk-asm? '(<= 0 x)))))
  (qed 'rr-abs-exists))

(for-each
  (lambda (name p)
    (let ((l `(VNB-LAMBDA (LIST x y) (CARTESIAN RR RR) (IF ,p x y))) (i `(IF ,p x y)))
      (sp (make-wff `(FORSOME f (FORALL x (IMPLIES (IN x RR) (FORALL y (IMPLIES (IN y RR)
           (AND (IMPLIES ,p (= (f x y) x))
                (IMPLIES (NOT ,p) (= (f x y) y))))))))))
      (ew l) (dk-peel!)
      (dk-have! (list '== (list l 'x 'y) i) (lambda () (dk-lam-b!) (qrfl)))
      (dk-each-leaf! (lambda () (di)) (lambda () (di) (rce-value! (list l 'x 'y) i (dk-asm? p))))
      (qed name)))
  '(rr-max-exists rr-min-exists)
  '((<= y x) (<= x y)))
