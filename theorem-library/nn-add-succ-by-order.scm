;;; nn-add-succ-by-order -- succ(n) = n + 1 and a + succ(b) = succ(a + b), from the ordinal axioms.
;;;
;;; PROVEN 2026-12-16 (FACTS-107).  `nn-add-succ' was installed in structure-library/nn-arith.scm
;;; under a `definitional' mark, as the link between + and succ that no axiom gives.  The ordinal
;;; axioms do give it: succ(n) is the immediate successor of n in ORD (ord-succ-above,
;;; ord-succ-immediate, ord-succ-nn), the order of ORD on NN is <= (ord-le-nn-compat), and an integer
;;; is n or -n (zz-generated-by-nn).  So succ(n) <= n+1, since n < n+1; and n+1 <= succ(n), since
;;; succ(n) - n is a natural number other than 0.
;;; `nn-succ-plus-one' (nn-parity-proof.scm) keeps its own proof, from nn-add-succ by induction.

(sp (make-wff '(FORALL n (IMPLIES (IN n NN) (= (succ n) (+ n 1))))))
(let ()
(define (real! t) (dk-have! (list 'IN t 'ZZ) (lambda () (if (dk-asm? (list 'IN t 'NN)) (begin (fact 'nn-subset-zz t) (ass)) (arith))))
  (fact 'zz-subset-qq t) (fact 'qq-subset-rr t))
(define (conj! . fs) (dk-have! (let l ((f fs)) (if (null? (cdr f)) (car f) (list 'AND (car f) (l (cdr f))))) (lambda () (dk-conj-close! dk-ass!))))
(define (le-both! a b) (conj! (list 'IN a 'NN) (list 'IN b 'NN)) (dk-cite! 'ord-le-nn-compat a b))
;; a, b in NN, ORD-LT a b in context: lands succ(a) <= b
(define (next-le! a b)
  (let ((sa (list 'succ a)) (soa (list 'succ_ORD a)))
    (fact 'nn-subset-ord a) (fact 'nn-subset-ord b) (fact 'nn-succ-closed a)
    (conj! (list 'IN a 'ORD) (list 'IN b 'ORD) (list 'ORD-LT a b))
    (dk-cite! 'ord-succ-immediate a b)
    (dk-cite! 'ord-succ-nn a)
    (le-both! sa b)
    (dk-have! (list '<= sa b) (lambda () (mac-rl! sa b)))))
(define (mac-rl! a b)      ; goal a <= b, the compat iff in context: turn it into ORD-LE
  (dk-have! (list 'ORD-LE a b) (lambda () (subst (list '= a (list 'succ_ORD (cadr a)))) (dk-ass!)))
  (prop))
(define (ord-lt! a b) (dk-have! (list 'ORD-LT a b) (lambda () (mac 'ord-lt-iff) (dk-conj-close! dk-ass!))))
(dk-peel!)
(dk-have! '(IN 1 NN) (lambda () (arith)))
(dk-have! '(IN 0 NN) (lambda () (arith)))
(conj! '(IN n NN) '(IN 1 NN)) (dk-cite! 'nn-add-closed 'n 1)
(dk-cite! 'nn-succ-closed 'n)
(real! 'n) (real! '(+ n 1)) (real! '(succ n)) (real! 1) (real! 0)
;; A: succ n <= n + 1
(le-both! 'n '(+ n 1))
(dk-have! '(<= n (+ n 1)) (lambda () (dk-ineq!)))
(dk-have! '(ORD-LE n (+ n 1)) (lambda () (prop)))
(dk-have! '(NOT (= n (+ n 1))) (lambda () (di) (dk-have! '(<= 1 0) (lambda () (dk-ineq! '(= n (+ n 1))))) (dk-have! '(NOT (<= 1 0)) (lambda () (arith))) (ai '(NOT (<= 1 0))) (dk-ass!)))
(ord-lt! 'n '(+ n 1))
(next-le! 'n '(+ n 1))
;; B: n < succ n
(dk-cite! 'nn-subset-ord 'n)
(dk-cite! 'ord-succ-above 'n)
(dk-have! '(ORD-LT n (succ n)) (lambda () (subst '(= (succ n) (succ_ORD n))) (dk-ass!)))
(dk-project! '(AND (ORD-LE n (succ n)) (NOT (= n (succ n)))) (lambda () (mac-h 'ord-lt-iff '(ORD-LT n (succ n)))))
(dk-split! '(AND (ORD-LE n (succ n)) (NOT (= n (succ n)))))
(le-both! 'n '(succ n))
(dk-have! '(<= n (succ n)) (lambda () (prop)))
(dk-have! '(IN (- n) ZZ) (lambda () (fact 'zz-neg-closed 'n) (dk-ass!)))
(conj! '(IN (succ n) ZZ) '(IN (- n) ZZ)) (dk-cite! 'zz-add-closed '(succ n) '(- n))
(let* ((k (dk-skolem! (dk-cite! 'zz-generated-by-nn '(+ (succ n) (- n))) 'TOP))
       (e1 `(= (+ (succ n) (- n)) ,k)) (e2 `(= (+ (succ n) (- n)) (- ,k))))
  (real! k)
  (dk-cite! 'nn-subset-ord k) (dk-cite! 'ord-zero-least k) (le-both! 0 k)
  (dk-have! `(<= 0 ,k) (lambda () (prop)))
  (dk-have! '(<= (+ n 1) (succ n)) (lambda ()
    (dk-each-leaf! (lambda () (ai (list 'OR e1 e2))) (lambda ()
      (if (dk-asm? e1)
        (begin
          (dk-have! `(NOT (= 0 ,k)) (lambda () (di) (dk-have! '(= n (succ n)) (lambda () (dk-ineq! e1 `(= 0 ,k)))) (ai '(NOT (= n (succ n)))) (dk-ass!)))
          (ord-lt! 0 k)
          (next-le! 0 k)
          (dk-have! '(= (succ 0) 1) (lambda () (arith)))
          (real! '(succ 0))
          (dk-ineq! e1 `(<= (succ 0) ,k) '(= (succ 0) 1)))
        (begin
          (dk-have! '(= n (succ n)) (lambda () (dk-ineq! e2 `(<= 0 ,k) '(<= n (succ n)))))
          (ai '(NOT (= n (succ n)))) (dk-ass!))))))))
(dk-ineq! '(<= (+ n 1) (succ n)) '(<= (succ n) (+ n 1)))
(qed 'nn-succ-plus-one-by-order))
(sp (make-wff '(FORALL a (IMPLIES (IN a NN) (FORALL b (IMPLIES (IN b NN) (= (+ a (succ b)) (succ (+ a b)))))))))
(let ()
(dk-peel!)
(dk-have! '(AND (IN a NN) (IN b NN)) (lambda () (dk-conj-close! dk-ass!)))
(dk-cite! 'nn-add-closed 'a 'b)
(dk-cite! 'nn-succ-plus-one-by-order 'b) (dk-cite! 'nn-succ-plus-one-by-order '(+ a b))
(subst '(= (succ b) (+ b 1))) (subst '(= (succ (+ a b)) (+ (+ a b) 1)))
(crs)
(qed 'nn-add-succ))
