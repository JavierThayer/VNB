;;; factorial-exists.scm -- there is a class with the two properties that define FACTORIAL:
;;;   w(0) = succ(0)   and   w(succ(k)) = succ(k) * w(k)  for every k in NN.
;;; From dc-on-nn-pred on NN with the one-element step sets {y in NN : y = succ(k) * u}.
;;; FACTORIAL is not used.  The theorem is cited by definition-witness!, before the definition.
;;; Helper prefix: fce-.

(define fce-step
  '(VNB-LAMBDA (LIST k_ u_) (CARTESIAN NN NN) (SEP y_ NN (= y_ (* (succ k_) u_)))))

(sp (make-wff
  '(FORSOME w
     (AND (= (w 0) (succ 0))
          (FORALL k (IMPLIES (IN k NN)
            (= (w (succ k)) (* (succ k) (w k)))))))))
(fact 'nn-zero-in)
(fact 'nn-succ-closed 0)
(fact 'nn-is-set)

(define (fce-prod! a b)                 ; (succ a) * b is in NN, for a, b typed in NN
  (fact 'nn-succ-closed a)
  (dk-have-and! (list 'IN (list 'succ a) 'NN) (list 'IN b 'NN))
  (fact 'nn-mul-closed (list 'succ a) b))

(dk-have!
  (list 'FORALL 'k (list 'IMPLIES '(IN k NN)
    (list 'FORALL 'u (list 'IMPLIES '(IN u NN)
      (list 'FORSOME 'y (list 'AND '(IN y NN) (list 'IN 'y (list fce-step 'k 'u))))))))
  (lambda ()
    (dk-peel!)
    (fce-prod! 'k 'u)
    (dk-lam-b!)
    (witness! '(* (succ k) u)
      (lambda ()
        (dk-conj-close!
          (lambda ()
            (if (dk-asm? (dk-goal))
                (ass)
                (for-each (lambda (l) (dk-focus! l) (if (dk-asm? (dk-goal)) (ass) (rfl)))
                          (dk-opened (lambda () (sep-mi)))))))))))

(define fce-f (dk-skolem! (dk-fact! 'dc-on-nn-pred 'NN '(succ 0) fce-step)))
(define fce-all
  (dk-pick (lambda (f) (and (dk-head-is? f 'FORALL) (dk-contains? f fce-f))) "the step property"))
(witness! fce-f
  (lambda ()
    (dk-conj-close!
      (lambda ()
        (if (dk-asm? (dk-goal))
            (ass)
            (begin
              (dk-peel!)
              (fact 'fun-apply-type-c fce-f 'NN 'NN 'k)
              (let ((h (dk-apply! fce-all 'k)))
                (sep-me (car (dk-landed (lambda () (lam-b-h h)))))
                (dk-split-all!)
                (ass))))))))
(qed 'factorial-exists)
