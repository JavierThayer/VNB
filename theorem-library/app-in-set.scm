;;; app-in-set.scm -- an application that denotes, denotes a set, for every class f.
;;; f(x) == iota y. [x, y] in f (app-graph), and the entries of a member of a class are sets
;;; (tuple-members-are-sets).  Cited by the theorems that say that a recursion gives sets
;;; (structure-library/meta-syntax, structure-library/meta-core, theorem-library/zorn-proof).

(sp (make-wff '(FORALL f (FORALL x (IMPLIES (= (f x) (f x)) (IN (f x) SET))))))
(dk-peel!)
(let* ((io  (caddr (dk-fact! 'app-graph 'f 'x)))
       (tup (list 'LIST 'x io))
       (two (list 'LENGTH tup)))
    (dk-have! (list '= io io) (lambda () (subst (list '== io '(f x))) (ass)))
    (iota-e io)
    (dk-have! '(IN 2 NN) (lambda () (arith)))
    (dk-have! (list 'AND '(<= 1 2) (list '<= 2 two))
      (lambda () (dk-conj-close! (lambda () (if (dk-contains? (dk-goal) 'LENGTH) (len-r)) (arith)))))
    (dk-cite! 'tuple-members-are-sets tup 'f 2)
    (dk-have! (list 'IN io 'SET)
      (lambda ()
        (dk-have! (list '= io (list 'NTH 2 tup)) (lambda () (let ((nd (proof-state-focus *ps*))) (nth-r) (if (not (sequent-node-grounded? nd)) (rfl)))))
        (subst (list '= io (list 'NTH 2 tup)))
        (ass)))
    (subst (list '== '(f x) io))
    (ass))
(qed 'app-in-set)
