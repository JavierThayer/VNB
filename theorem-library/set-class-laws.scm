;;; set-class-laws -- the membership laws of the classes given by separation (IMAGE, INJECTION, BIJECTION,
;;; MATRIX, INF-SUBSETS), the two ordinal predicates, and [] in TUPLES(A).
;;;
;;; PROVEN 2026-12-16 (FACTS-107).  Each was installed with add-axiom! under a hand-written
;;; `definitional' mark, with no defining command and no proof behind it; the statements are unchanged.
;;; Each is a part of a definition, read off by the commands of law-projection.scm.

(law! 'ord-lt-iff
  '(FORALL alpha (FORALL beta
      (IFF (ORD-LT alpha beta)
           (AND (ORD-LE alpha beta) (NOT (= alpha beta))))))
  (lambda () (fact 'ORD-LT 'alpha 'beta) (ass)))

(law! 'limit-ord-iff
  '(FORALL lambda
      (IFF (LIMIT-ORD lambda)
           (AND (IN lambda ORD)
                (AND (NOT (= lambda 0))
                     (NOT (FORSOME alpha
                             (AND (IN alpha ORD)
                                  (= lambda (succ_ORD alpha)))))))))
  (lambda () (fact 'LIMIT-ORD 'lambda) (ass)))

(law! 'image-membership-iff
  '(FORALL phi (FORALL S (FORALL w
      (IFF (IN w (IMAGE phi S))
           (AND (IN w SET)
                (FORSOME x (AND (IN x S) (= (phi x) w))))))))
  (lambda () (subst (dk-cite! 'image-def 'phi 'S)) (law-sep-iff!)))

(law! 'injection-membership-iff
  '(FORALL X
       (FORALL Y
         (FORALL phi
           (IFF (IN phi (INJECTION X Y))
                (AND (IN phi (FUN X Y))
                     (FORALL a
                       (IMPLIES (IN a X)
                         (FORALL b
                           (IMPLIES (IN b X)
                             (IMPLIES (= (phi a) (phi b)) (= a b)))))))))))
  (lambda () (law-sep! 'INJECTION)))

(law! 'bijection-membership-iff
  '(FORALL X
     (FORALL Y
       (FORALL phi
         (IFF (IN phi (BIJECTION X Y))
              (AND (IN phi (FUN X Y))
                   (AND
                     (FORALL a
                       (IMPLIES (IN a X)
                         (FORALL b
                           (IMPLIES (IN b X)
                             (IMPLIES (= (phi a) (phi b)) (= a b))))))
                     
                     
                     
                     
                     (FORALL w
                       (IMPLIES (IN w Y)
                         (FORSOME z
                           (AND (IN z X) (= (phi z) w)))))))))))
  (lambda () (law-sep! 'BIJECTION)))

(law! 'matrix-membership
  '(FORALL S (FORALL M
     (IFF (IN M (MATRIX S))
          (AND (IN M (TUPLES (TUPLES S)))
               (FORALL i (IMPLIES (AND (IN i NN)
                                       (AND (<= 1 i) (<= i (LENGTH M))))
                 (FORALL j (IMPLIES (AND (IN j NN)
                                         (AND (<= 1 j) (<= j (LENGTH M))))
                   (= (LENGTH (NTH i M)) (LENGTH (NTH j M)))))))))))
  (lambda () (law-sep! 'MATRIX)))

(law! 'inf-subsets-membership
  '(FORALL A
     (FORALL S
       (IFF (IN S (INF-SUBSETS A))
            (AND (IN S SET) (AND (SUBSET S A) (NOT (IN (CARD S) NN)))))))
  (lambda () 
   (mac 'INF-SUBSETS)
   (let* ((g (dk-goal)) (l (cadr g)) (r (caddr g)) (s (cadr l)) (a (cadr (caddr (caddr l)))))
     (dk-cite! 'power-set-membership a s) (dk-cite! 'subset-def s a)
     (dk-have! (list 'IMPLIES l r) (lambda () (di) (sep-me l) (dk-split-all!) (prop)))
     (dk-have! (list 'IMPLIES r l) (lambda () (di) (dk-split-all!) (dk-each-leaf! (lambda () (sep-mi)) (lambda () (prop)))))
     (prop))))

(law! 'empty-in-tuples
  '(FORALL A (IN (LIST) (TUPLES A)))
  (lambda () (ti)))

