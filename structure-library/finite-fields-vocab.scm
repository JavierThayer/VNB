;;; finite-fields-vocab.scm -- VOCABULARY FOR THE CHAPTER ON FINITE FIELDS (finite-fields.pdf ch. 2), B47, 2026-12-15.
;;; A field is an IS-FIELD-RING (a commutative ring, 0 =/= 1, every non-zero element invertible); a finite field is one
;;; with CARD(CARR(r)) in NN.  Subfields are IS-NF-SUBFIELD(r, s) (ccr4b-vocab), which uses the ring operations only.
;;;   IS-MUL-SUBGROUP(r, t)           t is a set of elements of r, contains 1, is closed under products and inverses
;;;   MUL-GROUP-ON(r, t)              t as a group under the multiplication of r
;;;   ROOTS-OF-UNITY(r, n)            the x in r with x^n = 1
;;;   IS-PRIMITIVE-ROOT-OF-UNITY(r, n, x)   Definition 2.5: x generates the group of n-th roots of unity of r
;;; Load after ccr4b-vocab, group-zpow-vocab.

(def-predicate 'IS-MUL-SUBGROUP '(r t)
  '(AND (IN t SET) (AND (FORALL x_ (IMPLIES (IN x_ t) (IN x_ (CARR r)))) (AND (IN (ONE r) t)
     (AND (FORALL x_ (IMPLIES (IN x_ t) (FORALL y_ (IMPLIES (IN y_ t) (IN ((MUL r) x_ y_) t)))))
          (FORALL x_ (IMPLIES (IN x_ t) (FORSOME y_ (AND (IN y_ t) (= ((MUL r) x_ y_) (ONE r)))))))))))
(notation! 'IS-MUL-SUBGROUP 'kind 'predicate 'arity 2 'english "$2 is a set of elements of $1 that contains 1 and is closed under products and inverses")

(def-functoid 'MUL-GROUP-ON '(r t)
  '(LIST t (VNB-LAMBDA (LIST x_ y_) (CARTESIAN t t) ((MUL r) x_ y_)) (ONE r)
         (VNB-LAMBDA x_ t (CHOICE (SEP y_ t (= ((MUL r) x_ y_) (ONE r)))))))
(notation! 'MUL-GROUP-ON 'kind 'functoid 'arity 2 'english "the group $2 under the multiplication of $1")

(def-functoid 'ROOTS-OF-UNITY '(r n) '(SEP x_ (CARR r) (= (RING-POWER r x_ n) (ONE r))))
(notation! 'ROOTS-OF-UNITY 'kind 'functoid 'arity 2 'english "the set of $2-th roots of unity in $1")

(def-predicate 'IS-PRIMITIVE-ROOT-OF-UNITY '(r n x) '(IS-GENERATOR (MUL-GROUP-ON r (ROOTS-OF-UNITY r n)) x))
(notation! 'IS-PRIMITIVE-ROOT-OF-UNITY 'kind 'predicate 'arity 3 'english "$3 is a primitive $2-th root of unity in $1")
