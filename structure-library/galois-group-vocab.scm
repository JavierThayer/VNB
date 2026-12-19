;;; galois-group-vocab.scm -- VOCABULARY FOR AUTOMORPHISMS OF FINITE FIELDS (finite-fields.pdf ch. 2, 2.16 to 2.22), B47c, 2026-12-15.
;;;   GALOIS-AUTS(e, s)     the ring automorphisms of e that fix every element of s (Definition 2.17, s a subfield)
;;;   GALOIS-GROUP(e, s)    these automorphisms as a group: composition, the identity map, the inverse bijection
;;;   RING-AUT-GROUP(e)     the group of all ring automorphisms of e: GALOIS-GROUP(e, EMPTY-SET)
;;; Load after la-z6-vocab.

(def-functoid 'GALOIS-AUTS '(e s)
  '(SEP f_ (FUN (CARR e) (CARR e)) (AND (IS-ISO-RING e e f_) (FORALL x_ (IMPLIES (IN x_ s) (= (f_ x_) x_))))))
(notation! 'GALOIS-AUTS 'kind 'functoid 'arity 2 'english "the set of automorphisms of $1 that fix every element of $2")

(def-functoid 'GALOIS-GROUP '(e s)
  '(LIST (GALOIS-AUTS e s)
         (VNB-LAMBDA (LIST f_ g_) (CARTESIAN (GALOIS-AUTS e s) (GALOIS-AUTS e s)) (VNB-LAMBDA x_ (CARR e) (f_ (g_ x_))))
         (VNB-LAMBDA x_ (CARR e) x_)
         (VNB-LAMBDA f_ (GALOIS-AUTS e s) (INVERSE-BIJ f_ (CARR e) (CARR e)))))
(notation! 'GALOIS-GROUP 'kind 'functoid 'arity 2 'english "the group of automorphisms of $1 that fix every element of $2")

(def-functoid 'RING-AUT-GROUP '(e) '(GALOIS-GROUP e EMPTY-SET))
(notation! 'RING-AUT-GROUP 'kind 'functoid 'arity 1 'english "the group of automorphisms of $1")
