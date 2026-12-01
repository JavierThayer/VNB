;;; padded-onb-vocab.scm -- GENERATING FAMILIES and PADDED ORTHONORMAL BASES of a Hilbert space, the
;;; support of a family, and the canonical TENSOR PRODUCT of two padded orthonormal bases.
;;; Agent CHART, 2026-11-29 (scratchpad/triage/CHART.md).  DEFINITIONS ONLY: no proof, no support, no axiom.
;;; Destination: structure-library/padded-onb-vocab.scm.  Library: analysis.
;;; Load window: after structure-library/hilbert-onb-vocab (IS-ORTHONORMAL-BASIS), structure-library/
;;; l2-families-vocab (L2-CIPS), complex-inner-product (IP, VEC, VZERO, ACT), closure.
;;;
;;; The design (2026-11-29): a family f : ix -> VEC(v) GENERATES v when the closed linear span of its
;;; values is v; it is an orthonormal basis PADDED WITH ZEROS when its non-zero values form an orthonormal
;;; basis of v (distinct indices with non-zero values give orthogonal unit vectors, and a vector orthogonal
;;; to every value is 0).  An orthonormal basis proper is IS-ORTHONORMAL-BASIS(v, ix, f) itself.  The tensor
;;; product is defined canonically for two padded orthonormal bases:
;;;
;;;   FAMILY-SUPP(v, ix, f)            the indices k in ix with f(k) /= 0
;;;   FAMILY-COMBINATIONS(v, ix, f)    the finite linear combinations sum_{k in s} c(k) f(k), s a finite
;;;                                    subset of ix, c : s -> CC (finite sum in the additive group of v)
;;;   IS-GENERATING-FAMILY(v, ix, f)   v Hilbert, f : ix -> VEC v, and the closure of the combinations is VEC v
;;;   IS-PADDED-ONB(v, ix, f)          f : ix -> VEC v; f(a) /= 0 => <f a, f a> = 1; a /= b, f(a) /= 0,
;;;                                    f(b) /= 0 => <f a, f b> = 0; <x, f a> = 0 for all a => x = 0
;;;   HTENSOR(v, ix, f, w, jx, g)      L2-CIPS(FAMILY-SUPP(v, ix, f) x FAMILY-SUPP(w, jx, g))
;;;   HTENSOR-VEC(v, ix, f, w, jx, g, x, y)   the elementary tensor x (x) y: q |-> <x, f(q_1)> <y, g(q_2)>
;;;   HTENSOR-FAMILY(v, ix, f, w, jx, g)      the product family r in ix x jx |-> f(r_1) (x) g(r_2)
;;;
;;; Pairs are read through NTH (CARTESIAN membership: q = [NTH 1 q, NTH 2 q]), as HSUM-PR1 does.
;;;
;;; Binders po*_ (this file only).

(def-functoid 'FAMILY-SUPP '(pov_ poi_ pof_)
  '(SEP pok_ poi_ (NOT (= (pof_ pok_) (VZERO pov_)))))

(def-functoid 'FAMILY-COMBINATIONS '(pov_ poi_ pof_)
  '(SEP pox_ (VEC pov_)
     (FORSOME pos_ (AND (IN pos_ SET) (AND (IN (CARD pos_) NN) (AND (SUBSET pos_ poi_)
       (FORSOME poc_ (AND (IN poc_ (FUN pos_ CC))
         (= pox_ (FINSUM (NORMED-AG-AS-ABELIAN-GROUP (IP-NORMED-AG pov_))
                         (VNB-LAMBDA pok_ pos_ ((ACT pov_) (poc_ pok_) (pof_ pok_))) pos_))))))))))

(def-predicate 'IS-GENERATING-FAMILY '(pov_ poi_ pof_)
  '(AND (IS-HILBERT-SPACE pov_)
   (AND (IN pof_ (FUN poi_ (VEC pov_)))
        (= (CLOSURE (IP-METRIC-SPACE pov_) (FAMILY-COMBINATIONS pov_ poi_ pof_)) (VEC pov_)))))

(def-predicate 'IS-PADDED-ONB '(pov_ poi_ pof_)
  '(AND (IN pof_ (FUN poi_ (VEC pov_)))
   (AND (FORALL poa_ (IMPLIES (IN poa_ poi_)
          (IMPLIES (NOT (= (pof_ poa_) (VZERO pov_))) (= ((IP pov_) (pof_ poa_) (pof_ poa_)) 1))))
   (AND (FORALL poa_ (IMPLIES (IN poa_ poi_) (FORALL pob_ (IMPLIES (IN pob_ poi_)
          (IMPLIES (NOT (= poa_ pob_)) (IMPLIES (NOT (= (pof_ poa_) (VZERO pov_)))
            (IMPLIES (NOT (= (pof_ pob_) (VZERO pov_))) (= ((IP pov_) (pof_ poa_) (pof_ pob_)) 0))))))))
        (FORALL pox_ (IMPLIES (IN pox_ (VEC pov_))
          (IMPLIES (FORALL poa_ (IMPLIES (IN poa_ poi_) (= ((IP pov_) pox_ (pof_ poa_)) 0)))
                   (= pox_ (VZERO pov_)))))))))

(def-functoid 'HTENSOR '(pov_ poi_ pof_ pow_ poj_ pog_)
  '(L2-CIPS (CARTESIAN (FAMILY-SUPP pov_ poi_ pof_) (FAMILY-SUPP pow_ poj_ pog_))))

(def-functoid 'HTENSOR-VEC '(pov_ poi_ pof_ pow_ poj_ pog_ pox_ poy_)
  '(VNB-LAMBDA poq_ (CARTESIAN (FAMILY-SUPP pov_ poi_ pof_) (FAMILY-SUPP pow_ poj_ pog_))
     (* ((IP pov_) pox_ (pof_ (NTH 1 poq_))) ((IP pow_) poy_ (pog_ (NTH 2 poq_))))))

(def-functoid 'HTENSOR-FAMILY '(pov_ poi_ pof_ pow_ poj_ pog_)
  '(VNB-LAMBDA por_ (CARTESIAN poi_ poj_)
     (HTENSOR-VEC pov_ poi_ pof_ pow_ poj_ pog_ (pof_ (NTH 1 por_)) (pog_ (NTH 2 por_)))))

;;; Notation -- read by wff->english / the proof reader (operators.scm).
(notation! 'FAMILY-SUPP 'kind 'functoid 'arity 3 'english "the support of the family $3 in $1")
(notation! 'FAMILY-COMBINATIONS 'kind 'functoid 'arity 3
           'english "the finite linear combinations of the family $3 in $1")
(notation! 'IS-GENERATING-FAMILY 'kind 'predicate 'arity 3
           'english "$3 is a generating family of $1 indexed by $2")
(notation! 'IS-PADDED-ONB 'kind 'predicate 'arity 3
           'english "$3 is an orthonormal basis of $1 padded with zeros, indexed by $2")
(notation! 'HTENSOR 'kind 'functoid 'arity 6 'english "the tensor product of ($1, $3) and ($4, $6)")
(notation! 'HTENSOR-VEC 'kind 'functoid 'arity 8 'english "the elementary tensor $7 (x) $8")
(notation! 'HTENSOR-FAMILY 'kind 'functoid 'arity 6 'english "the product family of $3 and $6")
