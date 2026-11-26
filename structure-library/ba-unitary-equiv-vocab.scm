;;; hsd-ue-vocab.scm -- UNITARY OPERATORS between Hilbert spaces, UNITARY EQUIVALENCE of representations,
;;; cyclic representations, and the sum of a summable family of vectors.
;;; F. J. Thayer, "Banach Algebras and Applications" (docs/BanachAlgebras.pdf), section 1.8 (Prop. 1.60).
;;; Agent BA-1125-E, 2026-11-25.  DEFINITIONS ONLY: no proof, no support, no axiom.
;;; Destination: structure-library/ba-unitary-equiv-vocab.scm.  Library: operator-algebras.
;;; Load window: after complex-inner-product (IP, VEC), the linear-operator vocabulary (IS-LINEAR-OP),
;;; the normed-group sums (SUMS-TO, IP-NORMED-AG) and ba-rep-vocab (IS-REPRESENTATION, IS-CYCLIC-VECTOR-REP).
;;;
;;;   IS-UNITARY-OP(v, w, u)    u : v -> w is linear, preserves inner products and is onto
;;;   IS-UNITARILY-EQUIVALENT-REP(a, v, p, w, q)
;;;                             some unitary u : v -> w intertwines: u(p(y) x) = q(y)(u x)
;;;   IS-CYCLIC-REP(a, v, p)    p is a representation of a on v with a cyclic vector
;;;   IP-FAMILY-SUM(v, f)       the sum in v of a summable family f (a chosen limit; the limit is unique)
;;;
;;; Binders hsu*_, used by no other file.

(def-predicate 'IS-UNITARY-OP '(hsuv_ hsuw_ hsuu_)
  '(AND (IS-LINEAR-OP hsuv_ hsuw_ hsuu_)
   (AND (FORALL hsux_ (IMPLIES (IN hsux_ (VEC hsuv_)) (FORALL hsuy_ (IMPLIES (IN hsuy_ (VEC hsuv_))
          (= ((IP hsuw_) (hsuu_ hsux_) (hsuu_ hsuy_)) ((IP hsuv_) hsux_ hsuy_))))))
        (FORALL hsuz_ (IMPLIES (IN hsuz_ (VEC hsuw_))
          (FORSOME hsux_ (AND (IN hsux_ (VEC hsuv_)) (= (hsuu_ hsux_) hsuz_))))))))

(def-predicate 'IS-UNITARILY-EQUIVALENT-REP '(hsua_ hsuv_ hsup_ hsuw_ hsuq_)
  '(FORSOME hsuu_ (AND (IS-UNITARY-OP hsuv_ hsuw_ hsuu_)
     (FORALL hsuy_ (IMPLIES (IN hsuy_ (VEC hsua_)) (FORALL hsux_ (IMPLIES (IN hsux_ (VEC hsuv_))
       (= (hsuu_ ((hsup_ hsuy_) hsux_)) ((hsuq_ hsuy_) (hsuu_ hsux_))))))))))

(def-predicate 'IS-CYCLIC-REP '(hsua_ hsuv_ hsup_)
  '(AND (IS-REPRESENTATION hsua_ hsuv_ hsup_)
        (FORSOME hsue_ (IS-CYCLIC-VECTOR-REP hsua_ hsuv_ hsup_ hsue_))))

(def-functoid 'IP-FAMILY-SUM '(hsuv_ hsuf_)
  '(CHOICE (SEP hsuz_ (VEC hsuv_) (SUMS-TO (IP-NORMED-AG hsuv_) hsuf_ hsuz_))))

(notation! 'IS-UNITARY-OP 'kind 'predicate 'arity 3 'english "$3 is a unitary operator from $1 onto $2")
(notation! 'IS-UNITARILY-EQUIVALENT-REP 'kind 'predicate 'arity 5 'english "the representation $3 of $1 on $2 is unitarily equivalent to the representation $5 on $4")
(notation! 'IS-CYCLIC-REP 'kind 'predicate 'arity 3 'english "$3 is a cyclic representation of $1 on $2")
(notation! 'IP-FAMILY-SUM 'kind 'functoid 'arity 2 'english "the sum in $1 of the family $2")
