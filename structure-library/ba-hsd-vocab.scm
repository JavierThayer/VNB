;;; hsd-vocab.scm -- THE HILBERT DIRECT SUM of a family of Hilbert spaces (square-summable families).
;;; F. J. Thayer, "Banach Algebras and Applications" (docs/BanachAlgebras.pdf), section 1.8
;;; (Proposition 1.60: "a Hilbert direct sum of representations with cyclic vectors"); the same
;;; construction is used in sections 4 and 6 (direct sums of GNS representations, copies of H).
;;; Agent BA-1125-E, 2026-11-25.  DEFINITIONS ONLY: no proof, no support, no axiom.
;;; Destination: structure-library/ba-hsd-vocab.scm.  Library: operator-algebras.
;;; Load window: after structure-library/complex-inner-product (IP, VEC, ...), hilbert-space,
;;; extended-sum (ESUM) and l2-families-vocab (CC-FAMILY-SUM).
;;;
;;; A FAMILY OF HILBERT SPACES is an index set ix and a term hh with hh(k) a Hilbert space for every
;;; k in ix (the theorems carry `ix in SET' and `forall k in ix. IS-HILBERT-SPACE(hh(k))').
;;;
;;;   HSD-UNION(ix, hh)   the union of the carriers VEC(hh(k)), k in ix: the codomain of a family
;;;   HSD-VECS(ix, hh)    the families x : ix -> HSD-UNION with x(k) in VEC(hh(k)) for every k and
;;;                       sum_k <x(k), x(k)> < +inf (the sum is ESUM; <x(k), x(k)> is real, >= 0)
;;;   HSD-VADD, HSD-VZERO, HSD-VNEG, HSD-ACT   the pointwise operations
;;;   HSD-IP(ix, hh)      <x, y> = sum_k <x(k), y(k)>, the unordered sum in CC (CC-FAMILY-SUM)
;;;   HILBERT-DSUM(ix, hh) the seven-tuple: the direct sum as a COMPLEX-INNER-PRODUCT-SPACE
;;;   HSD-OP(ix, hh, tt)  the direct sum of a family of operators tt(k) on hh(k)
;;;   HSD-REP(a, ix, hh, pp) the direct sum of a family of representations pp(k) of a on hh(k)
;;;   SUBREP(a, v, p, kk) the restriction of the representation p to the invariant subspace kk
;;;
;;; Binders hsd*_, used by no other file.

(def-functoid 'HSD-UNION '(ix hh)
  '(BIG-UNION hsdk_ ix (VEC (hh hsdk_))))

(def-functoid 'HSD-VECS '(ix hh)
  '(SEP hsdc_ (FUN ix (HSD-UNION ix hh))
     (AND (FORALL hsdk_ (IMPLIES (IN hsdk_ ix) (IN (hsdc_ hsdk_) (VEC (hh hsdk_)))))
          (IN (ESUM (VNB-LAMBDA hsdk_ ix ((IP (hh hsdk_)) (hsdc_ hsdk_) (hsdc_ hsdk_)))) RR))))

(def-functoid 'HSD-VADD '(ix hh)
  '(VNB-LAMBDA (LIST hsda_ hsdb_) (CARTESIAN (HSD-VECS ix hh) (HSD-VECS ix hh))
     (VNB-LAMBDA hsdk_ ix ((VADD (hh hsdk_)) (hsda_ hsdk_) (hsdb_ hsdk_)))))

(def-functoid 'HSD-VZERO '(ix hh)
  '(VNB-LAMBDA hsdk_ ix (VZERO (hh hsdk_))))

(def-functoid 'HSD-VNEG '(ix hh)
  '(VNB-LAMBDA hsda_ (HSD-VECS ix hh)
     (VNB-LAMBDA hsdk_ ix ((VNEG (hh hsdk_)) (hsda_ hsdk_)))))

(def-functoid 'HSD-ACT '(ix hh)
  '(VNB-LAMBDA (LIST hsdz_ hsda_) (CARTESIAN CC (HSD-VECS ix hh))
     (VNB-LAMBDA hsdk_ ix ((ACT (hh hsdk_)) hsdz_ (hsda_ hsdk_)))))

(def-functoid 'HSD-IP '(ix hh)
  '(VNB-LAMBDA (LIST hsda_ hsdb_) (CARTESIAN (HSD-VECS ix hh) (HSD-VECS ix hh))
     (CC-FAMILY-SUM (VNB-LAMBDA hsdk_ ix ((IP (hh hsdk_)) (hsda_ hsdk_) (hsdb_ hsdk_))))))

(def-functoid 'HILBERT-DSUM '(ix hh)
  '(LIST (NORMED-FIELD-AS-COMMUTATIVE-RING CC-NORMED-FIELD) (HSD-VECS ix hh)
         (HSD-VADD ix hh) (HSD-VZERO ix hh) (HSD-VNEG ix hh) (HSD-ACT ix hh) (HSD-IP ix hh)))

;;; THE DIRECT SUM OF OPERATORS AND OF REPRESENTATIONS (Proposition 1.60).  For a family tt of operators
;;; (tt(k) a bounded operator on hh(k)), HSD-OP(ix, hh, tt) acts coordinatewise: (x(k))_k |-> (tt(k)(x(k)))_k.
;;; For a family pp of representations of a (pp(k) a representation of a on hh(k)), HSD-REP(a, ix, hh, pp)
;;; sends y in VEC(a) to the direct sum of the operators pp(k)(y).
(def-functoid 'HSD-OP '(ix hh tt)
  '(VNB-LAMBDA hsdx_ (HSD-VECS ix hh) (VNB-LAMBDA hsdk_ ix ((tt hsdk_) (hsdx_ hsdk_)))))

(def-functoid 'HSD-REP '(a ix hh pp)
  '(VNB-LAMBDA hsdy_ (VEC a) (HSD-OP ix hh (VNB-LAMBDA hsdk_ ix ((pp hsdk_) hsdy_)))))

;;; THE SUBREPRESENTATION on a closed invariant subspace kk: y |-> the restriction of p(y) to kk, an operator
;;; on SUB-CIPS(v, kk).
(def-functoid 'SUBREP '(a v p kk)
  '(VNB-LAMBDA hsdy_ (VEC a) (RESTRICT (p hsdy_) kk)))

;;; Notation
(notation! 'HSD-UNION 'kind 'functoid 'arity 2 'english "the union of the carriers of the family $2 over $1")
(notation! 'HSD-VECS 'kind 'functoid 'arity 2 'english "the square-summable families of the Hilbert spaces $2 over $1")
(notation! 'HSD-IP 'kind 'functoid 'arity 2 'english "the inner product of the Hilbert direct sum of $2 over $1")
(notation! 'HILBERT-DSUM 'kind 'functoid 'arity 2 'english "the Hilbert direct sum of the family $2 over $1"
           'tex "\\bigoplus_{{$1}} {$2}")
(notation! 'HSD-OP 'kind 'functoid 'arity 3 'english "the direct sum of the operators $3 on the family $2 over $1")
(notation! 'HSD-REP 'kind 'functoid 'arity 4 'english "the direct sum of the representations $4 of $1 on the family $3 over $2")
(notation! 'SUBREP 'kind 'functoid 'arity 4 'english "the restriction of the representation $3 of $1 on $2 to the invariant subspace $4")
