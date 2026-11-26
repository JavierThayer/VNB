;;; ba-unit-cstar-vocab.scm -- the two C* norms on the unitization C x A of a C*-algebra A
;;; (F. J. Thayer, "Banach Algebras and Applications", ch. 1 s. 2, Proposition 1.19).
;;; DEFINITIONS ONLY: no proof, no support, no axiom.
;;; Agent BA-1125-D, 2026-11-25.  Destination: structure-library/ba-unit-cstar-vocab.scm.
;;; Library: operator-algebras.  Load window: after structure-library/ba-vocab (UNIT-VEC ...).
;;; Binders uc*_ (ucp_ ucr_ ucy_), used by no other file.
;;;
;;; An element of UNIT-VEC(a) = C x A is a pair (l, x), the notes' l . 1 + x.
;;;   e is a MULTIPLICATIVE IDENTITY of a:  e in A, e x = x = x e for every x in A.
;;;   UNIT-MAX-VNRM(a, e): (l, x) |-> max(|l|, ||l e + x||)  -- the notes' norm when A has the identity e
;;;     (l . 1 + x = l f + (l e + x) with f = 1 - e).
;;;   LMUL-NORM(a, u): the operator norm of left multiplication by u = (l, x) on A,
;;;     sup { ||l y + x y|| : y in A, ||y|| <= 1 }  (a SUP over RR; the set is inhabited by y = 0
;;;     and bounded by |l| + ||x||).
;;;   UNIT-LMUL-VNRM(a): u |-> LMUL-NORM(a, u) -- the notes' norm when A has no identity.

(def-predicate 'IS-MULT-IDENTITY '(uca_ uce_)
  '(AND (IN uce_ (VEC uca_))
        (FORALL ucy_ (IMPLIES (IN ucy_ (VEC uca_))
          (AND (= ((VMUL uca_) uce_ ucy_) ucy_) (= ((VMUL uca_) ucy_ uce_) ucy_))))))

(def-functoid 'UNIT-MAX-VNRM '(uca_ uce_)
  '(VNB-LAMBDA ucp_ (UNIT-VEC uca_)
     (max (magnitude (NTH 1 ucp_))
          ((VNRM uca_) ((VADD uca_) ((ACT uca_) (NTH 1 ucp_) uce_) (NTH 2 ucp_))))))

(def-functoid 'LMUL-NORM '(uca_ ucu_)
  '(SUP (SEP ucr_ RR
          (FORSOME ucy_ (AND (IN ucy_ (VEC uca_))
                        (AND (<= ((VNRM uca_) ucy_) 1)
                             (= ucr_ ((VNRM uca_) ((VADD uca_) ((ACT uca_) (NTH 1 ucu_) ucy_)
                                                               ((VMUL uca_) (NTH 2 ucu_) ucy_))))))))))

(def-functoid 'UNIT-LMUL-VNRM '(uca_)
  '(VNB-LAMBDA ucp_ (UNIT-VEC uca_) (LMUL-NORM uca_ ucp_)))

(notation! 'IS-MULT-IDENTITY 'kind 'predicate 'arity 2 'english "$2 is a multiplicative identity of $1")
(notation! 'UNIT-MAX-VNRM 'kind 'functoid 'arity 2
           'english "the norm (l, x) |-> max(|l|, ||l $2 + x||) on the unitization of $1")
(notation! 'LMUL-NORM 'kind 'functoid 'arity 2
           'english "the operator norm of left multiplication by $2 on $1")
(notation! 'UNIT-LMUL-VNRM 'kind 'functoid 'arity 1
           'english "the left-multiplication norm on the unitization of $1")
