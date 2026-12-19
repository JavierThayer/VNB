;;; wigner-vocab.scm -- B46 (2026-12-15): the vocabulary of Wigner's theorem (RKHS notes, ch. 5 sec. 2-3;
;;; th-main, Teorema 9.26).  v is a complex inner product space; the inner product IP(v) is linear in its
;;; first argument.  Binders wg*_ are used by no other file.
;;;
;;; UNIT-SPHERE(v)        S(H), the unit vectors.
;;; PHASE-EQ(v, x, y)     x ~ y: x = c y for a complex c with |c|^2 = c conj(c) = 1 (the notes' relation on H).
;;; RAY(v, x)             [x], the unit vectors ~ x: for x in S(H), the point of P(H) that x represents.
;;; PROJ-SPACE(v)         P(H) = S(H)/~, its points the rays of unit vectors.
;;; PROJ-OVERLAP(v, p, q) |<x|y>| for x in p, y in q: the overlap of two points (Eqn. (99)); its square is the
;;;                       transition probability.  It is read off chosen representatives, and does not depend
;;;                       on the choice (proj-overlap-of-rays).
;;; PROJ-DIST(v, p, q)    d_P(H)(p, q) = (2 - 2 |<x|y>|)^(1/2), Eqn. (99).
;;; IS-ANTILINEAR-OP(v, w, t)  t additive and t(c x) = conj(c) t(x).
;;; IS-LINEAR-OR-ANTILINEAR-ISOMETRY(v, u)  u is linear or antilinear on v and |u x| = |x|.
;;; IS-QUANTUM-AUTOMORPHISM(v, al)  Definitions 5.23 / 5.36: a bijective isometry of P(H) for d_P(H).
;;; IS-PHASE-AUTOMORPHISM(v, t)     Definition 5.26 with (135): t positively homogeneous, |<t x|t y>| = |<x|y>|,
;;;                       and every phi ~ t(xi) for some xi.

(def-functoid 'UNIT-SPHERE '(wgv_)
  '(SEP wgx_ (VEC wgv_) (= ((IP wgv_) wgx_ wgx_) 1)))

(def-predicate 'PHASE-EQ '(wgv_ wgx_ wgy_)
  '(FORSOME wgc_ (AND (IN wgc_ CC) (AND (= (* wgc_ (conjugate wgc_)) 1) (= wgx_ ((ACT wgv_) wgc_ wgy_))))))

(def-functoid 'RAY '(wgv_ wgx_)
  '(SEP wgy_ (UNIT-SPHERE wgv_) (PHASE-EQ wgv_ wgy_ wgx_)))

(def-functoid 'PROJ-SPACE '(wgv_)
  '(SEP wgp_ (POWER (VEC wgv_)) (FORSOME wgx_ (AND (IN wgx_ (UNIT-SPHERE wgv_)) (= wgp_ (RAY wgv_ wgx_))))))

(def-functoid 'PROJ-OVERLAP '(wgv_ wgp_ wgq_)
  '(magnitude ((IP wgv_) (CHOICE wgp_) (CHOICE wgq_))))

(def-functoid 'PROJ-DIST '(wgv_ wgp_ wgq_)
  '(SQRT (- 2 (* 2 (PROJ-OVERLAP wgv_ wgp_ wgq_)))))

(def-predicate 'IS-ANTILINEAR-OP '(wgv_ wgw_ wgt_)
  '(AND (IN wgt_ (FUN (VEC wgv_) (VEC wgw_)))
   (AND (FORALL wgx_ (IMPLIES (IN wgx_ (VEC wgv_)) (FORALL wgy_ (IMPLIES (IN wgy_ (VEC wgv_))
          (= (wgt_ ((VADD wgv_) wgx_ wgy_)) ((VADD wgw_) (wgt_ wgx_) (wgt_ wgy_)))))))
        (FORALL wgc_ (IMPLIES (IN wgc_ CC) (FORALL wgx_ (IMPLIES (IN wgx_ (VEC wgv_))
          (= (wgt_ ((ACT wgv_) wgc_ wgx_)) ((ACT wgw_) (conjugate wgc_) (wgt_ wgx_))))))))))

(def-predicate 'IS-QUANTUM-AUTOMORPHISM '(wgv_ wga_)
  '(AND (IN wga_ (FUN (PROJ-SPACE wgv_) (PROJ-SPACE wgv_)))
   (AND (FORALL wgp_ (IMPLIES (IN wgp_ (PROJ-SPACE wgv_)) (FORALL wgq_ (IMPLIES (IN wgq_ (PROJ-SPACE wgv_))
          (IMPLIES (= (wga_ wgp_) (wga_ wgq_)) (= wgp_ wgq_))))))
   (AND (FORALL wgq_ (IMPLIES (IN wgq_ (PROJ-SPACE wgv_)) (FORSOME wgp_ (AND (IN wgp_ (PROJ-SPACE wgv_)) (= (wga_ wgp_) wgq_)))))
        (FORALL wgp_ (IMPLIES (IN wgp_ (PROJ-SPACE wgv_)) (FORALL wgq_ (IMPLIES (IN wgq_ (PROJ-SPACE wgv_))
          (= (PROJ-DIST wgv_ (wga_ wgp_) (wga_ wgq_)) (PROJ-DIST wgv_ wgp_ wgq_))))))))))

(def-predicate 'IS-PHASE-AUTOMORPHISM '(wgv_ wgt_)
  '(AND (IN wgt_ (FUN (VEC wgv_) (VEC wgv_)))
   (AND (FORALL wgr_ (IMPLIES (IN wgr_ RR) (IMPLIES (< 0 wgr_) (FORALL wgx_ (IMPLIES (IN wgx_ (VEC wgv_))
          (= (wgt_ ((ACT wgv_) wgr_ wgx_)) ((ACT wgv_) wgr_ (wgt_ wgx_))))))))
   (AND (FORALL wgx_ (IMPLIES (IN wgx_ (VEC wgv_)) (FORALL wgy_ (IMPLIES (IN wgy_ (VEC wgv_))
          (= (magnitude ((IP wgv_) (wgt_ wgx_) (wgt_ wgy_))) (magnitude ((IP wgv_) wgx_ wgy_)))))))
        (FORALL wgz_ (IMPLIES (IN wgz_ (VEC wgv_)) (FORSOME wgx_ (AND (IN wgx_ (VEC wgv_)) (PHASE-EQ wgv_ wgz_ (wgt_ wgx_))))))))))

(notation! 'UNIT-SPHERE 'kind 'functoid 'arity 1 'english "the unit sphere of $1")
(notation! 'PHASE-EQ 'kind 'predicate 'arity 3 'english "$2 equals $3 up to a phase in $1")
(notation! 'RAY 'kind 'functoid 'arity 2 'english "the ray of $2 in $1")
(notation! 'PROJ-SPACE 'kind 'functoid 'arity 1 'english "the projective space of $1")
(notation! 'PROJ-OVERLAP 'kind 'functoid 'arity 3 'english "the overlap of $2 and $3 in $1")
(notation! 'PROJ-DIST 'kind 'functoid 'arity 3 'english "the projective distance of $2 and $3 in $1")
(notation! 'IS-ANTILINEAR-OP 'kind 'predicate 'arity 3 'english "$3 is an antilinear operator from $1 to $2")
(notation! 'IS-QUANTUM-AUTOMORPHISM 'kind 'predicate 'arity 2 'english "$2 is a quantum automorphism of $1")
(notation! 'IS-PHASE-AUTOMORPHISM 'kind 'predicate 'arity 2 'english "$2 is a phase automorphism of $1")

(def-predicate 'IS-LINEAR-OR-ANTILINEAR-ISOMETRY '(wgv_ wgu_)
  '(AND (OR (IS-LINEAR-OP wgv_ wgv_ wgu_) (IS-ANTILINEAR-OP wgv_ wgv_ wgu_))
        (FORALL wgx_ (IMPLIES (IN wgx_ (VEC wgv_)) (= (IP-NORM wgv_ (wgu_ wgx_)) (IP-NORM wgv_ wgx_))))))
(notation! 'IS-LINEAR-OR-ANTILINEAR-ISOMETRY 'kind 'predicate 'arity 2 'english "$2 is a linear or antilinear isometry of $1")
