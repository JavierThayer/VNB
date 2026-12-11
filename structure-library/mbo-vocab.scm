;;; mbo-vocab.scm -- the proper left-invariant metric of construction-of-measures Prop 7.77
;;; (= notes Prop 9.10, ch. 9 sec. 2; MC7-K2).  DEFINITIONS ONLY.
;;; Destination: structure-library/mbo-vocab.scm, library analysis.
;;; Dependencies: tg-vocab (BK-GAUGE), tb11-vocab (SUBADD-REG), cg2-vocab (GRP-MONOID, SET-PROD),
;;; metric-space / metric-topology (PTS, DIST, BALL).  Load window: after tg-vocab; before
;;; theorem-library/mbo-proper.
;;;
;;; The notes' two-sided sequence {V_k}, k in ZZ (Prop 9.5 with Eq. 366), is carried by two
;;; one-sided pieces: the small neighbourhoods V_k, k >= 1, are balls of a left-invariant metric
;;; md already defining the topology, and the large sets V_(-n), n >= 0, are a cube exhaustion by
;;; compact sets.  The gauge g of (357) is their product: g = 2^-k on V_k \ V_(k+1) (k >= 1),
;;; and n + 1 on V_(-n) \ V_(-n+1) (n >= 0), which satisfies (336) g(xyz) <= 2 max as the
;;; notes' 2^n does (n + 2 <= 2 (n + 1)).
;;;
;;;   LI-BALL-NBHDS(md, g, r)
;;;       the sequence vs with vs(0) = PTS(md) and vs(k) = BALL(md, e, r (1/3)^k) for k >= 1: the
;;;       V_k, k >= 0, of Prop 9.5 for a left-invariant metric md (IS-BK-SEQUENCE).
;;;   EXHAUSTION-GAUGE(A, x)
;;;       the infimum of n + 1 over the n in NN with x in A(n) (+inf when there is none).
;;;   PROPER-GAUGE(md, g, r, A)
;;;       the function z |-> BK-GAUGE(LI-BALL-NBHDS(md, g, r), z) * EXHAUSTION-GAUGE(A, z) on CARR g.
;;;   PROPER-BK-METRIC(md, g, r, A)
;;;       the metric d(x, y) = md(x, y) + f(y^-1 x) + f(x^-1 y), f = SUBADD-REG of PROPER-GAUGE on the
;;;       monoid of g (the notes' (361), symmetrised as in BK-METRIC, plus md).
;;;   CUBE-EXHAUSTION(g, c, kq, n)
;;;       A(0) = c, A(n+1) = A(n) A(n) A(n) union kq(n) (the notes' (366), with the cube first).
;;;   CUBE-SEQ(g, c, kq)
;;;       the sequence n |-> CUBE-EXHAUSTION(g, c, kq, n) on NN.
;;; BINDERS: obm_ obg_ obr_ obk_ oea_ oex_ oer_ oen_ oqm_ oqg_ oqa_ oqz_ opm_ opg_ opq_ opa_
;;;          opx_ opy_ ocg_ occ_ ocq_ ocn_ ocv_ ozg_ ozc_ ozq_ ozn_ -- bound nowhere else in the tree.

(def-functoid 'LI-BALL-NBHDS '(obm_ obg_ obr_)
  '(VNB-LAMBDA obk_ NN (IF (= obk_ 0) (PTS obm_) (BALL obm_ (IDEN obg_) (* obr_ (power 1/3 obk_))))))
(notation! 'LI-BALL-NBHDS 'kind 'functoid 'arity 3
           'english "the balls about the identity of $2 of radius $3 (1/3)^k in $1")

(def-functoid 'EXHAUSTION-GAUGE '(oea_ oex_)
  '(EINF (SEP oer_ RR (FORSOME oen_ (AND (IN oen_ NN) (AND (IN oex_ (oea_ oen_)) (= oer_ (+ oen_ 1))))))))
(notation! 'EXHAUSTION-GAUGE 'kind 'functoid 'arity 2 'english "the exhaustion gauge of $2 relative to $1")

(def-functoid 'PROPER-GAUGE '(oqm_ oqg_ obr_ oqa_)
  '(VNB-LAMBDA oqz_ (CARR oqg_) (* (BK-GAUGE (LI-BALL-NBHDS oqm_ oqg_ obr_) oqz_) (EXHAUSTION-GAUGE oqa_ oqz_))))
(notation! 'PROPER-GAUGE 'kind 'functoid 'arity 4 'english "the two-sided gauge of $2 for $1, $3 and $4")

(def-functoid 'PROPER-BK-METRIC '(opm_ opg_ opq_ opa_)
  '(LIST (PTS opm_)
         (VNB-LAMBDA (LIST opx_ opy_) (CARTESIAN (PTS opm_) (PTS opm_))
           (+ ((DIST opm_) opx_ opy_)
              (+ (SUBADD-REG (GRP-MONOID opg_) (PROPER-GAUGE opm_ opg_ opq_ opa_) ((OPR opg_) ((INV opg_) opy_) opx_))
                 (SUBADD-REG (GRP-MONOID opg_) (PROPER-GAUGE opm_ opg_ opq_ opa_) ((OPR opg_) ((INV opg_) opx_) opy_)))))))
(notation! 'PROPER-BK-METRIC 'kind 'functoid 'arity 4
           'english "the proper left-invariant metric of $2 built from $1, $3 and $4")

(def-by-nn-recursion 'CUBE-EXHAUSTION '(ocg_ occ_ ocq_)
  'occ_
  '(ocn_ ocv_)
  '(UNION (SET-PROD ocg_ (SET-PROD ocg_ ocv_ ocv_) ocv_) (ocq_ ocn_)))
(notation! 'CUBE-EXHAUSTION 'kind 'functoid 'arity 4 'english "the $4-th cube exhaustion set of $3 from $2 in $1")

(def-functoid 'CUBE-SEQ '(ozg_ ozc_ ozq_) '(VNB-LAMBDA ozn_ NN (CUBE-EXHAUSTION ozg_ ozc_ ozq_ ozn_)))
(notation! 'CUBE-SEQ 'kind 'functoid 'arity 3 'english "the cube exhaustion sequence of $3 from $2 in $1")
