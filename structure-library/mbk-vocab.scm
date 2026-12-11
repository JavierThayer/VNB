;;; mbk-vocab.scm -- local compactness and sigma-compactness of a TOPOLOGICAL space, and
;;; sigma-compactness of a metric space (construction-of-measures Def A.1, Props 7.77-7.78; MC7-K).
;;; DEFINITIONS ONLY.  Destination: structure-library/mbk-vocab.scm, library analysis.
;;; Dependencies: top-space (TOP-SPACE: PTS, OPENS), top-continuity (IS-COMPACT-T, SUBSPACE-TOP),
;;; compactness (IS-COMPACT), metric-subspace (SUBSPACE-MS).  Load window: after those (and after
;;; ca51-vocab, which holds the metric IS-LOCALLY-COMPACT); before theorem-library/mbk-lc.
;;;
;;;   IS-LOCALLY-COMPACT-T(t)  every point of the topological space t has a compact neighbourhood:
;;;       an open u and a compact K (a subset of the points, compact in the subspace topology) with
;;;       x in u, u inside K (the notes' Def A.1; the notes' Hausdorff condition is a separate
;;;       hypothesis, IS-HAUSDORFF, where it is used).
;;;   IS-SIGMA-COMPACT-T(t)    a sequence of compact subsets covers the points of t.
;;;   IS-SIGMA-COMPACT(s)      a sequence of compact subsets (IS-COMPACT of the subspace) covers the
;;;       points of the metric space s.
;;; The metric local compactness is the tree's IS-LOCALLY-COMPACT (ca51-vocab.scm: compact closed
;;; balls); mbk-lc.scm proves IS-LOCALLY-COMPACT-T(METRIC-TOP s) iff IS-LOCALLY-COMPACT(s) and
;;; IS-SIGMA-COMPACT-T(METRIC-TOP s) iff IS-SIGMA-COMPACT(s).
;;; Every quantifier is bounded by a set (POWER(PTS t), OPENS t, FUN(NN, ...), NN), so the
;;; definitions are predicative where a comprehension condition names them.
;;; BINDERS: kzt_ kzx_ kzu_ kzk_ kzs_ kzq_ kzn_ kzy_ kzm_ kzc_ kzj_ kzw_ -- bound nowhere else in the tree.

(def-predicate 'IS-LOCALLY-COMPACT-T '(kzt_)
  '(AND (IS-TOP-SPACE kzt_)
        (FORALL kzx_ (IMPLIES (IN kzx_ (PTS kzt_))
          (FORSOME kzu_ (AND (IN kzu_ (OPENS kzt_)) (AND (IN kzx_ kzu_)
            (FORSOME kzk_ (AND (IN kzk_ (POWER (PTS kzt_))) (AND (SUBSET kzu_ kzk_)
              (IS-COMPACT-T (SUBSPACE-TOP kzt_ kzk_))))))))))))
(notation! 'IS-LOCALLY-COMPACT-T 'kind 'predicate 'arity 1
           'english "the topological space $1 is locally compact")

(def-predicate 'IS-SIGMA-COMPACT-T '(kzs_)
  '(AND (IS-TOP-SPACE kzs_)
        (FORSOME kzq_ (AND (IN kzq_ (FUN NN (POWER (PTS kzs_))))
          (AND (FORALL kzn_ (IMPLIES (IN kzn_ NN) (IS-COMPACT-T (SUBSPACE-TOP kzs_ (kzq_ kzn_)))))
               (FORALL kzy_ (IMPLIES (IN kzy_ (PTS kzs_))
                 (FORSOME kzn_ (AND (IN kzn_ NN) (IN kzy_ (kzq_ kzn_)))))))))))
(notation! 'IS-SIGMA-COMPACT-T 'kind 'predicate 'arity 1
           'english "the topological space $1 is sigma-compact")

(def-predicate 'IS-SIGMA-COMPACT '(kzm_)
  '(AND (IS-METRIC-SPACE kzm_)
        (FORSOME kzc_ (AND (IN kzc_ (FUN NN (POWER (PTS kzm_))))
          (AND (FORALL kzj_ (IMPLIES (IN kzj_ NN) (IS-COMPACT (SUBSPACE-MS kzm_ (kzc_ kzj_)))))
               (FORALL kzw_ (IMPLIES (IN kzw_ (PTS kzm_))
                 (FORSOME kzj_ (AND (IN kzj_ NN) (IN kzw_ (kzc_ kzj_)))))))))))
(notation! 'IS-SIGMA-COMPACT 'kind 'predicate 'arity 1
           'english "the metric space $1 is sigma-compact")
