;;; cg-duality-vocab.scm -- THE DUAL GROUP of a metric group, and the evaluation map into the bidual.
;;; Bundle B34, 2026-12-14.  DEFINITIONS ONLY: no proof, no support, no axiom.
;;; Destination: structure-library/cg-duality-vocab.scm.  Library: compact-groups.
;;; Load window: after cg-character-vocab (CONTINUOUS-CHARACTERS), isom2-vocab (MAKE-METRIC-GROUP, SUP-DIST), the file of
;;; COMPACT-SUBSETS, qag-vocab (IS-ISO-GROUP) and the file of IS-HOMEOMORPHISM.
;;;
;;; Source: F. J. Thayer, "Compact Groups and their Representations", sec. 3.3 (Pontryagin duality).
;;;
;;;   CHARACTER-GROUP(g)          the continuous characters of g with the pointwise product
;;;   IS-DUAL-WEIGHT(s, w)        w : s -> (0, 1] is bounded below on every compact subset of s, and for every e > 0 the points
;;;                               with w >= e lie in one compact subset of s
;;;   DUAL-WEIGHT(s)              a chosen dual weight of s
;;;   WEIGHTED-CHARACTER-MS(g, w) the continuous characters with the distance sup_x w(x) |c(x) - d(x)|
;;;   DUAL-GROUP(g)               the group CHARACTER-GROUP(g) with that distance for w = DUAL-WEIGHT
;;;   EVALUATION-MAP(g)           x |-> (c |-> c(x)), from g into DUAL-GROUP(DUAL-GROUP(g))
;;;   DUAL-HOM(e, f, h)           c |-> c o h, from DUAL-GROUP(f) to DUAL-GROUP(e), for h from e to f
;;;   IS-METRIC-GROUP-ISOMORPHISM(g, h, f)   f is an isomorphism of groups and a homeomorphism
;;;
;;; The topology of DUAL-GROUP(g) is that of uniform convergence on the compact subsets, and does not depend on the weight:
;;; theorem weighted-character-convergence.  A dual weight exists for g compact (w = 1) and for g discrete and countable
;;; (w = 1/(n+1) at the n-th point): theorems compact-dual-weight-exists, countable-discrete-dual-weight-exists.  Every general
;;; theorem on DUAL-GROUP(g) has the existence of a dual weight as a hypothesis.  For g compact the dual is discrete and
;;; countable; for g discrete and countable it is compact.

(def-functoid 'CHARACTER-GROUP '(cgdg_)
  '(LIST (CONTINUOUS-CHARACTERS cgdg_)
         (VNB-LAMBDA (LIST cgdc_ cgdd_) (CARTESIAN (CONTINUOUS-CHARACTERS cgdg_) (CONTINUOUS-CHARACTERS cgdg_))
           (VNB-LAMBDA cgoy_ (PTS (METRIC-GROUP-MS cgdg_)) (* (cgdc_ cgoy_) (cgdd_ cgoy_))))
         (VNB-LAMBDA cgoy_ (PTS (METRIC-GROUP-MS cgdg_)) 1)
         (VNB-LAMBDA cgdc_ (CONTINUOUS-CHARACTERS cgdg_)
           (VNB-LAMBDA cgoy_ (PTS (METRIC-GROUP-MS cgdg_)) (CONJUGATE (cgdc_ cgoy_))))))

(def-predicate 'IS-DUAL-WEIGHT '(cgds_ cgdw_)
  '(AND (IN cgdw_ (FUN (PTS cgds_) RR))
   (AND (FORALL cgdx_ (IMPLIES (IN cgdx_ (PTS cgds_)) (AND (< 0 (cgdw_ cgdx_)) (<= (cgdw_ cgdx_) 1))))
   (AND (FORALL cgdk_ (IMPLIES (IN cgdk_ (COMPACT-SUBSETS cgds_))
          (FORSOME cgde_ (AND (POS-RR cgde_) (FORALL cgdx_ (IMPLIES (IN cgdx_ cgdk_) (<= cgde_ (cgdw_ cgdx_))))))))
        (FORALL cgde_ (IMPLIES (POS-RR cgde_)
          (FORSOME cgdk_ (AND (IN cgdk_ (COMPACT-SUBSETS cgds_))
            (FORALL cgdx_ (IMPLIES (IN cgdx_ (PTS cgds_)) (IMPLIES (<= cgde_ (cgdw_ cgdx_)) (IN cgdx_ cgdk_))))))))))))

(def-functoid 'DUAL-WEIGHT '(cgds_)
  '(CHOICE (SEP cgdw_ (FUN (PTS cgds_) RR) (IS-DUAL-WEIGHT cgds_ cgdw_))))

(def-functoid 'WEIGHTED-CHARACTER-MS '(cgdg_ cgdw_)
  '(LIST (CONTINUOUS-CHARACTERS cgdg_)
         (VNB-LAMBDA (LIST cgdc_ cgdd_) (CARTESIAN (CONTINUOUS-CHARACTERS cgdg_) (CONTINUOUS-CHARACTERS cgdg_))
           (SUP-DIST (METRIC-GROUP-MS cgdg_) CC-MS
             (VNB-LAMBDA cgoy_ (PTS (METRIC-GROUP-MS cgdg_)) (* (cgdw_ cgoy_) (cgdc_ cgoy_)))
             (VNB-LAMBDA cgoy_ (PTS (METRIC-GROUP-MS cgdg_)) (* (cgdw_ cgoy_) (cgdd_ cgoy_)))))))

(def-functoid 'DUAL-GROUP '(cgdg_)
  '(MAKE-METRIC-GROUP (WEIGHTED-CHARACTER-MS cgdg_ (DUAL-WEIGHT (METRIC-GROUP-MS cgdg_))) (CHARACTER-GROUP cgdg_)))

(def-functoid 'EVALUATION-MAP '(cgdg_)
  '(VNB-LAMBDA cgdx_ (PTS (METRIC-GROUP-MS cgdg_)) (VNB-LAMBDA cgdc_ (CONTINUOUS-CHARACTERS cgdg_) (cgdc_ cgdx_))))

(def-functoid 'DUAL-HOM '(cgde_ cgdf_ cgdh_)
  '(VNB-LAMBDA cgdc_ (CONTINUOUS-CHARACTERS cgdf_) (VNB-LAMBDA cgdx_ (PTS (METRIC-GROUP-MS cgde_)) (cgdc_ (cgdh_ cgdx_)))))

(def-predicate 'IS-METRIC-GROUP-ISOMORPHISM '(cgdg_ cgdh_ cgdf_)
  '(AND (IS-ISO-GROUP (METRIC-GROUP-GROUP cgdg_) (METRIC-GROUP-GROUP cgdh_) cgdf_)
        (IS-HOMEOMORPHISM (METRIC-GROUP-MS cgdg_) (METRIC-GROUP-MS cgdh_) cgdf_)))

(notation! 'CHARACTER-GROUP 'kind 'functoid 'arity 1 'english "the group of the continuous characters of $1")
(notation! 'IS-DUAL-WEIGHT 'kind 'predicate 'arity 2 'english "$2 is a dual weight of the metric space $1")
(notation! 'DUAL-WEIGHT 'kind 'functoid 'arity 1 'english "the chosen dual weight of $1")
(notation! 'WEIGHTED-CHARACTER-MS 'kind 'functoid 'arity 2 'english "the continuous characters of $1 with the $2-weighted uniform distance")
(notation! 'DUAL-GROUP 'kind 'functoid 'arity 1 'english "the dual group of $1" 'tex "{$1}^{\\wedge}")
(notation! 'EVALUATION-MAP 'kind 'functoid 'arity 1 'english "the evaluation map of $1 into its bidual")
(notation! 'DUAL-HOM 'kind 'functoid 'arity 3 'english "the dual of the homomorphism $3 from $1 to $2")
(notation! 'IS-METRIC-GROUP-ISOMORPHISM 'kind 'predicate 'arity 3 'english "$3 is an isomorphism of $1 onto $2 and a homeomorphism")
