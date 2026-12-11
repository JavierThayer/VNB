;;; mma-vocab.scm -- vocabulary for construction of measures, ch. 7 s.1 (MC7-A, wave M67, 2026-12-08).
;;; DEFINITIONS ONLY.  Destination: structure-library/mma-vocab.scm.  Library: measure.
;;; Dependencies: metric-topology (CLOSED-BALL), compactness (IS-COMPACT), metric-subspace (SUBSPACE-MS).
;;; Load window: after structure-library/ca51-vocab (the sibling notion IS-LOCALLY-COMPACT, same shape);
;;; before theorem-library/mma-measure-metric.
;;;
;;; IS-CLOSED-BALL-COMPACT(s) (the notes, after Remark 7.73: "call a metric space with the property that its
;;; closed balls are all compact closed-ball compact"): s is a metric space and every closed ball of positive
;;; radius is compact, in the tree's form IS-COMPACT(SUBSPACE-MS(s, CLOSED-BALL(s, x, r))).
(def-predicate 'IS-CLOSED-BALL-COMPACT '(cbcs_)
  '(AND (IS-METRIC-SPACE cbcs_)
        (FORALL cbcx_ (IMPLIES (IN cbcx_ (PTS cbcs_))
          (FORALL cbcr_ (IMPLIES (POS-RR cbcr_)
            (IS-COMPACT (SUBSPACE-MS cbcs_ (CLOSED-BALL cbcs_ cbcx_ cbcr_)))))))))

(notation! 'IS-CLOSED-BALL-COMPACT 'kind 'predicate 'arity 1
           'english "$1 is closed-ball compact")
