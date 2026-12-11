;;; ca4-vocab.scm -- vocabulary for Corollary 4.21 of the complex-analysis notes (CA-4, 2026-11-07).
;;; Library: complex-analysis.  Load slot: after structure-library/winding-number and ca-homotopy-vocab.
;;;
;;; The notes (before Corollary 4.21): a closed path gamma is positively oriented and simple if and only if for
;;; all u in C \ gamma*, ind(gamma, u) is 0 or 1; the points u with ind(gamma, u) = 1 are ENCLOSED by gamma.
;;; A path of the library is a ROAD (p, its derivative q, on [a, b]); WINDING(p, q, a, b, z) is ind(p, z).
;;; Binders sppg_ sppd_ sppa_ sppb_ sppz_: no other body binds an spp*_ name.

(def-predicate 'IS-POSITIVE-SIMPLE-CLOSED-ROAD '(sppg_ sppd_ sppa_ sppb_)
  '(AND (IS-ROAD sppg_ sppd_ sppa_ sppb_)
        (AND (= (sppg_ sppb_) (sppg_ sppa_))
             (FORALL sppz_ (IMPLIES (IN sppz_ CC) (IMPLIES (NOT (IN sppz_ (TRACE sppg_ sppa_ sppb_)))
               (OR (= (WINDING sppg_ sppd_ sppa_ sppb_ sppz_) 0) (= (WINDING sppg_ sppd_ sppa_ sppb_ sppz_) 1))))))))
(notation! 'IS-POSITIVE-SIMPLE-CLOSED-ROAD 'kind 'predicate 'arity 4
           'english "$1 (with derivative $2 on [$3, $4]) is a closed positively oriented simple path")

(def-functoid 'ENCLOSED-BY '(sppg_ sppd_ sppa_ sppb_)
  '(SEP sppz_ CC (AND (NOT (IN sppz_ (TRACE sppg_ sppa_ sppb_))) (= (WINDING sppg_ sppd_ sppa_ sppb_ sppz_) 1))))
(notation! 'ENCLOSED-BY 'kind 'functoid 'arity 4
           'english "the set of points enclosed by $1 (with derivative $2 on [$3, $4])"
           'tex "\\{u \\in \\mathbb{C} \\setminus {$1}^* : \\mathrm{ind}({$1}, u) = 1\\}")   ; the notes before 4.21 (R0b)
