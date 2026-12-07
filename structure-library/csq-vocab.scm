;;; csq-vocab.scm -- the principal complex square root CC-SQRT.
;;; DEFINITIONS ONLY; the laws are proven in theorem-library/csq-sqrt.scm.
;;; Agent CC-SQRT, wave FT3 (2026-12-07; the user's word: "one should have somewhere a one-line definition
;;; of CC-SQRT").  Destination: structure-library/csq-vocab.scm.  Library: complex-analysis.
;;; Load window: after structure-library/analytic-log (the CC-LOG it sits beside); before
;;; theorem-library/csq-sqrt.
;;;
;;;   CC-SQRT(v)  THE w in CC with w * w = v and (0 < Re w or (Re w = 0 and 0 <= Im w)): the principal
;;;               square root, on ALL of CC (CC-SQRT(-1) = i, CC-SQRT(0) = 0).  A def-functoid, IOTA-bodied
;;;               (the model: CC-LOG in structure-library/analytic-log.scm).  The description is satisfiable
;;;               and unique for every v in CC (csq-exists, csq-unique); cc-sqrt-spec follows by iota-d.
;;;
;;; BINDERS.  csqv_ and csqw_ are bound by nothing else in the tree.

(def-functoid 'CC-SQRT '(csqv_)
  '(IOTA csqw_ (AND (IN csqw_ CC)
               (AND (= (* csqw_ csqw_) csqv_)
                    (OR (< 0 (REAL-PART csqw_))
                        (AND (= (REAL-PART csqw_) 0) (<= 0 (IMAG-PART csqw_))))))))

(notation! 'CC-SQRT 'kind 'functoid 'arity 1
           'english "the principal square root of $1"
           'noun "principal square root of $1"
           'tex "\\sqrt{$1}")
