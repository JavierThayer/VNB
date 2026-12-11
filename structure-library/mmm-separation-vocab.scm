;;; mmm-separation-vocab.scm -- separation numbers S_sigma (construction-of-measures.pdf ch. 7 s.4, Def 7.66).
;;; DEFINITIONS ONLY.  Bundle MC7-I (wave M67, 2026-12-08).  Helper prefix mmm-.
;;; Destination: structure-library/mmm-separation-vocab.scm.  Library: measure.
;;; Load window: after structure-library/mmj-covering-vocab.scm (the sibling COVN, same shape) and the files
;;; defining ESUP, CARD, DIST; before theorem-library/mmm-converse.scm.
;;;
;;;   IS-FINITE-SEPARATED-SET(s, sig, es, f)   f is a finite subset of es inside PTS s, and any two distinct
;;;                      points of f are at distance >= sig (Def 7.23: f is sig-separated; the separation
;;;                      clause is MC7-D1's IS-SIGMA-SEPARATED(s, f, sig)).
;;;   SEPN(s, sig, es)   Def 7.66: S_sigma(E), the largest cardinality of a sig-separated finite subset of es,
;;;                      as an ESUP in [0, +inf]; +inf when the cardinalities are unbounded.  0 for es empty.
;;;
;;; BINDERS: mmx_ mmy_ mmv_ mmf_; none folds onto a class name, an accessor or a registered constant.

(def-predicate 'IS-FINITE-SEPARATED-SET '(s sig es f)
  '(AND (SUBSET f es)
   (AND (SUBSET f (PTS s))
   (AND (IN (CARD f) NN)
        (FORALL mmx_ (IMPLIES (IN mmx_ f) (FORALL mmy_ (IMPLIES (IN mmy_ f)
          (IMPLIES (NOT (= mmx_ mmy_)) (<= sig ((DIST s) mmx_ mmy_)))))))))))
(notation! 'IS-FINITE-SEPARATED-SET 'kind 'predicate 'arity 4
           'english "$4 is a finite subset of $3 whose distinct points are at distance at least $2 in $1")

(def-functoid 'SEPN '(s sig es)
  '(ESUP (SEP mmv_ RR-POS-STAR
           (FORSOME mmf_ (AND (IN mmf_ SET) (AND (IS-FINITE-SEPARATED-SET s sig es mmf_) (= mmv_ (CARD mmf_))))))))
(notation! 'SEPN 'kind 'functoid 'arity 3
           'english "the separation number S_$2($3): the largest number of points of $3 pairwise at distance at least $2 in $1")
