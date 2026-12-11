;;; mml-covering-measure-vocab.scm -- the covering content on the compact sets and the covering measure
;;; (construction-of-measures.pdf ch. 7 s.3.5: the outer measure rho* of the covering content, the measure mu
;;; before Theorem 7.61).
;;; DEFINITIONS ONLY.  Agent MC7-H2, wave M67 (2026-12-08).  Destination:
;;; structure-library/mml-covering-measure-vocab.scm.  Library: measure.
;;; Load window: after structure-library/mca-content-vocab.scm (COMPACT-SUBSETS, CONTENT-OUTER) and
;;; structure-library/mmj-covering-vocab.scm (COV-CONTENT), and after the file defining CARATHEODORY-SETS and
;;; RES (outer-measure-construction); before theorem-library/mml-covering-measure.scm.
;;;
;;;   COV-CONTENT-K(s, a, rs, uf)     the covering content rho of Eq. (251) (reference ball B[a, rs], the
;;;                                   ultrafilter uf) restricted to the compact subsets of s: the content
;;;                                   whose outer measure (ch. 6 s.1) is the notes' rho*.
;;;   COVERING-MEASURE(s, a, rs, uf)  mu: the outer measure rho* = CONTENT-OUTER(s, COV-CONTENT-K(..))
;;;                                   restricted to its Caratheodory sets and then to BOREL-SETS(s) (the
;;;                                   shape of RADON-MEASURE-OF and LEB-LINE).

(def-functoid 'COV-CONTENT-K '(s a rs uf)
  '(VNB-LAMBDA mlk_ (COMPACT-SUBSETS s) (COV-CONTENT s a rs uf mlk_)))
(notation! 'COV-CONTENT-K 'kind 'functoid 'arity 4
           'english "the covering content on $1 (reference ball of centre $2 and radius $3, ultrafilter $4) restricted to the compact sets")

(def-functoid 'COVERING-MEASURE '(s a rs uf)
  '(RES (RES (CONTENT-OUTER s (COV-CONTENT-K s a rs uf))
             (CARATHEODORY-SETS (PTS s) (CONTENT-OUTER s (COV-CONTENT-K s a rs uf))))
        (BOREL-SETS s)))
(notation! 'COVERING-MEASURE 'kind 'functoid 'arity 4
           'english "the covering measure on $1 (reference ball of centre $2 and radius $3, ultrafilter $4)"
           'noun "mu")
