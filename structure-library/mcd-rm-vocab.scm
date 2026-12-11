;;; mcd-rm-vocab.scm -- the measure mu_Lambda of a Radon functional (construction-of-measures.pdf ch. 6 s.3,
;;; Prop 6.20).  DEFINITIONS ONLY.  Agent MC6-D1, wave M67 (2026-12-08).
;;; Destination: structure-library/mcd-rm-vocab.scm.  Library: measure.
;;; Load window: after structure-library/mcc-radon-vocab (RADON-CONTENT) and structure-library/mca-content-vocab
;;; (CONTENT-OUTER); before theorem-library/mcd-riesz-markov.
;;;
;;;   RADON-MEASURE-OF(s, lam)   mu_Lambda: the restriction to BOREL-SETS(s) of the outer measure
;;;                              rho*_Lambda = CONTENT-OUTER(s, RADON-CONTENT(s, lam)).  Written, as LEB-LINE is,
;;;                              as the restriction of the Caratheodory measure of rho*_Lambda (caratheodory-measure)
;;;                              to the Borel sets, so that measure-restrict makes it a measure; its value at a
;;;                              Borel set is rho*_Lambda of that set (radon-measure-of-value).

(def-functoid 'RADON-MEASURE-OF '(s lam)
  '(RES (RES (CONTENT-OUTER s (RADON-CONTENT s lam))
             (CARATHEODORY-SETS (PTS s) (CONTENT-OUTER s (RADON-CONTENT s lam))))
        (BOREL-SETS s)))
(notation! 'RADON-MEASURE-OF 'kind 'functoid 'arity 2
           'english "the Borel measure mu_$2 of the Radon functional $2 on $1"
           'noun "mu_$2")
