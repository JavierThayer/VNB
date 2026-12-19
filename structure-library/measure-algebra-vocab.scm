;;; measure-algebra-vocab.scm -- separable measure spaces.  DEFINITIONS ONLY: no proof, no support, no axiom.
;;; Source: th-main, section 1.6, the examples before Example 1.43: the sets of finite measure modulo
;;; mu(A symmetric-difference B) = 0, with d(A, B) = mu(A symmetric-difference B), form a metric space; (X, mu) is
;;; separable when that metric space is.
;;;   NULL-DISTANCE-SETOID(p)     the points of the pseudometric space p, two of them equivalent when d(u, v) = 0
;;;   METRIC-IDENTIFICATION(p)    the metric space of the classes, with the distance of representatives
;;;   FINITE-MEASURE-SETS(X, A, mu)   the measurable sets of finite measure
;;;   SYM-DIFFERENCE-PMS(X, A, mu)    the pseudometric space of these sets, d(E, F) = mu(E symmetric-difference F)
;;;   MEASURE-ALGEBRA-MS(X, A, mu)    its metric identification
;;;   IS-SEPARABLE-MEASURE(X, A, mu)  mu is a measure and MEASURE-ALGEBRA-MS is separable
;;; Library: measure.  Load window: after structure-library/setoid (QUOTIENT, DESCEND2), structure-library/pseudometric,
;;; structure-library/separable (IS-SEPARABLE) and structure-library/mb-vocab (SYM-DIFFERENCE).
(def-functoid 'NULL-DISTANCE-SETOID '(mip_)
  '(LIST (PTS mip_)
         (SEP miq_ (CARTESIAN (PTS mip_) (PTS mip_)) (= ((DIST mip_) (NTH 1 miq_) (NTH 2 miq_)) 0))))
(notation! 'NULL-DISTANCE-SETOID 'kind 'functoid 'arity 1
           'english "the points of $1, two points at distance 0 being equivalent")

(def-functoid 'METRIC-IDENTIFICATION '(mip_)
  '(LIST (QUOTIENT (NULL-DISTANCE-SETOID mip_)) (DESCEND2 (NULL-DISTANCE-SETOID mip_) (DIST mip_))))
(notation! 'METRIC-IDENTIFICATION 'kind 'functoid 'arity 1
           'english "the metric space of the classes of points of $1 at distance 0")

(def-functoid 'FINITE-MEASURE-SETS '(omega cA mu)
  '(SEP fme_ cA (IN (mu fme_) RR)))
(notation! 'FINITE-MEASURE-SETS 'kind 'functoid 'arity 3
           'english "the sets of $2 of finite measure $3")

(def-functoid 'SYM-DIFFERENCE-PMS '(omega cA mu)
  '(LIST (FINITE-MEASURE-SETS omega cA mu)
         (VNB-LAMBDA (LIST fme_ fmf_) (CARTESIAN (FINITE-MEASURE-SETS omega cA mu) (FINITE-MEASURE-SETS omega cA mu))
           (mu (SYM-DIFFERENCE fme_ fmf_)))))
(notation! 'SYM-DIFFERENCE-PMS 'kind 'functoid 'arity 3
           'english "the sets of $2 of finite measure, with the distance $3 of the symmetric difference")

(def-functoid 'MEASURE-ALGEBRA-MS '(omega cA mu)
  '(METRIC-IDENTIFICATION (SYM-DIFFERENCE-PMS omega cA mu)))
(notation! 'MEASURE-ALGEBRA-MS 'kind 'functoid 'arity 3
           'english "the metric space of the sets of $2 of finite measure modulo null sets, with the distance $3 of the symmetric difference")

(def-predicate 'IS-SEPARABLE-MEASURE '(omega cA mu)
  '(AND (IS-MEASURE omega cA mu) (IS-SEPARABLE (MEASURE-ALGEBRA-MS omega cA mu))))
(notation! 'IS-SEPARABLE-MEASURE 'kind 'predicate 'arity 3
           'english "the measure space ($1, $2, $3) is separable")
