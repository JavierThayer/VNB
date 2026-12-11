;;; mmd-vocab.scm -- Ahlfors regularity (construction-of-measures.pdf ch. 7 s.2: Defs 7.23, 7.25; the
;;; "nontrivial doubling function" of Def 4.35 as used in Thm 7.22 and Lemma 7.24).
;;; DEFINITIONS ONLY.  Bundle MC7-D1 (wave M67, 2026-12-08).  Helper prefix mmd-.
;;; DESTINATION: structure-library/ahlfors-vocab.scm.  Library: measure.
;;; Load window: after structure-library/hausdorff-vocab.scm (HAUSDORFF-PHI, NNREAL, IS-DOUBLING, EPOW) and
;;; the metric balls (metric-topology.scm) and IS-SEPARABLE; before theorem-library/ahlfors-regular.scm.
;;;
;;; IS-SIGMA-SEPARATED(s, a, sig)    Def 7.23, for a subset a of the space: d(x, y) >= sig for x /= y in a.
;;;                                  (The notes state it for the space; the subset form is what the proofs use.)
;;; IS-NONTRIVIAL-DOUBLING(phi)      Def 4.35: phi is doubling and not identically 0.
;;; IS-AHLFORS-REGULAR(s, phi, r0)   Def 7.25: s separable, phi a nontrivial doubling function, and positive k, K
;;;                                  with k phi(r) <= H^phi(B(x, r)) <= K phi(r) for x in X, 0 < r < r0 (226).
;;; IS-AHLFORS-REGULAR-DIM(s, lam, r0)  Def 7.25, phi(r) = r^lam (EPOW on [0, +oo)), lam > 0.
;;;
;;; BINDERS: ssx_ ssy_ ndt_ ark_ aru_ arx_ arr_ adt_; none folds onto a class name, an accessor or a
;;; registered constant.

(def-predicate 'IS-SIGMA-SEPARATED '(s a sig)
  '(AND (SUBSET a (PTS s))
     (FORALL ssx_ (IMPLIES (IN ssx_ a) (FORALL ssy_ (IMPLIES (IN ssy_ a)
       (IMPLIES (NOT (= ssx_ ssy_)) (<= sig ((DIST s) ssx_ ssy_)))))))))
(notation! 'IS-SIGMA-SEPARATED 'kind 'predicate 'arity 3
           'english "$2 is $3-separated in $1")

(def-predicate 'IS-NONTRIVIAL-DOUBLING '(phi)
  '(AND (IS-DOUBLING phi)
     (FORSOME ndt_ (AND (IN ndt_ NNREAL) (NOT (= (phi ndt_) 0))))))
(notation! 'IS-NONTRIVIAL-DOUBLING 'kind 'predicate 'arity 1
           'english "$1 is a nontrivial doubling function")

(def-predicate 'IS-AHLFORS-REGULAR '(s phi r0)
  '(AND (IS-SEPARABLE s) (AND (IS-NONTRIVIAL-DOUBLING phi)
     (FORSOME ark_ (FORSOME aru_ (AND (POS-RR ark_) (AND (POS-RR aru_)
       (FORALL arx_ (IMPLIES (IN arx_ (PTS s)) (FORALL arr_ (IMPLIES (POS-RR arr_) (IMPLIES (< arr_ r0)
         (AND (<= (* ark_ (phi arr_)) ((HAUSDORFF-PHI s phi) (BALL s arx_ arr_)))
              (<= ((HAUSDORFF-PHI s phi) (BALL s arx_ arr_)) (* aru_ (phi arr_))))))))))))))))
(notation! 'IS-AHLFORS-REGULAR 'kind 'predicate 'arity 3
           'english "$1 is Ahlfors regular on (0, $3) with respect to $2")

(def-predicate 'IS-AHLFORS-REGULAR-DIM '(s lam r0)
  '(AND (POS-RR lam) (IS-AHLFORS-REGULAR s (VNB-LAMBDA adt_ NNREAL (EPOW adt_ lam)) r0)))
(notation! 'IS-AHLFORS-REGULAR-DIM 'kind 'predicate 'arity 3
           'english "$1 is Ahlfors regular of dimension $2 on (0, $3)")
