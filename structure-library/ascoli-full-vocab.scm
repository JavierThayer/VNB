;;; ascoli-full-vocab.scm -- vocabulary for calculus.pdf Proposition 3.34 (Ascoli-Arzela) as the
;;; notes state it: relative compactness of a set of functions X --> Y in the topology of uniform
;;; convergence.  DEFINITIONS ONLY; the laws are proven in theorem-library/ascoli-full.scm.
;;; Agent ASCOLI-FULL, 2026-12-01 (NEW DEFINITIONS, the user's to confirm).
;;;
;;;   UNIF-MS(s, t)
;;;       the functions pts(s) -> pts(t) with the uniform distance SUP-DIST(s, t, u, v), the
;;;       supremum over x in pts(s) of d_t(u(x), v(x)) (isom-vocab.scm), as a two-slot list (the
;;;       shape of ISOMETRY-GROUP-MS and BDD-METRIC).  A metric space when t is compact, so bounded
;;;       (unif-ms-is-metric-space); its convergence is uniform convergence
;;;       (unif-ms-conv-iff-uniform).  The notes' "the topology of uniform convergence on X" is the
;;;       topology of this metric.
;;;
;;;   IS-RELATIVELY-COMPACT(ms, A)
;;;       ms a metric space, A a subset of pts(ms), and the closure of A in ms, as a subspace, is
;;;       compact.  The textbook definition (Dieudonne 3.17: "relatively compact if its closure is
;;;       compact").
;;;
;;; STATEMENT CHECKS.  (1) No FORSOME witness, IOTA or CHOICE in a body.  (2) BINDERS: ums_ umt_
;;; umu_ umv_, rlcm_ rlca_ -- no other body or driver in the tree binds these names, and none folds
;;; onto a class name, an accessor or a registered constant.
;;;
;;; Dependencies: metric-space.scm (IS-METRIC-SPACE, PTS, DIST), compactness.scm (IS-COMPACT),
;;; metric-subspace.scm (SUBSPACE-MS), baire-category.scm (CLOSURE), isom-vocab.scm (SUP-DIST).
;;; Load slot: after structure-library/isom-vocab (analysis library).

(def-functoid 'UNIF-MS '(ums_ umt_)
  '(LIST (FUN (PTS ums_) (PTS umt_))
         (VNB-LAMBDA (LIST umu_ umv_) (CARTESIAN (FUN (PTS ums_) (PTS umt_)) (FUN (PTS ums_) (PTS umt_)))
           (SUP-DIST ums_ umt_ umu_ umv_))))

(notation! 'UNIF-MS 'kind 'functoid 'arity 2
           'english "the functions from $1 to $2 with the metric of uniform convergence")

(def-predicate 'IS-RELATIVELY-COMPACT '(rlcm_ rlca_)
  '(AND (IS-METRIC-SPACE rlcm_)
   (AND (SUBSET rlca_ (PTS rlcm_))
        (IS-COMPACT (SUBSPACE-MS rlcm_ (CLOSURE rlcm_ rlca_))))))

(notation! 'IS-RELATIVELY-COMPACT 'kind 'predicate 'arity 2
           'english "$2 is relatively compact in $1")
