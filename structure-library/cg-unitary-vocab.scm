;;; cg-unitary-vocab.scm -- THE UNITARY GROUP of a Hilbert space as a metric group.
;;; Bundle B36, 2026-12-14.  DEFINITIONS ONLY: no proof, no support, no axiom.
;;; Destination: structure-library/cg-unitary-vocab.scm.  Library: compact-groups.
;;; Load window: after cg-rep-vocab (UNITARY-GROUP), isom2-vocab (MAKE-METRIC-GROUP) and the files of BOP-NORMED-AG and SUBSPACE-MS.
;;;
;;; Source: F. J. Thayer, "Compact Groups and their Representations", Chapter 1 (the unitary group) and Corollary 2.9.
;;;
;;;   UNITARY-METRIC-GROUP(v)   the group UNITARY-GROUP(v) with the distance ||S - T|| in the operator norm.  For v finite-dimensional
;;;                             the distance gives the usual topology of U(v).

(def-functoid 'UNITARY-METRIC-GROUP '(cgmv_)
  '(MAKE-METRIC-GROUP (SUBSPACE-MS (NAG-METRIC-SPACE (BOP-NORMED-AG cgmv_ cgmv_)) (UNITARY-OPS cgmv_)) (UNITARY-GROUP cgmv_)))

(notation! 'UNITARY-METRIC-GROUP 'kind 'functoid 'arity 1 'english "the unitary group of $1 with the operator-norm distance")
