;;; haar-l2d-vocab.scm -- HAAR-L2D(g), the direct complex L^2 of the Haar measure of a compact metric group.
;;; DEFINITIONS ONLY: no proof, no support, no axiom.
;;; MOVED (cut, not copied) by agent E0 (bundle D-0 of Operadores 10.2), 2026-12-23, from
;;; structure-library/cl2-direct-vocab.scm, with its notation! line, so that cl2-direct-vocab.scm (general) could be
;;; assigned to library operator-algebras.  The definition is unchanged (binder c2dh_ as before).
;;; Library: compact-groups (HAAR-MEASURE, cg-haar-vocab.scm).  Load window: after structure-library/cg-haar-vocab
;;; and structure-library/cl2-direct-vocab (CL2D-HILBERT); before theorem-library/haar-l2d.

;;; The direct complex L^2 of the Haar measure of a compact metric group (beside HAAR-L2,
;;; cg-haar-vocab.scm, which is CL2-HILBERT at the same arguments).
(def-functoid 'HAAR-L2D '(c2dh_)
  '(CL2D-HILBERT (PTS (METRIC-GROUP-MS c2dh_)) (BOREL-SETS (METRIC-GROUP-MS c2dh_)) (HAAR-MEASURE c2dh_)))
(notation! 'HAAR-L2D 'kind 'functoid 'arity 1
           'english "the complex Hilbert space L^2 of the Haar measure of $1, as classes of complex functions"
           'tex "\\mathbf{L}^{2}($1)")
