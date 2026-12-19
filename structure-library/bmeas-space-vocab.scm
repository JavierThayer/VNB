;;; bmeas-space-vocab.scm -- \mathbf{M}^b(X): the complex Banach space of the bounded measurable complex
;;; functions on a measurable space (X, A) with the sup norm.  DEFINITIONS ONLY; the laws are PROVEN in
;;; theorem-library/bmeas-space.scm.  Agent FNSPACE, 2026-12-10 (USER 12-10 "Bold it").
;;; Destination: structure-library/bmeas-space-vocab.scm.  Library: operator-algebras.
;;; Load window: after structure-library/ba-spec-vocab (BMEAS, MEAS-VNRM), structure-library/cnvs-vocab
;;; (CMOD-CNVS) and structure-library/ca5-function-spaces (CC-FN-MODULE).
;;;
;;;   BMEAS-SPACE(omega, ca)   the realification CMOD-CNVS (cnvs-vocab.scm) of the module
;;;                            CC-FN-MODULE(omega, BMEAS(omega, ca)) -- the functions of BMEAS(omega, ca)
;;;                            with the pointwise operations over CC -- with the norm MEAS-VNRM(omega, ca),
;;;                            f |-> sup |f|.  A COMPLEX-BANACH-SPACE when ca is a sigma-algebra on omega
;;;                            (bmeas-space-is-banach).  Its carrier VEC is BMEAS(omega, ca).
;;;
;;; NOTATION (FNSPACE): the structure and its set BMEAS(X, A) both print \mathbf{M}^b(X) (BOLDSPACE, 2026-12-15); the
;;; sigma-algebra stays hidden in print.  MEAS-ALGEBRA(omega, ca) (ba-spec-vocab.scm), the C*-algebra
;;; 10-tuple on the same carrier, also prints \mathbf{M}^b(X): the two are one object of the notes seen
;;; as a Banach space and as a C*-algebra; no stored statement names both.
;;;
;;; THE SHAPE follows CCONT-ALGEBRA / CCONT-VNRM (ba-cx-vocab.scm) for the operations and norm (the
;;; operations of CC-FN-MODULE are the MEAS-VADD / MEAS-VNEG / MEAS-ACT lambdas up to the binder names)
;;; and CIPS-CNVS (cnvs-vocab.scm) for the space: a COMPLEX-NORMED-VECTOR-SPACE is a real space with a
;;; complex structure J, and CMOD-CNVS(m, nf) is the one built from a module m over CC with a
;;; complex-homogeneous norm nf (cmod-cnvs-is-cnvs, theorem-library/cnvs-b.scm).

(def-functoid 'BMEAS-SPACE '(omega ca)
  '(CMOD-CNVS (CC-FN-MODULE omega (BMEAS omega ca)) (MEAS-VNRM omega ca)))

(notation! 'BMEAS-SPACE 'kind 'functoid 'arity 2
           'english "the Banach space of the bounded measurable complex functions on $1 with $2, with the supremum norm"
           'tex "\\mathbf{M}^{b}($1)")
