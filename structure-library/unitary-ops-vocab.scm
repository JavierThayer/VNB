;;; unitary-ops-vocab.scm -- UNITARY-OPS(v), the set of the unitary operators on a complex inner product space v:
;;; the bounded operators u : v -> v with IS-UNITARY-OP(v, v, u) (structure-library/ba-unitary-equiv-vocab.scm).
;;; DEFINITIONS ONLY: no proof, no support, no axiom.
;;; MOVED (cut, not copied) by agent E0 (bundle D-0 of Operadores 10.2), 2026-12-23, from
;;; structure-library/cg-rep-vocab.scm (library compact-groups), with its notation! line, so that operator-algebras
;;; files may state with it.  The definition is unchanged (binders cgrv_ cgru_ as before).  The unitary GROUP
;;; (UG-OPR, UG-INV, UNITARY-GROUP) and the representations stay in cg-rep-vocab.scm.
;;; Library: operator-algebras.  Load window: after structure-library/ba-ops-vocab (BOUNDED-OPS) and
;;; ba-unitary-equiv-vocab (IS-UNITARY-OP); before structure-library/cg-rep-vocab (UG-OPR uses it) and
;;; theorem-library/unitary-operators.

(def-functoid 'UNITARY-OPS '(cgrv_)
  '(SEP cgru_ (BOUNDED-OPS cgrv_ cgrv_) (IS-UNITARY-OP cgrv_ cgrv_ cgru_)))

(notation! 'UNITARY-OPS 'kind 'functoid 'arity 1 'english "the unitary operators on $1")
