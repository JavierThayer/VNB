;;; hilbert-dim-vocab.scm -- THE HILBERT DIMENSION AS A TERM: DIM(v), "dim v" (Thayer, "Operadores",
;;; docs/th-main.pdf, ch. 10, s.10.1: x |-> dim H(x), Cor. 10.7 and Prop. 10.6).
;;; Agent CH10-W3D, 2026-12-22.  The user approved a named dimension on 12-22 (CH10-B3's suggestion:
;;; "x |-> dim H(x)" should be writable directly).  DEFINITIONS ONLY -- no proof, no support, no axiom.
;;;
;;; DESTINATION: structure-library/hilbert-dim-vocab.scm.  Library: operator-algebras.
;;; Load window: right after structure-library/mhb-vocab, which defines HAS-HILBERT-DIM and DIM-INDEX.
;;;
;;; THE DEFINITION.  DIM(v) is the unique m in NN u {POS-INF} with HAS-HILBERT-DIM(v, m), a definite
;;; description, as ESUP is defined (structure-library/extended-reals-pos.scm; the model is
;;; theorem-library/rake-esup-defined.scm):
;;;
;;;     DIM(v) = IOTA m. m in NN u {POS-INF} and HAS-HILBERT-DIM(v, m)
;;;
;;; The description denotes when v is a separable Hilbert space: a dimension exists (CH10-B3's
;;; separable-hilbert-dim) and is unique (CH10-HD's hilbert-dim-unique).  The theorems are in
;;; theorem-library/mhb-dim-fn.scm:
;;;   dim-is-hilbert-dim    v a separable Hilbert space  =>  DIM(v) in NN u {POS-INF} and HAS-HILBERT-DIM(v, DIM(v));
;;;   dim-of-hilbert-dim    v a Hilbert space, m in NN u {POS-INF}, HAS-HILBERT-DIM(v, m)  =>  DIM(v) = m.
;;; IOTA is never certified defined (CLAUDE.md, Definedness): a proof types DIM(v) by dim-is-hilbert-dim
;;; before it instantiates a theorem at it.
;;;
;;; THE ALTERNATIVE, REJECTED: DIM(v) = CHOICE({ m in NN u {POS-INF} : HAS-HILBERT-DIM(v, m) }).  It needs
;;; the same two facts (existence for the typing, uniqueness for DIM(v) = m) and adds a CHOICE whose class
;;; is empty for a non-separable v (CHOICE of a possibly empty class is on CLAUDE.md's list of false
;;; supports).  The description says what the book says, "the dimension", and `iota-d' hands over both
;;; the property and its uniqueness in one step.
;;;
;;; Parameter dm7v_ (a Hilbert space); bound name dm7bm_ (the dimension), used by no other file.
;;; DIM is a new constant: no binder and no define of the tree is spelled `dim' (checked 2026-12-22;
;;; the Scheme parameters named `dim' in rake-identmat.scm and rake-det-small.scm are procedure
;;; arguments, never formula binders).

(def-functoid 'DIM '(dm7v_)
  '(IOTA dm7bm_ (AND (IN dm7bm_ (UNION NN (SINGLETON POS-INF)))
                     (HAS-HILBERT-DIM dm7v_ dm7bm_))))

(notation! 'DIM 'kind 'functoid 'arity 1 'english "the Hilbert dimension of $1" 'tex "\\dim {$1}")
