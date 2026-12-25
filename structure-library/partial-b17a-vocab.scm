;;; partial-b17a-vocab.scm -- B17a (2026-12-13): the Carleman operators of CCR.pdf, section 10.4, Definition 10.29.
;;; DEFINITIONS ONLY: no proof, no support, no axiom.
;;; DESTINATION: structure-library/partial-b17a-vocab.scm.  Library: operator-algebras (REASSIGNED from compact-groups,
;;; where CL2D-SET and CL2D-CLASS used to live, by agent E0, bundle D-0 of Operadores 10.2, 2026-12-23).
;;; Load window: just before theorem-library/partial-b17a-carleman (see load-insert.txt).
;;;
;;;   IS-WEAKLY-MEASURABLE(h, omega, cA, w)   w : omega -> H, and for every phi in H the function x |-> <phi | w(x)>
;;;                                           is measurable.
;;;   CARLEMAN-DOM(h, omega, cA, mu, w)       Def 10.29(a): the phi in H for which x |-> <phi | w(x)> is square
;;;                                           integrable.
;;;   CARLEMAN-OP(h, omega, cA, mu, w)        Def 10.29(b): T_w, the function on CARLEMAN-DOM with values in the direct
;;;                                           complex L^2, T_w(phi) = the class of x |-> <phi | w(x)>.
;;;
;;; SLOT CONVENTION: the inner product of a COMPLEX-INNER-PRODUCT-SPACE is linear in the FIRST slot (cips-ip-homog-left),
;;; which is the convention of CCR.pdf; so phi |-> <phi | w(x)> is linear and T_w is a linear operator.
;;; (omega, cA, mu) is any measure space and H any Hilbert space: Definition 10.29 asks for no separability and no
;;; sigma-finiteness.
;;;
;;; Binders pbf_ (a vector) and pbx_ (a point).

(def-predicate 'IS-WEAKLY-MEASURABLE '(h omega cA w)
  '(AND (IN w (FUN omega (VEC h)))
        (FORALL pbf_ (IMPLIES (IN pbf_ (VEC h))
          (IS-COMPLEX-MEASURABLE-FN omega cA (VNB-LAMBDA pbx_ omega ((IP h) pbf_ (w pbx_))))))))
(notation! 'IS-WEAKLY-MEASURABLE 'kind 'predicate 'arity 4
           'english "$4 is a weakly measurable function from $2 to $1")

(def-functoid 'CARLEMAN-DOM '(h omega cA mu w)
  '(SEP pbf_ (VEC h) (IN (VNB-LAMBDA pbx_ omega ((IP h) pbf_ (w pbx_))) (CL2D-SET omega cA mu))))
(notation! 'CARLEMAN-DOM 'kind 'functoid 'arity 5
           'english "the domain of the Carleman operator of $5" 'tex "\\mathrm{dom}\\,T_{$5}")

(def-functoid 'CARLEMAN-OP '(h omega cA mu w)
  '(VNB-LAMBDA pbf_ (CARLEMAN-DOM h omega cA mu w)
     (CL2D-CLASS omega cA mu (VNB-LAMBDA pbx_ omega ((IP h) pbf_ (w pbx_))))))
(notation! 'CARLEMAN-OP 'kind 'functoid 'arity 5
           'english "the Carleman operator of $5" 'tex "T_{$5}")
