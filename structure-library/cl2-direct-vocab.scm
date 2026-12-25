;;; cl2-direct-vocab.scm -- COMPLEX L^2 AS CLASSES OF COMPLEX-VALUED FUNCTIONS, and the map from the
;;; complexified model.  DEFINITIONS ONLY.  Agent CL2-DIRECT, 2026-11-30 (new definitions, the user's to
;;; confirm).  DESTINATION: structure-library/cl2-direct-vocab.scm.  Library: operator-algebras (FORM-QUOTIENT,
;;; ipf-vocab.scm; CC-FN-MODULE is complex-analysis; the measure vocabulary is measure).  REASSIGNED from
;;; compact-groups by agent E0 (bundle D-0 of Operadores 10.2), 2026-12-23: HAAR-L2D, its one compact-groups
;;; definition, moved with its notation! line to structure-library/haar-l2d-vocab.scm, and CL2D-MULT-OP moved here
;;; with its notation! line from structure-library/sc2m-vocab.scm.
;;; Load window: after structure-library/ipf-vocab (FORM-QUOTIENT, FORM-NULL), ca5-function-spaces
;;; (CC-FN-MODULE), complex-measure (IS-COMPLEX-MEASURABLE-FN, COMPLEX-INTEGRAL), l2c-vocab (CL2-HILBERT),
;;; cg-haar-vocab (HAAR-MEASURE, METRIC-GROUP-MS; it was needed for HAAR-L2D only, which is no longer here).
;;; Nothing is cited.
;;;
;;; THE USER'S DECISION (2026-11-30): complex L^2 is not a pair of real L^2.  The tree's CL2-HILBERT
;;; (l2c-vocab.scm: the complexification of real L^2 modulo null functions, vectors = pairs of classes)
;;; STAYS, as a declared alternative.  This file adds the direct object and the map between the two.
;;;
;;;   CL2D-SET(omega, cA, mu)     the complex measurable f : omega -> CC with |f|^2 integrable.
;;;   CL2D-MODULE(omega, cA, mu)  CL2D-SET with the pointwise operations over CC: CC-FN-MODULE(omega, CL2D-SET)
;;;                               (ca5-function-spaces.scm; its definition places no condition on the domain).
;;;   CL2D-FORM(omega, cA, mu)    <f | g> = int f conj(g) dmu, the COMPLEX-INTEGRAL (complex-measure.scm:
;;;                               int u = int Re u + i int Im u) of x |-> f(x) conj(g(x)).
;;;   CL2D-HILBERT(omega, cA, mu) the quotient of CL2D-MODULE by the null space of the form, with the induced
;;;                               inner product: FORM-QUOTIENT (ipf-vocab.scm).  Two functions are identified
;;;                               exactly when they agree almost everywhere (theorem cl2d-class-eq-iff-ae), the
;;;                               pattern of L2-SPACE, whose null-vector quotient is its a.e. quotient
;;;                               (l2-setoid-is-ae-setoid).
;;;   CL2D-CLASS(omega, cA, mu, f)  the class of f in CL2D-HILBERT.
;;;   CL2-TO-CL2D(omega, cA, mu)  the map CL2-HILBERT -> CL2D-HILBERT, [class u, class v] |-> class(u + i v),
;;;                               defined on classes by DESCEND2 (setoid.scm).  It is unitary (theorem
;;;                               cl2-to-cl2d-unitary); its inverse is CL2D-TO-CL2.
;;;   CL2D-TO-CL2(omega, cA, mu)  the map CL2D-HILBERT -> CL2-HILBERT, class f |-> [class Re f, class Im f]
;;;                               = CL2-VEC(f) (cl2-vec-vocab.scm), defined on classes by DESCEND.
;;;   CL2D-MULT-OP(om, ca, rho, h)  the multiplication operator [f] |-> [h f] on CL2D-HILBERT(om, ca, rho); the
;;;                               representative is the CHOICE of the class (from sc2m-vocab.scm, agent SC-2M).
;;;
;;; NAMES: CL2D- for "complex L^2, direct", beside the tree's CL2- (complexified).  CL2D-HILBERT is the
;;; counterpart of CL2-HILBERT and has the same parameters, so a statement about one transfers to the
;;; other by substituting the name and composing with the unitary.
;;;
;;; BINDERS: c2df_ c2dg_ c2dx_ c2dp_ c2du_ c2dv_ c2dh_.  Used by nothing else in the tree.

(def-functoid 'CL2D-SET '(omega cA mu)
  '(SEP c2df_ (FUN omega CC)
     (AND (IS-COMPLEX-MEASURABLE-FN omega cA c2df_)
          (IS-INTEGRABLE omega cA mu
            (VNB-LAMBDA c2dx_ omega (* (magnitude (c2df_ c2dx_)) (magnitude (c2df_ c2dx_))))))))
(notation! 'CL2D-SET 'kind 'functoid 'arity 3
           'english "the square-integrable complex functions on $1 with respect to $3")

(def-functoid 'CL2D-MODULE '(omega cA mu)
  '(CC-FN-MODULE omega (CL2D-SET omega cA mu)))
(notation! 'CL2D-MODULE 'kind 'functoid 'arity 3
           'english "the module of square-integrable complex functions on $1 with respect to $3")

(def-functoid 'CL2D-FORM '(omega cA mu)
  '(VNB-LAMBDA (LIST c2df_ c2dg_) (CARTESIAN (CL2D-SET omega cA mu) (CL2D-SET omega cA mu))
     (COMPLEX-INTEGRAL omega cA mu (VNB-LAMBDA c2dx_ omega (* (c2df_ c2dx_) (conjugate (c2dg_ c2dx_)))))))
(notation! 'CL2D-FORM 'kind 'functoid 'arity 3
           'english "the form (f, g) |-> integral of f conj(g) with respect to $3")

(def-functoid 'CL2D-HILBERT '(omega cA mu)
  '(FORM-QUOTIENT (CL2D-MODULE omega cA mu) (CL2D-FORM omega cA mu)))
(notation! 'CL2D-HILBERT 'kind 'functoid 'arity 3
           'english "the complex Hilbert space L^2 of $3 on $1, as classes of complex functions")
;;; FNSPACE-2 (2026-12-11): CL2D-SET, CL2D-MODULE and CL2D-HILBERT print by tex-output.scm's measure-space
;;; specials (\mathcal{L}^2(X), \mathcal{L}^2(X), \mathbf{L}^2(X); the measure shown only
;;; where two measures on one X meet in a statement), so they carry no 'tex template here.

(def-functoid 'CL2D-CLASS '(omega cA mu c2df_)
  '(CLASS (QMOD-SETOID (CL2D-MODULE omega cA mu) (FORM-NULL (CL2D-MODULE omega cA mu) (CL2D-FORM omega cA mu)))
          c2df_))
(notation! 'CL2D-CLASS 'kind 'functoid 'arity 4 'english "the class of $4 in complex L^2 of $3"
           'tex "[{$4}]")

(def-functoid 'CL2-TO-CL2D '(omega cA mu)
  '(VNB-LAMBDA c2dp_ (VEC (CL2-HILBERT omega cA mu))
     ((DESCEND2 (SIP-SETOID (L2-SPACE omega cA mu))
        (VNB-LAMBDA (LIST c2du_ c2dv_) (CARTESIAN (L2-SET omega cA mu) (L2-SET omega cA mu))
          (CL2D-CLASS omega cA mu (VNB-LAMBDA c2dx_ omega (+ (c2du_ c2dx_) (* +i (c2dv_ c2dx_)))))))
      (NTH 1 c2dp_) (NTH 2 c2dp_))))
(notation! 'CL2-TO-CL2D 'kind 'functoid 'arity 3
           'english "the map [u, v] |-> u + i v from complexified to direct complex L^2 of $3")

(def-functoid 'CL2D-TO-CL2 '(omega cA mu)
  '(DESCEND (QMOD-SETOID (CL2D-MODULE omega cA mu) (FORM-NULL (CL2D-MODULE omega cA mu) (CL2D-FORM omega cA mu)))
     (VNB-LAMBDA c2df_ (CL2D-SET omega cA mu) (CL2-VEC omega cA mu c2df_))))
(notation! 'CL2D-TO-CL2 'kind 'functoid 'arity 3
           'english "the map f |-> [Re f, Im f] from direct to complexified complex L^2 of $3")
;;; The multiplication operator by h on the direct complex L^2 of rho: MOVED (cut) here by E0 (D-0), 2026-12-23,
;;; from structure-library/sc2m-vocab.scm (agent SC-2M, 2026-12-11), with its notation! line; unchanged.
(def-functoid 'CL2D-MULT-OP '(s2o_ s2a_ s2r_ s2h_)
  '(VNB-LAMBDA s2z_ (VEC (CL2D-HILBERT s2o_ s2a_ s2r_))
     (CL2D-CLASS s2o_ s2a_ s2r_ (VNB-LAMBDA s2x_ s2o_ (* (s2h_ s2x_) ((CHOICE s2z_) s2x_))))))
(notation! 'CL2D-MULT-OP 'kind 'functoid 'arity 4
           'english "the multiplication operator by $4 on the direct complex L^2 of $3" 'tex "M({$4})")

;;; ---- HAAR-L2D: MOVED (cut) by E0 (D-0), 2026-12-23, to structure-library/haar-l2d-vocab.scm (compact-groups), with its notation! line
