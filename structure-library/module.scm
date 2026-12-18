;;; module.scm -- MODULE over a ring, with the scalar action ACT.
;;;
;;; A module is an abelian group (the vectors) together with an action of a ring
;;; (the scalars) satisfying the four module laws.  Following the "define
;;; concretely" discipline, IS-MODULE is ONE complete IFF (design A): shape +
;;; vector part is an abelian group + scalar part is a ring + action typed +
;;; the four action axioms.  No two-level shape/laws split.
;;;
;;; SHAPE (6 slots; the scalar ring rides as a SUBSTRUCTURE slot, so a module is
;;; a single tuple and "module over a ring" means the ring is component 1):
;;;   1 SCAL  substructure RING                 -- the scalars
;;;   2 VEC   carrier                            -- the vectors
;;;   3 VADD  op (CARTESIAN VEC VEC) -> VEC      -- vector addition
;;;   4 VZERO constant in VEC                    -- zero vector
;;;   5 VNEG  op VEC -> VEC                       -- vector negation
;;;   6 ACT   op (CARTESIAN (CARR SCAL) VEC) -> VEC  -- scalar action  r . x
;;; (VEC.VADD.VZERO.VNEG mirrors ABELIAN-GROUP's A.MUL.E.INV order, so a later
;;; MODULE -> ABELIAN-GROUP view-as on the vector part is a clean remap.)
;;;
;;; ACCESSOR NAMES.  Symbols case-fold to lowercase (the reader and MIT both
;;; fold).  We deliberately AVOID R / V as accessors -- they would fold to the
;;; ubiquitous r / v and collide with bound variables everywhere a module
;;; appears.  Hence SCAL (scalars) and VEC (vectors).  The destructuring surface
;;; `let [R, V, ...] be a module' maps the user's letters positionally onto
;;; these accessors, so you may still WRITE R, V at the surface.
;;;
;;; Vector space = a module whose SCAL is a field (a later subtype:
;;; IS-VECTOR-SPACE(m) <=> IS-MODULE(m) AND IS-FIELD-RING(SCAL m)).  IS-FIELD-RING,
;;; not IS-FIELD: the substructure slot above already pins length(SCAL m) = 6 and
;;; FIELD is an 8-slot shape, so the law had to be fieldhood stated OF A RING.
;;; Writing IS-FIELD there made IS-VECTOR-SPACE unsatisfiable (finite-dimensional.scm,
;;; repaired 2026-08-23).
;;;
;;; Dependencies: ring.scm (RING, IS-RING, A, ADD, MUL, ONE),
;;;               operation-properties.scm (is-associative/commutative/...).

(declare-structure MODULE
  (instance-var s)
  (substructure SCAL RING)                  ; the scalar ring
  (carriers VEC)
  (op VADD (CARTESIAN VEC VEC) VEC)
  (constant VZERO VEC)
  (op VNEG VEC VEC)
  (op ACT (CARTESIAN (CARR SCAL) VEC) VEC)
  ;; (VEC, VADD, VZERO, VNEG) is an abelian group
  (property is-associative VADD VEC)
  (property is-commutative VADD VEC)
  (property is-identity VADD VZERO VEC)
  (property has-inverses VADD VZERO VNEG VEC)
  ;; the four action axioms.  No named operation-property expresses these, which
  ;; is why IS-MODULE used to be written out longhand ("design A").
  ;; Bound scalars r_ s_ and vectors x_ y_ take trailing underscores to dodge
  ;; case-fold collisions with the accessors and the ring ops (CLAUDE.md).
  (law "forall([r_ in carr(scal(s)), x_ in vec(s), y_ in vec(s)],
          act(s)(r_, vadd(s)(x_, y_)) = vadd(s)(act(s)(r_, x_), act(s)(r_, y_)))")
  (law "forall([r_ in carr(scal(s)), s_ in carr(scal(s)), x_ in vec(s)],
          act(s)(add(scal(s))(r_, s_), x_) = vadd(s)(act(s)(r_, x_), act(s)(s_, x_)))")
  (law "forall([r_ in carr(scal(s)), s_ in carr(scal(s)), x_ in vec(s)],
          act(s)(mul(scal(s))(r_, s_), x_) = act(s)(r_, act(s)(s_, x_)))")
  (law "forall([x_ in vec(s)], act(s)(one(scal(s)), x_) = x_)"))

;;; -----------------------------------------------------------------------
;;; Projected module laws.  Each is a CONJUNCT of the IS-MODULE definition,
;;; surfaced as a standalone citable theorem so a proof can bc*/inst it
;;; directly instead of peeling the 15-conjunct IFF.  Definitional (a
;;; projection of the definition), not new mathematical content.

;;; module-scalar-ring RETIRED 2026-12-16 (FACTS-107): proven in theorem-library/module-projections.scm, same statement.
;;; module-scalar-zero-in RETIRED 2026-12-16 (FACTS-107): proven in theorem-library/module-projections.scm, same statement.
;;; module-vzero-in RETIRED 2026-12-16 (FACTS-107): proven in theorem-library/module-projections.scm, same statement.
;;; module-act-type RETIRED 2026-12-16 (FACTS-107): proven in theorem-library/module-projections.scm, same statement.
;;; module-vadd-type RETIRED 2026-12-16 (FACTS-107): proven in theorem-library/module-projections.scm, same statement.
;;; module-vneg-type RETIRED 2026-12-16 (FACTS-107): proven in theorem-library/module-projections.scm, same statement.
;;; module-act-distrib-vec RETIRED 2026-12-16 (FACTS-107): proven in theorem-library/module-projections.scm, same statement.
;;; module-act-distrib-scalar RETIRED 2026-12-16 (FACTS-107): proven in theorem-library/module-projections.scm, same statement.
;;; module-act-mul-compat RETIRED 2026-12-16 (FACTS-107): proven in theorem-library/module-projections.scm, same statement.
;;; module-act-unital RETIRED 2026-12-16 (FACTS-107): proven in theorem-library/module-projections.scm, same statement.


;;; Notation -- read by wff->english / the proof reader (operators.scm).
(notation! 'IS-MODULE             'kind 'predicate 'arity 1 'noun "module" 'article "a")
