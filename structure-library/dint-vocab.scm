;;; dint-vocab.scm -- DIRECT INTEGRALS: the vocabulary of section 10.2 of Thayer, "Operadores"
;;; (docs/th-main.pdf, ch. 10 "Teoria da multiplicidade", pp. 299-302), and the extension of a partially
;;; defined section by zero.  Agent E1 (bundle D-1, part 1), 2026-12-23.  DEFINITIONS ONLY: no proof, no
;;; support, no axiom.  THE USER APPROVES THESE before any L^2 theorem is proved on them
;;; (scratchpad/ch10-e/e1/DESIGN-10-2.md).  The zero extension is measure-free; its theorems are in
;;; theorem-library/mhb-zero-ext.scm.
;;;
;;; DESTINATION: structure-library/dint-vocab.scm, right after structure-library/mhb-module-vocab.
;;; Library: operator-algebras.  Load window: after structure-library/mhb-vocab (MSECT, SECT-*, MULT-FAMILY,
;;; SECT-APPLY), ipf-vocab (MODULE-WITH-FORM, FORM-NULL, FORM-QUOTIENT), la-z3-vocab (QMOD-SETOID), setoid
;;; (CLASS, QUOTIENT, DESCEND), sip-l2-vocab (AE-SETOID), real-integral (IS-INTEGRABLE), complex-measure
;;; (COMPLEX-INTEGRAL, IS-FINITE-MEASURE), integral (INDICATOR), ba-spec-vocab (BMEAS), ba-ops-vocab
;;; (BOP-ZERO).  Nothing is cited.
;;;
;;; THE DECISIONS (the user, 2026-12-23; scratchpad/ch10-e/BRIEF-10-2.md): L^2_mu(H(*)) for ANY measure mu
;;; on (PTS h, SIGMA h); the 12-09 L^p scheme (sections EVERYWHERE defined, equality almost everywhere a
;;; setoid; a script level and a bold Hilbert level); restriction is the book's 1_Y H(*) (MHB-RESTRICT, no
;;; named restriction of a measure); a partially defined section has a canonical extension by zero.
;;;
;;; THE PATTERN.  The scalar spaces: LP-FUNCTIONS / LP-MODULE / LP-SEMINORMED / LP-AE-SETOID / LP-CLASS /
;;; LP-QUOTIENT / LP-SPACE (lp-vocab.scm) for the levels and the a.e. setoid; CL2D-SET / CL2D-MODULE /
;;; CL2D-FORM / CL2D-HILBERT (cl2-direct-vocab.scm, read as a pattern only: library compact-groups) for the
;;; complex inner product, a FORM-QUOTIENT.  Here h is a bundle (MEASURABLE-HILBERT-BUNDLE), X = PTS h,
;;; A = SIGMA h, H(*) = FIBRE h, mu a measure on (X, A).
;;;
;;;   SECT-ZERO-EXT(om, hh, y, s)  s^0: x |-> s(x) on y, 0 in H(x) off y (s defined on y only)
;;;   DINT-SECT(h, mu)             \mathcal{L}^2_mu(H(*)): the measurable sections psi with
;;;                                int ||psi(x)||^2 dmu < inf (IS-INTEGRABLE of x |-> <psi(x)|psi(x)>)
;;;   DINT-MODULE(h, mu)           those sections with the pointwise operations, a module over CC
;;;   DINT-FORM(h, mu)             (phi, psi) |-> int <phi(x)|psi(x)> dmu   (book (10.2))
;;;   DINT-SIP(h, mu)              \boldsymbol{\mathcal{L}}^2_mu(H(*)): the module with the semi-inner
;;;                                product, MODULE-WITH-FORM(DINT-MODULE, DINT-FORM)
;;;   DINT-AE-SETOID(h, mu)        [DINT-SECT, equality mu-almost everywhere] = AE-SETOID
;;;   DINT-CLASS(h, mu, s)         [s], the class of s under equality a.e.
;;;   DINT-CLASSES(h, mu)          L^2_mu(H(*)): the set of the classes, QUOTIENT(DINT-AE-SETOID)
;;;   DINT-HILBERT(h, mu)          \mathbf{L}^2_mu(H(*)): the Hilbert space of the classes,
;;;                                FORM-QUOTIENT(DINT-MODULE, DINT-FORM)
;;;   DINT-OP(h, k, mu, tt)        L^2_mu(T(*)): [s] |-> [T(*) s], the operator a family T(x) induces
;;;                                (notes s.2, decided 2026-12-17)              -- for bundle D-2 (10.10)
;;;   DINT-MULT(h, mu, f)          M(f) = L^2_mu(f(*)) (Def. 10.9; notes s.2)   -- for bundle D-2
;;;   DINT-MREP(h, mu)             M: f |-> M(f) on M^b(X), the multiplication representation -- D-2 (10.13)
;;;   IS-BASIC-MEASURE(om, ca, v, pi, mu)   Def. 4.26: mu finite, and mu(E) = 0 iff pi(1_E) = 0
;;;                                                                            -- for bundle D-2 (10.13)
;;;
;;; THE TWO LEVELS AND THE BRIDGE.  The classes are those of the a.e. setoid (DINT-CLASS, DINT-CLASSES: the
;;; book's identification "psi, psi' iguais q.t.p."), as in LP-CLASS / LP-QUOTIENT.  The Hilbert structure is
;;; the generic quotient of a module by the null space of a positive semi-definite form (FORM-QUOTIENT,
;;; ipf-vocab.scm; form-quotient-is-cips), as for CL2D-HILBERT.  The theorems owed before either is used (D-1,
;;; part 2): equality a.e. is the null-difference relation of DINT-FORM, so VEC(DINT-HILBERT(h, mu)) ==
;;; DINT-CLASSES(h, mu) (the pattern of lp-ae-setoid-is-qmod-setoid and lp-space-vec).
;;;
;;; BINDERS: dnv?_ (dnvh_ dnvk_ bundles, dnvm_ a measure, dnvo_ points, dnvhh_ a family, dnvy_ a set, dnvs_
;;; dnvt_ sections, dnvc_ a scalar, dnvf_ a function, dnvtt_ a family of operators, dnva_ a sigma-algebra,
;;; dnvv_ a Hilbert space, dnvp_ a map, dnve_ a set of points, dnvbx_ a point), used by no other file.

;;; ==================================================================================================
;;; 1. THE ZERO EXTENSION (measure-free).  s is a section of H(*) over y, s(x) in H(x) for x in y
;;; (FAMILY-SECTIONS(y, hh)); s^0 is the section over om equal to s on y and to the zero vector off y.  The
;;; scalar analogue is ZERO-EXTEND(w, v, f) (gf1-vocab.scm).  The theorems (mhb-zero-ext.scm): for y in A and
;;; s with x |-> <s(x)|g(x)> measurable on (y, RESTRICT-SIGMA(A, y)) for every g in Gamma(h), s^0 is in
;;; Gamma(1_y H(*)) and so in Gamma(H(*)); conversely, for xi in Gamma(h), (xi|y)^0 = 1_y . xi.

(def-functoid 'SECT-ZERO-EXT '(dnvo_ dnvhh_ dnvy_ dnvs_)
  '(VNB-LAMBDA dnvbx_ dnvo_ (IF (IN dnvbx_ dnvy_) (dnvs_ dnvbx_) (VZERO (dnvhh_ dnvbx_)))))

;;; ==================================================================================================
;;; 2. THE SCRIPT LEVEL: square-integrable measurable sections, equality almost everywhere.
;;;
;;; "int ||psi(x)||^2 dmu < inf" is IS-INTEGRABLE (real-integral.scm) of the real function
;;; x |-> <psi(x)|psi(x)> = SECT-IP(X, H, psi, psi): measurable (mhb-msect-sqnorm-measurable) with finite
;;; integral of its positive part (its negative part is 0), the form CL2D-SET uses for |f|^2.

(def-functoid 'DINT-SECT '(dnvh_ dnvm_)
  '(SEP dnvs_ (MSECT dnvh_)
     (IS-INTEGRABLE (PTS dnvh_) (SIGMA dnvh_) dnvm_ (SECT-IP (PTS dnvh_) (FIBRE dnvh_) dnvs_ dnvs_))))

;;; The pointwise operations, scalars the ring view of CC (CC-FN-MODULE's and SECT-MODULE's layout):
;;; [SCAL, VEC, VADD, VZERO, VNEG, ACT] with VNEG = SECT-CSCALE by -1, ACT = SECT-CSCALE.
(def-functoid 'DINT-MODULE '(dnvh_ dnvm_)
  '(LIST (NORMED-FIELD-AS-COMMUTATIVE-RING CC-NORMED-FIELD)
         (DINT-SECT dnvh_ dnvm_)
         (VNB-LAMBDA (LIST dnvs_ dnvt_) (CARTESIAN (DINT-SECT dnvh_ dnvm_) (DINT-SECT dnvh_ dnvm_))
           (SECT-ADD (PTS dnvh_) (FIBRE dnvh_) dnvs_ dnvt_))
         (SECT-ZERO (PTS dnvh_) (FIBRE dnvh_))
         (VNB-LAMBDA dnvs_ (DINT-SECT dnvh_ dnvm_) (SECT-CSCALE (PTS dnvh_) (FIBRE dnvh_) (- 1) dnvs_))
         (VNB-LAMBDA (LIST dnvc_ dnvs_) (CARTESIAN CC (DINT-SECT dnvh_ dnvm_))
           (SECT-CSCALE (PTS dnvh_) (FIBRE dnvh_) dnvc_ dnvs_))))

;;; Book (10.2): <phi | psi> = int <phi(x) | psi(x)>_{H(x)} dmu(x), the COMPLEX-INTEGRAL (complex-measure.scm:
;;; int u = int Re u + i int Im u) of the function SECT-IP(X, H, phi, psi) = x |-> <phi(x)|psi(x)>.
(def-functoid 'DINT-FORM '(dnvh_ dnvm_)
  '(VNB-LAMBDA (LIST dnvs_ dnvt_) (CARTESIAN (DINT-SECT dnvh_ dnvm_) (DINT-SECT dnvh_ dnvm_))
     (COMPLEX-INTEGRAL (PTS dnvh_) (SIGMA dnvh_) dnvm_ (SECT-IP (PTS dnvh_) (FIBRE dnvh_) dnvs_ dnvt_))))

;;; The semi-inner-product space of the sections (the script structure; LP-SEMINORMED's place).
(def-functoid 'DINT-SIP '(dnvh_ dnvm_)
  '(MODULE-WITH-FORM (DINT-MODULE dnvh_ dnvm_) (DINT-FORM dnvh_ dnvm_)))

;;; Its equality: equality mu-almost everywhere, a setoid (LP-AE-SETOID's place).
(def-functoid 'DINT-AE-SETOID '(dnvh_ dnvm_)
  '(AE-SETOID (PTS dnvh_) (SIGMA dnvh_) dnvm_ (DINT-SECT dnvh_ dnvm_)))

;;; ==================================================================================================
;;; 3. THE BOLD LEVEL: the classes and the Hilbert space.

(def-functoid 'DINT-CLASS '(dnvh_ dnvm_ dnvs_)
  '(CLASS (DINT-AE-SETOID dnvh_ dnvm_) dnvs_))

(def-functoid 'DINT-CLASSES '(dnvh_ dnvm_)
  '(QUOTIENT (DINT-AE-SETOID dnvh_ dnvm_)))

(def-functoid 'DINT-HILBERT '(dnvh_ dnvm_)
  '(FORM-QUOTIENT (DINT-MODULE dnvh_ dnvm_) (DINT-FORM dnvh_ dnvm_)))

;;; ==================================================================================================
;;; 4. FOR BUNDLE D-2 (definitions only; no theorem in D-1).
;;;
;;; The operator L^2_mu(T(*)) induced by a family T(x) : H(x) -> K(x) over the same base (the notes s.2,
;;; decided 2026-12-17: "L^2_mu(T(*)) is the operator induced on L^2; M(f) = L^2_mu(f(*))"):
;;; [s] |-> [T(*) s], T(*) s = SECT-APPLY(X, T, s), defined on the classes by DESCEND (setoid.scm).  The
;;; theorems carry what makes it a bounded operator: IS-MHB-HOM(h, k, T) and sup_x ||T(x)|| < inf (for 10.10:
;;; IS-MHB-UNITARY-HOM).
(def-functoid 'DINT-OP '(dnvh_ dnvk_ dnvm_ dnvtt_)
  '(DESCEND (DINT-AE-SETOID dnvh_ dnvm_)
     (VNB-LAMBDA dnvs_ (DINT-SECT dnvh_ dnvm_) (DINT-CLASS dnvk_ dnvm_ (SECT-APPLY (PTS dnvh_) dnvtt_ dnvs_)))))

;;; Def. 10.9: (M(f) psi)(x) = f(x) psi(x), for f in M^b(X): the operator induced by the family f(*) of
;;; multiplications (MULT-FAMILY, mhb-vocab.scm).
(def-functoid 'DINT-MULT '(dnvh_ dnvm_ dnvf_)
  '(DINT-OP dnvh_ dnvh_ dnvm_ (MULT-FAMILY (PTS dnvh_) (FIBRE dnvh_) dnvf_)))

;;; The multiplication representation M of M^b(X) = BMEAS(X, A) (ba-spec-vocab.scm), as the map
;;; IS-SPECTRAL-HOMOMORPHISM takes (Cor. 10.13).
(def-functoid 'DINT-MREP '(dnvh_ dnvm_)
  '(VNB-LAMBDA dnvf_ (BMEAS (PTS dnvh_) (SIGMA dnvh_)) (DINT-MULT dnvh_ dnvm_ dnvf_)))

;;; Def. 4.26: a basic measure for pi : M^b(X) -> L(v) is a FINITE measure mu on (om, ca) such that, for
;;; every E in ca, mu(E) = 0 iff pi(1_E) = 0.  The book states it for an MVOP (Def. 4.22), which the tree
;;; does not define; the clause reads only pi(1_E), and the theorems carry IS-SPECTRAL-HOMOMORPHISM (a
;;; spectral homomorphism is an MVOP), as Cor. 10.13 uses it.
(def-predicate 'IS-BASIC-MEASURE '(dnvo_ dnva_ dnvv_ dnvp_ dnvm_)
  '(AND (IS-FINITE-MEASURE dnvo_ dnva_ dnvm_)
        (FORALL dnve_ (IMPLIES (IN dnve_ dnva_)
          (IFF (= (dnvm_ dnve_) 0)
               (= (dnvp_ (INDICATOR dnvo_ dnve_)) (BOP-ZERO dnvv_ dnvv_)))))))

;;; ==================================================================================================
;;; Notation.  The TeX follows the printer's rule of 2026-12-15 (BOLDSPACE): \mathcal{L} for the sections before
;;; identification a.e., set and structure alike; \mathbf{L} for the classes, set and Hilbert space alike.
;;; A bundle prints as itself (MSECT prints \Gamma(h), MHB-RESTRICT \mathbf{1}_Y h): \mathbf{L}^2_\mu(h) is the
;;; book's L^2_\mu(H(*)).
(notation! 'SECT-ZERO-EXT 'kind 'functoid 'arity 4
           'english "the extension of the section $4 of $2 on $3 by zero to $1"
           'tex "{$4}^{0}")
(notation! 'DINT-SECT 'kind 'functoid 'arity 2
           'english "the measurable sections of $1 whose norm is square-integrable with respect to $2"
           'tex "\\mathcal{L}^{2}_{$2}({$1})")
(notation! 'DINT-MODULE 'kind 'functoid 'arity 2
           'english "the vector space of the square-integrable measurable sections of $1 with respect to $2"
           'tex "\\mathcal{L}^{2}_{$2}({$1})")
(notation! 'DINT-FORM 'kind 'functoid 'arity 2
           'english "the form (phi, psi) |-> integral of <phi(x)|psi(x)> with respect to $2 on the sections of $1"
           'tex "\\langle \\cdot \\mid \\cdot \\rangle_{\\mathcal{L}^{2}_{$2}({$1})}")
(notation! 'DINT-SIP 'kind 'functoid 'arity 2
           'english "the semi-inner-product space of the square-integrable measurable sections of $1 with respect to $2"
           'tex "\\mathcal{L}^{2}_{$2}({$1})")
(notation! 'DINT-AE-SETOID 'kind 'functoid 'arity 2
           'english "the square-integrable measurable sections of $1 under equality almost everywhere with respect to $2"
           'tex "(\\mathcal{L}^{2}_{$2}({$1}), =_{\\mathrm{a.e.}})")
(notation! 'DINT-CLASS 'kind 'functoid 'arity 3
           'english "the class of $3 in the direct integral of $1 with respect to $2"
           'tex "[{$3}]")
(notation! 'DINT-CLASSES 'kind 'functoid 'arity 2
           'english "the classes modulo equality almost everywhere of the square-integrable measurable sections of $1 with respect to $2"
           'tex "\\mathbf{L}^{2}_{$2}({$1})")
(notation! 'DINT-HILBERT 'kind 'functoid 'arity 2
           'english "the direct integral of $1 with respect to $2"
           'tex "\\mathbf{L}^{2}_{$2}({$1})")
(notation! 'DINT-OP 'kind 'functoid 'arity 4
           'english "the operator induced by $4 from the direct integral of $1 to that of $2 with respect to $3"
           'tex "\\mathbf{L}^{2}_{$3}({$4}(*))")
(notation! 'DINT-MULT 'kind 'functoid 'arity 3
           'english "the multiplication by $3 on the direct integral of $1 with respect to $2"
           'tex "M({$3})")
(notation! 'DINT-MREP 'kind 'functoid 'arity 2
           'english "the multiplication representation on the direct integral of $1 with respect to $2"
           'tex "M")
(notation! 'IS-BASIC-MEASURE 'kind 'predicate 'arity 5
           'english "$5 is a basic measure for $4")
