;;; dint-maps-b-vocab.scm -- DIRECT INTEGRALS, the maps of Prop. 10.14 and Prop. 10.15 of Thayer, "Operadores"
;;; (docs/th-main.pdf, ch. 10, section 10.2, pp. 301-303).  Agent CH10-D4 (bundle D-4), 2026-12-24.  DEFINITIONS
;;; ONLY: no proof, no support, no axiom.  The theorems are in theorem-library/dint-density.scm (10.14) and
;;; theorem-library/dint-dsum.scm (10.15).  Design: scratchpad/ch10-e/e1/DESIGN-10-2.md, block 14, and its
;;; question Q5 (the choice-free direction of W), approved by the user 2026-12-23.
;;;
;;; DESTINATION: structure-library/dint-maps-b-vocab.scm, right after structure-library/dint-vocab.
;;; Library: operator-algebras.  Load window: after dint-vocab (DINT-SECT, DINT-AE-SETOID, DINT-CLASS,
;;; DINT-HILBERT), mhb-vocab (SECT-SCALE, MHB-DSUM), ba-hsd-vocab (HILBERT-DSUM), setoid (DESCEND), bijection
;;; (INVERSE-BIJ), real-powers (SQRT).  Nothing is cited.
;;;
;;; THE CONVENTIONS are those of dint-vocab.scm: h is a measurable Hilbert bundle, X = PTS h, A = SIGMA h,
;;; H(*) = FIBRE h; measures on (X, A); [s] = DINT-CLASS(h, mu, s); a map of classes is a DESCEND of a map of
;;; square-integrable sections (as DINT-OP).
;;;
;;;   DINT-DENSITY-MAP(h, k, nu, mu, g)   Prop. 10.14, T(*): [psi]_nu |-> [sqrt(g) . psi]_mu, from the classes
;;;                     of h for nu to the classes of k for mu.  g is the Radon-Nikodym derivative dnu/dmu
;;;                     (IS-RN-DERIVATIVE(X, A, nu, mu, g)), finite-valued in the theorems.  The target bundle k is
;;;                     a parameter, as in DINT-OP(h, k, mu, T): with k = h the map is the book's isometry
;;;                     L^2_nu(H(*)) -> L^2_mu(H(*)); with k = MHB-RESTRICT(h, {g > 0}) (the 1_Y form, decision 3)
;;;                     it is the book's isomorphism L^2_nu(H(*)) -> L^2_mu(H(*)|Y).  The two codomains are
;;;                     different sets of classes (a class of 1_Y H(*) holds only sections that vanish off Y), so
;;;                     one map with a fixed codomain cannot carry both statements.
;;;   DINT-DSUM-SPLIT(om, ca, ix, hbs, mu)   Prop. 10.15, the choice-free direction (design Q5):
;;;                     [eta] |-> ([eta_i])_{i in ix}, eta_i(x) the coordinate i of eta(x) in the direct sum of the
;;;                     H_i(x), from L^2_mu(sum_i H_i(*)) to sum_i L^2_mu(H_i(*)).
;;;   DINT-DSUM-MAP(om, ca, ix, hbs, mu)     Prop. 10.15, W: the inverse of DINT-DSUM-SPLIT (INVERSE-BIJ, the tree's
;;;                     inverse of a bijection: the CHOICE of the one preimage).  That DINT-DSUM-SPLIT is a
;;;                     bijection, that W is unitary and the book's formula for W are theorems (dint-dsum.scm).
;;;
;;; BINDERS: dq4v?_ (dq4vh_ dq4vk_ bundles, dq4vn_ dq4vm_ measures, dq4vg_ a density, dq4vs_ a section, dq4vx_ a
;;; point, dq4vo_ a set of points, dq4va_ a sigma-algebra, dq4vi_ an index set, dq4vb_ a family of bundles,
;;; dq4vj_ an index), used by no other file.

;;; Prop. 10.14: (T(*) psi)(x) = sqrt(g(x)) psi(x); psi is square-integrable for nu, T(*) psi for mu.
(def-functoid 'DINT-DENSITY-MAP '(dq4vh_ dq4vk_ dq4vn_ dq4vm_ dq4vg_)
  '(DESCEND (DINT-AE-SETOID dq4vh_ dq4vn_)
     (VNB-LAMBDA dq4vs_ (DINT-SECT dq4vh_ dq4vn_)
       (DINT-CLASS dq4vk_ dq4vm_
         (SECT-SCALE (PTS dq4vh_) (FIBRE dq4vh_) (VNB-LAMBDA dq4vx_ (PTS dq4vh_) (SQRT (dq4vg_ dq4vx_))) dq4vs_)))))

;;; Prop. 10.15, the choice-free direction: the class of eta goes to the family of the classes of its coordinates
;;; x |-> eta(x)(i), each a square-integrable measurable section of H_i(*).
(def-functoid 'DINT-DSUM-SPLIT '(dq4vo_ dq4va_ dq4vi_ dq4vb_ dq4vm_)
  '(DESCEND (DINT-AE-SETOID (MHB-DSUM dq4vo_ dq4va_ dq4vi_ dq4vb_) dq4vm_)
     (VNB-LAMBDA dq4vs_ (DINT-SECT (MHB-DSUM dq4vo_ dq4va_ dq4vi_ dq4vb_) dq4vm_)
       (VNB-LAMBDA dq4vj_ dq4vi_
         (DINT-CLASS (dq4vb_ dq4vj_) dq4vm_ (VNB-LAMBDA dq4vx_ dq4vo_ ((dq4vs_ dq4vx_) dq4vj_)))))))

;;; Prop. 10.15, W = (DINT-DSUM-SPLIT)^{-1}: sum_i L^2_mu(H_i(*)) -> L^2_mu(sum_i H_i(*)).
(def-functoid 'DINT-DSUM-MAP '(dq4vo_ dq4va_ dq4vi_ dq4vb_ dq4vm_)
  '(INVERSE-BIJ (DINT-DSUM-SPLIT dq4vo_ dq4va_ dq4vi_ dq4vb_ dq4vm_)
     (VEC (DINT-HILBERT (MHB-DSUM dq4vo_ dq4va_ dq4vi_ dq4vb_) dq4vm_))
     (VEC (HILBERT-DSUM dq4vi_ (VNB-LAMBDA dq4vj_ dq4vi_ (DINT-HILBERT (dq4vb_ dq4vj_) dq4vm_))))))

;;; ==================================================================================================
;;; Notation (BOLDSPACE, as dint-vocab.scm: \mathbf{L}^2 for the classes).
(notation! 'DINT-DENSITY-MAP 'kind 'functoid 'arity 5
           'english "the map [psi] |-> [sqrt($5) psi] from the direct integral of $1 with respect to $3 to that of $2 with respect to $4"
           'tex "(\\sqrt{$5}\\,\\cdot)_{\\mathbf{L}^{2}_{$3}({$1}) \\to \\mathbf{L}^{2}_{$4}({$2})}")
(notation! 'DINT-DSUM-SPLIT 'kind 'functoid 'arity 5
           'english "the map sending the class of a square-integrable section of the direct sum of $4 over $3 to the family of the classes of its coordinates, with respect to $5"
           'tex "\\pi_{{$3}}")
(notation! 'DINT-DSUM-MAP 'kind 'functoid 'arity 5
           'english "the canonical map W from the direct sum over $3 of the direct integrals of $4 to the direct integral of their direct sum, with respect to $5"
           'tex "W")
