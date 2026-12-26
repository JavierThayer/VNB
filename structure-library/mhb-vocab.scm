;;; mhb-vocab.scm -- MEASURABLE HILBERT BUNDLES: the vocabulary of section 10.1 of Thayer, "Operadores"
;;; (docs/th-main.pdf, ch. 10 "Teoria da multiplicidade", pp. 294-299).
;;; Agent CH10-A, 2026-12-21.  PHASE A: DEFINITIONS ONLY -- no proof, no support, no axiom.
;;; The user approves these before phase B proves anything on them (scratchpad/ch10-1221/DESIGN.md).
;;; Approved 2026-12-21 with choices 1-5; every phase-B change is logged in ch10-b/vocab/CHANGES.txt.
;;;
;;; DESTINATION: structure-library/mhb-vocab.scm.  Library: operator-algebras.
;;; Load window: after structure-library/padded-onb-vocab (load.scm 4831; phase B's theorems state
;;; IS-PADDED-ONB fibre by fibre), hence after
;;; ba-unitary-equiv-vocab (IS-UNITARY-OP), ba-hsd-vocab (HSD-UNION, HILBERT-DSUM), ba-ops-vocab (BOUNDED-OPS), th3a2-vocab (SUB-CIPS),
;;; complex-measure (IS-COMPLEX-MEASURABLE-FN), l2-families-vocab (L2-CIPS), hilbert-onb-vocab
;;; (IS-ORTHONORMAL-BASIS), hilbert-space (IS-HILBERT-SPACE), measurable-space (MEASURABLE-SPACE).
;;; The view MHB-BASE is a GENERIC def-functor view: its typing obligation is proved by the first
;;; theorem-library file after this one calling (view-typing-flush!) at its head.
;;;
;;; WHAT IS HERE (book notation on the right; X = PTS, A = SIGMA, H(*) = the family):
;;;
;;;   FAMILY-SECTIONS(om, hh)          prod H(*): the x |-> xi(x) with xi(x) in H(x)
;;;   SECT-IP(om, hh, xi, eta)         <xi | eta>_{H(*)} = x |-> <xi(x) | eta(x)>_{H(x)}
;;;   SECT-ZERO, SECT-ADD, SECT-CSCALE the vector-space operations on sections (pointwise)
;;;   SECT-SCALE(om, hh, f, xi)        f . xi, f : X -> CC  (Obs. 10.2 (b); M(f) xi)
;;;   GEN-SECTIONS(om, ca, hh, d)      { xi in prod H(*) : <xi | d_k>_{H(*)} measurable for all k }
;;;   IS-TOTAL-AT(hh, d, x)            { d_k(x) : k in NN } is total in H(x)  (orthogonal complement 0)
;;;   IS-GENERATING-SEQ(om, ca, hh, gam, d)   d : NN -> gam generates gam (Def. 10.1 (ii))
;;;   MEASURABLE-HILBERT-BUNDLE        Def. 10.1: the STRUCTURE [PTS, SIGMA, FIBRE, MSECT]
;;;       PTS(h)      X                 SIGMA(h)    the sigma-algebra of X
;;;       FIBRE(h)    H(*), x |-> H(x)  MSECT(h)    Gamma(H(*)), the measurable sections (the carrier)
;;;   IS-HOM-MEASURABLE-HILBERT-BUNDLE(h, k, Phi)   the default arrows: Phi : Gamma(H) -> Gamma(K), same
;;;                                    base, additive, M(X)-homogeneous, bounded by a measurable c >= 0
;;;   MHB-UNITARY                      a second category: the arrows that are bijections onto Gamma(K) and
;;;                                    preserve the M(X)-valued inner product (IS-MHB-UNITARY-ARROW)
;;;   MHB-BASE(h)                      X as a MEASURABLE-SPACE (a view: forget FIBRE and MSECT)
;;;   FRAME-AT(e, x)                   k |-> e_k(x), the values of a sequence of sections at x
;;;   IS-PRE-ORTHOFRAME(h, e)          (e_k) is a pre-orthonormal frame (notes s.4, the literal items):
;;;                                    e : NN -> Gamma; (i) <e_k(x) | e_k(x)> = 0 or 1; (ii) i /= j =>
;;;                                    <e_i(x) | e_j(x)> = 0; (iii) e generates Gamma (IS-GENERATING-SEQ)
;;;   IS-ORTHOFRAME(h, e)              (e_k) is an orthonormal frame: also e_k(x) = 0 => e_j(x) = 0, j > k
;;;   DIM-INDEX(m)                     { j in NN : j < m }, m in NN or POS-INF  (the basis indices)
;;;   HAS-HILBERT-DIM(v, m)            dim v = m: v has an orthonormal basis indexed by DIM-INDEX(m)
;;;   ELL2(m), ELL2-UNIT(m, j)         l2(m) (l2(0) = {0}) and its canonical vector e_j (0 when j >= m)
;;;   IS-DIMENSION-FUNCTION(om, ca, dm)   dm : X -> NN u {POS-INF} with measurable level sets X_k
;;;   CANON-FAMILY, CANON-FRAME, CANON-BUNDLE(om, ca, dm)   Ex. 10.3: C(*), (u_j), the canonical bundle
;;;   MHB-RESTRICT(h, y)               Ex. 10.5: H(*) | Y = 1_Y H(*), zero fibres off Y, base X
;;;   MHB-DSUM-FAMILY, MHB-DSUM(om, ca, ix, hbs)   Ex. 10.5: the direct sum (+)_{i in I} H_i(*)
;;;   SECT-APPLY(om, tt, xi)           T(*) xi = x |-> T(x)(xi(x))
;;;   MULT-FAMILY(om, hh, f)           f(*): the family of multiplications by f(x)
;;;   IS-MHB-HOM(h, k, tt)             Ex. 10.5: T(*) is a homomorphism H(*) -> K(*)
;;;   IS-MHB-UNITARY-HOM(h, k, tt)     ... with every T(x) unitary
;;;
;;; INDEXING.  Frames and generating sequences are indexed by NN from 0: the book's u_1, ..., u_k are
;;; e_0, ..., e_{k-1} here, and l2(k) has the basis indices DIM-INDEX(k) = {0, ..., k-1}.
;;;
;;; Parameters: mhom_ (points), mhca_ (sigma-algebra), mhhh_ (family), mhxi_ mhet_ (sections), mhd_
;;; mhe_ (sequences of sections), mhga_ (a set of sections), mhpt_ (a point), mhc_ (a scalar), mhf_ (a
;;; function), mhm_ (a dimension), mhj_ (an index), mhdm_ (a dimension function), mhv_ (a Hilbert space),
;;; mhh_ mhk_ (bundles), mhy_ (a set of points), mhix_ (an index set), mhbs_ (a family of bundles),
;;; mhtt_ (a family of operators).  Bound names: mhb?_ and mhuk_, used by no other file.  The arrows
;;; (declare-hom!, declare-category!) are stated over rdma_ rdmb_ (bundles) and rdmf_ (a map of sections),
;;; with the bound names rdms_ rdmt_ (sections), rdmg_ (a function), rdmc_ (a bound), rdmx_ (a point),
;;; used by no other file.

;;; ==================================================================================================
;;; 1. THE FAMILY H(*) AND ITS SECTIONS.  A family of Hilbert spaces over a set om is a term hh with
;;; hh(x) a Hilbert space for every x in om (as in ba-hsd-vocab: the theorems carry the typing).
;;; HSD-UNION(om, hh) is the union of the carriers VEC(hh(x)), x in om.

(def-functoid 'FAMILY-SECTIONS '(mhom_ mhhh_)
  '(SEP mhbz_ (FUN mhom_ (HSD-UNION mhom_ mhhh_))
     (FORALL mhbx_ (IMPLIES (IN mhbx_ mhom_) (IN (mhbz_ mhbx_) (VEC (mhhh_ mhbx_)))))))

(def-functoid 'SECT-IP '(mhom_ mhhh_ mhxi_ mhet_)
  '(VNB-LAMBDA mhbx_ mhom_ ((IP (mhhh_ mhbx_)) (mhxi_ mhbx_) (mhet_ mhbx_))))

(def-functoid 'SECT-ZERO '(mhom_ mhhh_)
  '(VNB-LAMBDA mhbx_ mhom_ (VZERO (mhhh_ mhbx_))))

(def-functoid 'SECT-ADD '(mhom_ mhhh_ mhxi_ mhet_)
  '(VNB-LAMBDA mhbx_ mhom_ ((VADD (mhhh_ mhbx_)) (mhxi_ mhbx_) (mhet_ mhbx_))))

(def-functoid 'SECT-CSCALE '(mhom_ mhhh_ mhc_ mhxi_)
  '(VNB-LAMBDA mhbx_ mhom_ ((ACT (mhhh_ mhbx_)) mhc_ (mhxi_ mhbx_))))

(def-functoid 'SECT-SCALE '(mhom_ mhhh_ mhf_ mhxi_)
  '(VNB-LAMBDA mhbx_ mhom_ ((ACT (mhhh_ mhbx_)) (mhf_ mhbx_) (mhxi_ mhbx_))))

;;; The sections generated by a sequence d of sections: Def. 10.1 (ii), the set on the right.
(def-functoid 'GEN-SECTIONS '(mhom_ mhca_ mhhh_ mhd_)
  '(SEP mhbz_ (FAMILY-SECTIONS mhom_ mhhh_)
     (FORALL mhbk_ (IMPLIES (IN mhbk_ NN)
       (IS-COMPLEX-MEASURABLE-FN mhom_ mhca_ (SECT-IP mhom_ mhhh_ mhbz_ (mhd_ mhbk_)))))))

;;; { d_k(x) : k in NN } is TOTAL in H(x): the only vector orthogonal to every d_k(x) is 0.  In a
;;; Hilbert space this is "the closed span is everything" (the convention of IS-ORTHONORMAL-BASIS).
(def-predicate 'IS-TOTAL-AT '(mhhh_ mhd_ mhpt_)
  '(FORALL mhbv_ (IMPLIES (IN mhbv_ (VEC (mhhh_ mhpt_)))
     (IMPLIES (FORALL mhbk_ (IMPLIES (IN mhbk_ NN) (= ((IP (mhhh_ mhpt_)) mhbv_ ((mhd_ mhbk_) mhpt_)) 0)))
              (= mhbv_ (VZERO (mhhh_ mhpt_)))))))

;;; d : NN -> gam GENERATES gam (Def. 10.1 (ii), "D gera Gamma"): gam is the set of sections whose inner
;;; products with every d_k are measurable, and the values d_k(x) are total in every fibre.  The book's
;;; countable D is the range of d; a finite or empty D is padded with the zero section.
(def-predicate 'IS-GENERATING-SEQ '(mhom_ mhca_ mhhh_ mhga_ mhd_)
  '(AND (IN mhd_ (FUN NN mhga_))
   (AND (= mhga_ (GEN-SECTIONS mhom_ mhca_ mhhh_ mhd_))
        (FORALL mhbx_ (IMPLIES (IN mhbx_ mhom_) (IS-TOTAL-AT mhhh_ mhd_ mhbx_))))))

;;; ==================================================================================================
;;; 2. THE BUNDLE (Def. 10.1).  H(*) IS the structure (decided 2026-12-17): the family together with
;;; Gamma(H(*)).  The base X rides in the tuple as MEASURE-SPACE's and HOLOMORPHIC-SPACE's do, at the
;;; same slots (PTS 1, SIGMA 2: ONE NAME, ONE SLOT), because measurability needs the sigma-algebra.
;;;
;;; SLOTS.  The CARRIER is MSECT, the set Gamma of measurable sections: the elements a map of bundles
;;; moves are sections.  PTS is a `constant' set and SIGMA a `family' of subsets of it.  No slot kind of
;;; declare-structure is "a family of structures indexed by a set": FIBRE is an `op' PTS -> SET and a law
;;; says each value is a Hilbert space.  A law places Gamma within the sections, MSECT(s) in
;;; POWER(FAMILY-SECTIONS(PTS s, FIBRE s)).
;;;
;;; ARROWS.  (own-hom) and declare-hom! below.  An arrow h -> k is ONE map Phi : Gamma(H) -> Gamma(K) of
;;; the carrier, over the same base (PTS and SIGMA equal), additive, homogeneous over the complex
;;; measurable functions M(X) (Phi(f . s) = f . Phi(s)), and bounded: ||Phi(s)(x)|| <= c(x) ||s(x)|| for a
;;; measurable real c >= 0.  The category MHB-UNITARY (declare-category! below) has as arrows the arrows
;;; that are bijections onto Gamma(K) and preserve the M(X)-valued inner product.  The book's form of a
;;; homomorphism, a family T(x) of bounded fibre operators mapping Gamma(H) into Gamma(K), is the predicate
;;; IS-MHB-HOM (section 6).
;;;
;;; LAWS: Gamma is a set of sections; X is a measurable space; every fibre is a Hilbert space; Gamma is a
;;; vector subspace of the sections; (i) inner products of measurable sections are measurable; (ii) some
;;; sequence generates Gamma.  Separability of the fibres is NOT a law: (ii) implies it.
(declare-structure MEASURABLE-HILBERT-BUNDLE
  (instance-var s)
  (own-hom)                                  ; declare-hom!, below
  (constant PTS SET)
  (family SIGMA PTS)
  (op FIBRE PTS SET)
  (carriers MSECT)
  (law (IN (MSECT s) (POWER (FAMILY-SECTIONS (PTS s) (FIBRE s)))))
  (law (IS-SIGMA-ALGEBRA (PTS s) (SIGMA s)))
  (law (FORALL mhbx_ (IMPLIES (IN mhbx_ (PTS s)) (IS-HILBERT-SPACE ((FIBRE s) mhbx_)))))
  ;; Gamma is a vector space: the zero section, sums, constant multiples
  (law (IN (SECT-ZERO (PTS s) (FIBRE s)) (MSECT s)))
  (law (FORALL mhba_ (IMPLIES (IN mhba_ (MSECT s)) (FORALL mhbb_ (IMPLIES (IN mhbb_ (MSECT s))
         (IN (SECT-ADD (PTS s) (FIBRE s) mhba_ mhbb_) (MSECT s)))))))
  (law (FORALL mhbc_ (IMPLIES (IN mhbc_ CC) (FORALL mhba_ (IMPLIES (IN mhba_ (MSECT s))
         (IN (SECT-CSCALE (PTS s) (FIBRE s) mhbc_ mhba_) (MSECT s)))))))
  ;; (i)
  (law (FORALL mhba_ (IMPLIES (IN mhba_ (MSECT s)) (FORALL mhbb_ (IMPLIES (IN mhbb_ (MSECT s))
         (IS-COMPLEX-MEASURABLE-FN (PTS s) (SIGMA s) (SECT-IP (PTS s) (FIBRE s) mhba_ mhbb_)))))))
  ;; (ii)
  (law (FORSOME mhbd_ (AND (IN mhbd_ (FUN NN (MSECT s)))
         (IS-GENERATING-SEQ (PTS s) (SIGMA s) (FIBRE s) (MSECT s) mhbd_)))))

;;; THE DEFAULT ARROWS.  IS-MEASURABLE-HILBERT-BUNDLE of both ends and Phi in FUN(MSECT a, MSECT b) are
;;; supplied by declare-hom!; the body states the base, additivity, homogeneity over the complex measurable
;;; functions of the base (typed as the tree types them: in FUN(PTS a, CC) and IS-COMPLEX-MEASURABLE-FN),
;;; and the bound by a measurable real function, in the fibre norm IP-NORM (as BOUNDED-OPS states it).
(declare-hom! 'MEASURABLE-HILBERT-BUNDLE '(rdma_ rdmb_ rdmf_)
  '(AND (= (PTS rdma_) (PTS rdmb_))
   (AND (= (SIGMA rdma_) (SIGMA rdmb_))
   (AND (FORALL rdms_ (IMPLIES (IN rdms_ (MSECT rdma_)) (FORALL rdmt_ (IMPLIES (IN rdmt_ (MSECT rdma_))
          (= (rdmf_ (SECT-ADD (PTS rdma_) (FIBRE rdma_) rdms_ rdmt_))
             (SECT-ADD (PTS rdmb_) (FIBRE rdmb_) (rdmf_ rdms_) (rdmf_ rdmt_)))))))
   (AND (FORALL rdmg_ (IMPLIES (IN rdmg_ (FUN (PTS rdma_) CC))
          (IMPLIES (IS-COMPLEX-MEASURABLE-FN (PTS rdma_) (SIGMA rdma_) rdmg_)
            (FORALL rdms_ (IMPLIES (IN rdms_ (MSECT rdma_))
              (= (rdmf_ (SECT-SCALE (PTS rdma_) (FIBRE rdma_) rdmg_ rdms_))
                 (SECT-SCALE (PTS rdmb_) (FIBRE rdmb_) rdmg_ (rdmf_ rdms_))))))))
        (FORSOME rdmc_ (AND (IN rdmc_ (FUN (PTS rdma_) RR))
          (AND (IS-REAL-MEASURABLE-FN (PTS rdma_) (SIGMA rdma_) rdmc_)
          (AND (FORALL rdmx_ (IMPLIES (IN rdmx_ (PTS rdma_)) (<= 0 (rdmc_ rdmx_))))
               (FORALL rdms_ (IMPLIES (IN rdms_ (MSECT rdma_)) (FORALL rdmx_ (IMPLIES (IN rdmx_ (PTS rdma_))
                 (<= (IP-NORM ((FIBRE rdmb_) rdmx_) ((rdmf_ rdms_) rdmx_))
                     (* (rdmc_ rdmx_) (IP-NORM ((FIBRE rdma_) rdmx_) (rdms_ rdmx_)))))))))))))))))
(notation! 'IS-HOM-MEASURABLE-HILBERT-BUNDLE 'kind 'predicate 'arity 3
           'english "$3 is a homomorphism of measurable Hilbert bundles from $1 to $2")

;;; THE UNITARY CATEGORY.  An arrow is a default arrow that is a bijection onto Gamma(K) and preserves the
;;; M(X)-valued inner product: <Phi s | Phi t>_{K(*)} = <s | t>_{H(*)} as functions on X.  Its identity,
;;; composition and hom-set laws are theorems (category-obligations-audit).
(declare-category! 'MHB-UNITARY 'MEASURABLE-HILBERT-BUNDLE '(rdma_ rdmb_ rdmf_)
  '(AND (IS-HOM-MEASURABLE-HILBERT-BUNDLE rdma_ rdmb_ rdmf_)
   (AND (IN rdmf_ (BIJECTION (MSECT rdma_) (MSECT rdmb_)))
        (FORALL rdms_ (IMPLIES (IN rdms_ (MSECT rdma_)) (FORALL rdmt_ (IMPLIES (IN rdmt_ (MSECT rdma_))
          (= (SECT-IP (PTS rdmb_) (FIBRE rdmb_) (rdmf_ rdms_) (rdmf_ rdmt_))
             (SECT-IP (PTS rdma_) (FIBRE rdma_) rdms_ rdmt_)))))))))
(notation! 'IS-MHB-UNITARY-ARROW 'kind 'predicate 'arity 3
           'english "$3 is a unitary map of measurable Hilbert bundles from $1 to $2")
(notation! 'HOM-MHB-UNITARY 'kind 'functoid 'arity 2
           'english "the unitary maps of measurable Hilbert bundles from $1 to $2")

;;; The base X as a measurable space: forget FIBRE and MSECT.  "H(*) over X" is MHB-BASE(h) = X.  The view
;;; is not free (the hom is declared; PTS is a constant), so no -functorial theorem is generated; on arrows,
;;; theorem-library/mhb-sections proves mhb-base-on-arrows: the base of an arrow h -> k is ID-FUN(PTS h), an
;;; arrow MHB-BASE(h) -> MHB-BASE(k) of measurable spaces.
(def-functor 'MHB-BASE
  'MEASURABLE-HILBERT-BUNDLE '(PTS SIGMA)
  'MEASURABLE-SPACE          '(PTS SIGMA))

;;; ==================================================================================================
;;; 3. FRAMES (notes-74, decided 2026-12-21).  A pre-orthonormal frame (pre-orthoframe) is a sequence
;;; (e_k)_{k in NN} of measurable sections with (i) ||e_k(x)|| = 0 or 1, (ii) <e_i(x) | e_j(x)> = 0 for
;;; i /= j, (iii) (e_k) generates Gamma in the sense of Def. 10.1 (ii).
;;;
;;; THE USER'S LITERAL CLAUSES (choice 1 of the approval, 2026-12-21).  (i) is stated on the square of
;;; the norm, <e_k(x) | e_k(x)> = 0 or 1 (the same condition: the norm is 0 or 1 exactly when its
;;; square is); (ii) for every pair of distinct indices; (iii) is IS-GENERATING-SEQ itself (e : NN ->
;;; Gamma, Gamma = GEN-SECTIONS(e), the values total at every x).  "k |-> e_k(x) is a padded orthonormal
;;; basis of H(x) at every x" -- IS-PADDED-ONB(H(x), NN, FRAME-AT(e, x)) -- is a THEOREM of phase B, through
;;; which padded-onb's expansion, Parseval and support theorems apply fibre by fibre.

;;; The values of a sequence of sections at a point: k |-> e_k(x).
(def-functoid 'FRAME-AT '(mhe_ mhpt_)
  '(VNB-LAMBDA mhbk_ NN ((mhe_ mhbk_) mhpt_)))

(def-predicate 'IS-PRE-ORTHOFRAME '(mhh_ mhe_)
  '(AND (IN mhe_ (FUN NN (MSECT mhh_)))
   (AND (FORALL mhbx_ (IMPLIES (IN mhbx_ (PTS mhh_))
          (FORALL mhbk_ (IMPLIES (IN mhbk_ NN)
            (OR (= ((IP ((FIBRE mhh_) mhbx_)) ((mhe_ mhbk_) mhbx_) ((mhe_ mhbk_) mhbx_)) 0)
                (= ((IP ((FIBRE mhh_) mhbx_)) ((mhe_ mhbk_) mhbx_) ((mhe_ mhbk_) mhbx_)) 1))))))
   (AND (FORALL mhbx_ (IMPLIES (IN mhbx_ (PTS mhh_))
          (FORALL mhbi_ (IMPLIES (IN mhbi_ NN) (FORALL mhbj_ (IMPLIES (IN mhbj_ NN)
            (IMPLIES (NOT (= mhbi_ mhbj_))
              (= ((IP ((FIBRE mhh_) mhbx_)) ((mhe_ mhbi_) mhbx_) ((mhe_ mhbj_) mhbx_)) 0))))))))
        (IS-GENERATING-SEQ (PTS mhh_) (SIGMA mhh_) (FIBRE mhh_) (MSECT mhh_) mhe_)))))

;;; An orthonormal frame (orthoframe): a pre-orthoframe whose zeros come last at every point.
;;; The book's "base ortonormal do fibrado" (after Cor. 10.7); Prop. 10.6 says one exists.
(def-predicate 'IS-ORTHOFRAME '(mhh_ mhe_)
  '(AND (IS-PRE-ORTHOFRAME mhh_ mhe_)
        (FORALL mhbk_ (IMPLIES (IN mhbk_ NN) (FORALL mhbx_ (IMPLIES (IN mhbx_ (PTS mhh_))
          (IMPLIES (= ((mhe_ mhbk_) mhbx_) (VZERO ((FIBRE mhh_) mhbx_)))
            (FORALL mhbj_ (IMPLIES (IN mhbj_ NN) (IMPLIES (< mhbk_ mhbj_)
              (= ((mhe_ mhbj_) mhbx_) (VZERO ((FIBRE mhh_) mhbx_)))))))))))))

;;; ==================================================================================================
;;; 4. DIMENSION.  m ranges over NN u {POS-INF}; DIM-INDEX(POS-INF) = NN (every natural is below POS-INF).

(def-functoid 'DIM-INDEX '(mhm_)
  '(SEP mhbj_ NN (< mhbj_ mhm_)))

(def-predicate 'HAS-HILBERT-DIM '(mhv_ mhm_)
  '(FORSOME mhbe_ (AND (IN mhbe_ (FUN (DIM-INDEX mhm_) (VEC mhv_)))
                       (IS-ORTHONORMAL-BASIS mhv_ (DIM-INDEX mhm_) mhbe_))))

;;; ==================================================================================================
;;; 5. THE CANONICAL BUNDLE (Ex. 10.3).  The measurable partition {X_k}, k in {0, 1, ..., POS-INF}, is
;;; given by its DIMENSION FUNCTION dm (X_k = { x : dm(x) = k }); C(x) = l2(dm(x)); the canonical frame
;;; u_j(x) = e_j in l2(dm(x)), which is 0 when j >= dm(x); Gamma(C) is generated by (u_j).

(def-functoid 'ELL2 '(mhm_)
  '(L2-CIPS (DIM-INDEX mhm_)))

(def-functoid 'ELL2-UNIT '(mhm_ mhj_)
  '(VNB-LAMBDA mhuk_ (DIM-INDEX mhm_) (IF (= mhuk_ mhj_) 1 0)))

(def-predicate 'IS-DIMENSION-FUNCTION '(mhom_ mhca_ mhdm_)
  '(AND (IN mhdm_ (FUN mhom_ (UNION NN (SINGLETON POS-INF))))
        (FORALL mhbm_ (IMPLIES (IN mhbm_ (UNION NN (SINGLETON POS-INF)))
          (IN (SEP mhbx_ mhom_ (= (mhdm_ mhbx_) mhbm_)) mhca_)))))

(def-functoid 'CANON-FAMILY '(mhom_ mhdm_)
  '(VNB-LAMBDA mhbx_ mhom_ (ELL2 (mhdm_ mhbx_))))

(def-functoid 'CANON-FRAME '(mhom_ mhdm_)
  '(VNB-LAMBDA mhbk_ NN (VNB-LAMBDA mhbx_ mhom_ (ELL2-UNIT (mhdm_ mhbx_) mhbk_))))

(def-functoid 'CANON-BUNDLE '(mhom_ mhca_ mhdm_)
  '(LIST mhom_ mhca_ (CANON-FAMILY mhom_ mhdm_)
         (GEN-SECTIONS mhom_ mhca_ (CANON-FAMILY mhom_ mhdm_) (CANON-FRAME mhom_ mhdm_))))

;;; ==================================================================================================
;;; 6. OPERATIONS ON BUNDLES (Ex. 10.5).
;;;
;;; RESTRICTION (decided 2026-12-17): 1_Y H(*) has base X, fibre H(x) on Y and the ZERO SUBSPACE of H(x)
;;; off Y, so that its measurable sections are measurable sections of H(*) -- the book's second
;;; description, Gamma(R(*)) = { psi in Gamma(H(*)) : psi = 0 off Y }.

(def-functoid 'MHB-RESTRICT '(mhh_ mhy_)
  '(LIST (PTS mhh_) (SIGMA mhh_)
         (VNB-LAMBDA mhbx_ (PTS mhh_)
           (IF (IN mhbx_ mhy_)
               ((FIBRE mhh_) mhbx_)
               (SUB-CIPS ((FIBRE mhh_) mhbx_) (SINGLETON (VZERO ((FIBRE mhh_) mhbx_))))))
         (SEP mhbz_ (MSECT mhh_)
           (FORALL mhbx_ (IMPLIES (IN mhbx_ (PTS mhh_))
             (IMPLIES (NOT (IN mhbx_ mhy_)) (= (mhbz_ mhbx_) (VZERO ((FIBRE mhh_) mhbx_)))))))))

;;; DIRECT SUM of a family hbs of bundles over (om, ca), indexed by ix (countable in the theorems):
;;; E(x) = HILBERT-DSUM(ix, i |-> H_i(x)); a section xi of E has components xi(x)(i), and it is measurable
;;; when every component x |-> xi(x)(i) is a measurable section of H_i(*).  Square-summability at each
;;; x is already in xi(x) in HSD-VECS.

(def-functoid 'MHB-DSUM-FAMILY '(mhom_ mhix_ mhbs_)
  '(VNB-LAMBDA mhbx_ mhom_ (HILBERT-DSUM mhix_ (VNB-LAMBDA mhbi_ mhix_ ((FIBRE (mhbs_ mhbi_)) mhbx_)))))

(def-functoid 'MHB-DSUM '(mhom_ mhca_ mhix_ mhbs_)
  '(LIST mhom_ mhca_ (MHB-DSUM-FAMILY mhom_ mhix_ mhbs_)
         (SEP mhbz_ (FAMILY-SECTIONS mhom_ (MHB-DSUM-FAMILY mhom_ mhix_ mhbs_))
           (FORALL mhbi_ (IMPLIES (IN mhbi_ mhix_)
             (IN (VNB-LAMBDA mhbx_ mhom_ ((mhbz_ mhbx_) mhbi_)) (MSECT (mhbs_ mhbi_))))))))

;;; HOMOMORPHISMS IN THE BOOK'S FORM (Ex. 10.5): a family of fibre operators.  T(*) = (T(x))_{x in X},
;;; T(x) in L(H(x), K(x)), mapping measurable sections to measurable sections; H(*) and K(*) over the same
;;; X.  f(*) is the family of multiplications by f(x).  The arrows of the structure, maps of sections, are
;;; IS-HOM-MEASURABLE-HILBERT-BUNDLE (section 2).

(def-functoid 'SECT-APPLY '(mhom_ mhtt_ mhxi_)
  '(VNB-LAMBDA mhbx_ mhom_ ((mhtt_ mhbx_) (mhxi_ mhbx_))))

(def-functoid 'MULT-FAMILY '(mhom_ mhhh_ mhf_)
  '(VNB-LAMBDA mhbx_ mhom_
     (VNB-LAMBDA mhbv_ (VEC (mhhh_ mhbx_)) ((ACT (mhhh_ mhbx_)) (mhf_ mhbx_) mhbv_))))

(def-predicate 'IS-MHB-HOM '(mhh_ mhk_ mhtt_)
  '(AND (IS-MEASURABLE-HILBERT-BUNDLE mhh_)
   (AND (IS-MEASURABLE-HILBERT-BUNDLE mhk_)
   (AND (= (PTS mhh_) (PTS mhk_))
   (AND (= (SIGMA mhh_) (SIGMA mhk_))
   (AND (IN mhtt_ (FUN (PTS mhh_) SET))
   (AND (FORALL mhbx_ (IMPLIES (IN mhbx_ (PTS mhh_))
          (IN (mhtt_ mhbx_) (BOUNDED-OPS ((FIBRE mhh_) mhbx_) ((FIBRE mhk_) mhbx_)))))
        (FORALL mhbz_ (IMPLIES (IN mhbz_ (MSECT mhh_))
          (IN (SECT-APPLY (PTS mhh_) mhtt_ mhbz_) (MSECT mhk_)))))))))))

(def-predicate 'IS-MHB-UNITARY-HOM '(mhh_ mhk_ mhtt_)
  '(AND (IS-MHB-HOM mhh_ mhk_ mhtt_)
        (FORALL mhbx_ (IMPLIES (IN mhbx_ (PTS mhh_))
          (IS-UNITARY-OP ((FIBRE mhh_) mhbx_) ((FIBRE mhk_) mhbx_) (mhtt_ mhbx_))))))

;;; ==================================================================================================
;;; Notation -- read by wff->english / the proof reader (operators.scm).
(notation! 'IS-MEASURABLE-HILBERT-BUNDLE 'noun "measurable Hilbert bundle" 'article "a")
;; FIBRE (2026-12-24, the user: "fibre(s)"): no tex template, so the family prints as an accessor,
;; fibre(s), and the fibre at a point as the plain application fibre(s)(x).  (The template was "$1",
;; which printed the bare s for the family.)
(notation! 'FIBRE 'kind 'accessor 'arity 1 'english "the family of fibres of $1")
(notation! 'MSECT 'kind 'accessor 'arity 1 'english "the measurable sections of $1"
           'tex "\\Gamma($1)")
(notation! 'MHB-BASE 'kind 'functoid 'arity 1 'english "the base of the bundle $1")
;; no tex template: FAMILY-SECTIONS(m, h) prints \prod_{x \in m} h(x), with a bound letter that
;; occurs nowhere in m or h -- a binder, which a template cannot write (special in tex-output.scm,
;; 2026-12-24; the template was "\prod {$2}", which dropped the base m)
(notation! 'FAMILY-SECTIONS 'kind 'functoid 'arity 2 'english "the sections of the family $2 over $1")
(notation! 'SECT-IP 'kind 'functoid 'arity 4 'english "the pointwise inner product of $3 and $4 in $2"
           'tex "\\langle {$3} \\mid {$4} \\rangle_{$2}")
(notation! 'SECT-ZERO 'kind 'functoid 'arity 2 'english "the zero section of $2")
(notation! 'SECT-ADD 'kind 'functoid 'arity 4 'english "the sum of the sections $3 and $4 of $2")
(notation! 'SECT-CSCALE 'kind 'functoid 'arity 4 'english "the section $4 of $2 times the scalar $3")
(notation! 'SECT-SCALE 'kind 'functoid 'arity 4 'english "the section $4 of $2 times the function $3"
           'tex "{$3} \\cdot {$4}")
(notation! 'GEN-SECTIONS 'kind 'functoid 'arity 4
           'english "the sections of $3 whose inner products with every term of $4 are measurable")
(notation! 'IS-TOTAL-AT 'kind 'predicate 'arity 3 'english "the values at $3 of the sequence $2 are total in $1($3)")
(notation! 'IS-GENERATING-SEQ 'kind 'predicate 'arity 5 'english "the sequence $5 generates $4")
(notation! 'FRAME-AT 'kind 'functoid 'arity 2 'english "the values of $1 at $2"
           'tex "({$1}_k({$2}))_k")
(notation! 'IS-PRE-ORTHOFRAME 'kind 'predicate 'arity 2 'english "$2 is a pre-orthoframe of $1")
(notation! 'IS-ORTHOFRAME 'kind 'predicate 'arity 2 'english "$2 is an orthoframe of $1")
(notation! 'DIM-INDEX 'kind 'functoid 'arity 1 'english "the naturals below $1")
(notation! 'HAS-HILBERT-DIM 'kind 'predicate 'arity 2 'english "$1 has Hilbert dimension $2"
           'tex "\\dim {$1} = {$2}")
(notation! 'ELL2 'kind 'functoid 'arity 1 'english "l2($1)" 'tex "\\ell^2({$1})")
(notation! 'ELL2-UNIT 'kind 'functoid 'arity 2 'english "the canonical vector $2 of l2($1)" 'tex "e_{$2}")
(notation! 'IS-DIMENSION-FUNCTION 'kind 'predicate 'arity 3
           'english "$3 is a measurable function from $1 to the naturals and infinity")
(notation! 'CANON-FAMILY 'kind 'functoid 'arity 2 'english "the canonical family of $2")
(notation! 'CANON-FRAME 'kind 'functoid 'arity 2 'english "the canonical frame of $2")
(notation! 'CANON-BUNDLE 'kind 'functoid 'arity 3 'english "the canonical bundle of the dimension function $3")
(notation! 'MHB-RESTRICT 'kind 'functoid 'arity 2 'english "the restriction of $1 to $2"
           'tex "\\mathbf{1}_{$2} {$1}")
(notation! 'MHB-DSUM-FAMILY 'kind 'functoid 'arity 3 'english "the direct sums of the fibres of the bundles $3")
(notation! 'MHB-DSUM 'kind 'functoid 'arity 4 'english "the direct sum of the bundles $4"
           'tex "\\bigoplus_{$3} {$4}")
(notation! 'SECT-APPLY 'kind 'functoid 'arity 3 'english "the section $3 transformed by $2")
(notation! 'MULT-FAMILY 'kind 'functoid 'arity 3 'english "the multiplication by $3 on $2" 'tex "{$3}(\\ast)")
(notation! 'IS-MHB-HOM 'kind 'predicate 'arity 3 'english "$3 is a homomorphism from $1 to $2")
(notation! 'IS-MHB-UNITARY-HOM 'kind 'predicate 'arity 3 'english "$3 is a unitary homomorphism from $1 to $2")
