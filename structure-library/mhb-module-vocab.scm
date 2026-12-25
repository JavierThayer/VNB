;;; mhb-module-vocab.scm -- MEASURABLE HILBERT BUNDLES AS MODULES: the module formulation of section 10.1 of
;;; Thayer, "Operadores" (docs/th-main.pdf, ch. 10, pp. 294-299), decided by the user on 2026-12-21
;;; (docs/chapter10-bundles-notes.txt s.7; scratchpad/ch10-1221/PLAN-B.md, section B-6).
;;; Agent CH10-W3B, 2026-12-22.  DEFINITIONS ONLY: no proof, no support, no axiom.
;;;
;;; DESTINATION: structure-library/mhb-module-vocab.scm, right after structure-library/mhb-vocab.  Library:
;;; operator-algebras.  The theorems are in theorem-library/mhb-module.scm.
;;;
;;; THE USER'S REMARK (s.7): a measurable bundle over (X, A) is a module E over the ring M(X) of complex
;;; measurable functions; its homomorphisms are module homomorphisms.  A Hilbert measurable bundle adds the
;;; fibres H(x) and M(X)-linear evaluations ev(x) : E -> H(x) whose image Gamma, a set of sections of H(*),
;;; satisfies Def. 10.1.  The decisions: the declare-structure MEASURABLE-HILBERT-BUNDLE stays Def. 10.1
;;; (mhb-vocab.scm); the module version is a PREDICATE on a MODULE instance whose scalar ring is M(X, A), with
;;; the ev(x) jointly injective; its homomorphisms are the generated IS-HOM-MODULE plus a bound by a
;;; measurable function.
;;;
;;; WHAT IS HERE (X = om, A = ca, H(*) = hh, E = md):
;;;
;;;   MEAS-FNS(om, ca)          M(X): the complex measurable functions on X
;;;   MEAS-FN-RING(om, ca)      M(X) as a RING instance (pointwise +, *, -, 0, 1); a commutative ring
;;;   SECT-MODULE(h)            Gamma(h) = MSECT(h) as a MODULE instance over MEAS-FN-RING(PTS h, SIGMA h):
;;;                             VADD = SECT-ADD, VZERO = SECT-ZERO, VNEG = SECT-CSCALE by -1, ACT = SECT-SCALE
;;;   SECT-EVAL(h)              the evaluations of SECT-MODULE(h): x |-> (s |-> s(x))
;;;   EV-SECTION(om, ev, e)     x |-> ev(x)(e), the section an element e of E defines
;;;   EV-IMAGE(om, hh, md, ev)  Gamma = { EV-SECTION(e) : e in VEC(E) }
;;;   EV-MAP(om, md, ev)        e |-> EV-SECTION(e), VEC(E) -> Gamma
;;;   MODULE-BUNDLE(md, om, ca, hh, ev)   [X, A, H(*), Gamma], the 10.1 bundle of a module bundle
;;;   IS-HILBERT-MODULE-BUNDLE(md, om, ca, hh, ev)   E with (H(*), ev) is a Hilbert measurable bundle
;;;   IS-HILBERT-MODULE-HOM(md, om, ca, hh, ev, md2, kk, fv, ph)   ph is a homomorphism of such bundles over
;;;                             (X, A): a module map, bounded by a measurable function
;;;
;;; THE INSTANCES are def-functoid tuples, as the tree builds a parametrised instance (RING-PROD, MAT-RING,
;;; DIRECT-SUM, CCONT-ALGEBRA): declare-instance! mints a constant and cannot carry parameters.  The slot
;;; read-offs are theorems of mhb-module.scm (slot, the functoid, nth-r, qrfl).
;;;
;;; ARGUMENT ORDER of the predicate: the module first (the predicate is "on a MODULE instance"), then the base
;;; (om, ca), then the fibres hh and the evaluations ev, as IS-MHB-HOM puts the data before the map.
;;; IS-HILBERT-MODULE-HOM: the source data (md, om, ca, hh, ev), the target (md2, kk, fv) over the same base,
;;; then the map, as the generated IS-HOM-X puts the map last.
;;;
;;; Parameters: hm6om_ (points), hm6ca_ (sigma-algebra), hm6h_ (a bundle), hm6md_ hm6mt_ (modules), hm6hh_
;;; hm6kk_ (families of Hilbert spaces), hm6ev_ hm6fv_ (evaluations), hm6e_ (an element), hm6ph_ (a map).
;;; Bound names: hm6b?_ , used by no other file.

;;; ==================================================================================================
;;; 1. THE RING M(X, A).
(def-functoid 'MEAS-FNS '(hm6om_ hm6ca_)
  '(SEP hm6bf_ (FUN hm6om_ CC) (IS-COMPLEX-MEASURABLE-FN hm6om_ hm6ca_ hm6bf_)))

(def-functoid 'MEAS-FN-RING '(hm6om_ hm6ca_)
  '(LIST (MEAS-FNS hm6om_ hm6ca_)
         (VNB-LAMBDA (LIST hm6bf_ hm6bg_) (CARTESIAN (MEAS-FNS hm6om_ hm6ca_) (MEAS-FNS hm6om_ hm6ca_))
           (VNB-LAMBDA hm6bx_ hm6om_ (+ (hm6bf_ hm6bx_) (hm6bg_ hm6bx_))))
         (VNB-LAMBDA (LIST hm6bf_ hm6bg_) (CARTESIAN (MEAS-FNS hm6om_ hm6ca_) (MEAS-FNS hm6om_ hm6ca_))
           (VNB-LAMBDA hm6bx_ hm6om_ (* (hm6bf_ hm6bx_) (hm6bg_ hm6bx_))))
         (VNB-LAMBDA hm6bf_ (MEAS-FNS hm6om_ hm6ca_)
           (VNB-LAMBDA hm6bx_ hm6om_ (- (hm6bf_ hm6bx_))))
         (VNB-LAMBDA hm6bx_ hm6om_ 0)
         (VNB-LAMBDA hm6bx_ hm6om_ 1)))

;;; ==================================================================================================
;;; 2. THE SECTION MODULE Gamma(h).  The scalars are M(X, A); the vectors the measurable sections; the
;;; operations those of mhb-vocab, pointwise.  The negative of s is (-1) . s (SECT-CSCALE), which Gamma holds
;;; by the vector-space law of Def. 10.1.
(def-functoid 'SECT-MODULE '(hm6h_)
  '(LIST (MEAS-FN-RING (PTS hm6h_) (SIGMA hm6h_))
         (MSECT hm6h_)
         (VNB-LAMBDA (LIST hm6bs_ hm6bt_) (CARTESIAN (MSECT hm6h_) (MSECT hm6h_))
           (SECT-ADD (PTS hm6h_) (FIBRE hm6h_) hm6bs_ hm6bt_))
         (SECT-ZERO (PTS hm6h_) (FIBRE hm6h_))
         (VNB-LAMBDA hm6bs_ (MSECT hm6h_) (SECT-CSCALE (PTS hm6h_) (FIBRE hm6h_) (- 1) hm6bs_))
         (VNB-LAMBDA (LIST hm6bf_ hm6bs_) (CARTESIAN (MEAS-FNS (PTS hm6h_) (SIGMA hm6h_)) (MSECT hm6h_))
           (SECT-SCALE (PTS hm6h_) (FIBRE hm6h_) hm6bf_ hm6bs_))))

;;; the evaluation at x: s |-> s(x)
(def-functoid 'SECT-EVAL '(hm6h_)
  '(VNB-LAMBDA hm6bx_ (PTS hm6h_) (VNB-LAMBDA hm6bs_ (MSECT hm6h_) (hm6bs_ hm6bx_))))

;;; ==================================================================================================
;;; 3. A MODULE WITH EVALUATIONS.  ev(x) : VEC(E) -> VEC(H(x)) for x in X.
(def-functoid 'EV-SECTION '(hm6om_ hm6ev_ hm6e_)
  '(VNB-LAMBDA hm6bx_ hm6om_ ((hm6ev_ hm6bx_) hm6e_)))

(def-functoid 'EV-IMAGE '(hm6om_ hm6hh_ hm6md_ hm6ev_)
  '(SEP hm6bz_ (FAMILY-SECTIONS hm6om_ hm6hh_)
     (FORSOME hm6be_ (AND (IN hm6be_ (VEC hm6md_)) (= hm6bz_ (EV-SECTION hm6om_ hm6ev_ hm6be_))))))

(def-functoid 'EV-MAP '(hm6om_ hm6md_ hm6ev_)
  '(VNB-LAMBDA hm6be_ (VEC hm6md_) (EV-SECTION hm6om_ hm6ev_ hm6be_)))

(def-functoid 'MODULE-BUNDLE '(hm6md_ hm6om_ hm6ca_ hm6hh_ hm6ev_)
  '(LIST hm6om_ hm6ca_ hm6hh_ (EV-IMAGE hm6om_ hm6hh_ hm6md_ hm6ev_)))

;;; THE MODULE FORMULATION (notes s.7).  E a module over M(X, A); (X, A) a measurable space; each H(x) a
;;; Hilbert space; ev(x) : VEC(E) -> VEC(H(x)) additive and M(X)-linear, ev(x)(f . e) = f(x) ev(x)(e); the
;;; ev(x) JOINTLY INJECTIVE (else E + N, ev = 0 on N, has the same image); the image Gamma satisfies Def. 10.1
;;; (i) and (ii).  (Gamma is a vector space of sections by the linearity of the ev(x).)
(def-predicate 'IS-HILBERT-MODULE-BUNDLE '(hm6md_ hm6om_ hm6ca_ hm6hh_ hm6ev_)
  '(AND (IS-MODULE hm6md_)
   (AND (= (SCAL hm6md_) (MEAS-FN-RING hm6om_ hm6ca_))
   (AND (IS-SIGMA-ALGEBRA hm6om_ hm6ca_)
   (AND (IN hm6hh_ (FUN hm6om_ SET))
   (AND (FORALL hm6bx_ (IMPLIES (IN hm6bx_ hm6om_) (IS-HILBERT-SPACE (hm6hh_ hm6bx_))))
   (AND (IN hm6ev_ (FUN hm6om_ SET))
   (AND (FORALL hm6bx_ (IMPLIES (IN hm6bx_ hm6om_)
          (IN (hm6ev_ hm6bx_) (FUN (VEC hm6md_) (VEC (hm6hh_ hm6bx_))))))
   (AND (FORALL hm6bx_ (IMPLIES (IN hm6bx_ hm6om_)
          (FORALL hm6ba_ (IMPLIES (IN hm6ba_ (VEC hm6md_)) (FORALL hm6bb_ (IMPLIES (IN hm6bb_ (VEC hm6md_))
            (= ((hm6ev_ hm6bx_) ((VADD hm6md_) hm6ba_ hm6bb_))
               ((VADD (hm6hh_ hm6bx_)) ((hm6ev_ hm6bx_) hm6ba_) ((hm6ev_ hm6bx_) hm6bb_)))))))))
   (AND (FORALL hm6bx_ (IMPLIES (IN hm6bx_ hm6om_)
          (FORALL hm6bf_ (IMPLIES (IN hm6bf_ (MEAS-FNS hm6om_ hm6ca_)) (FORALL hm6ba_ (IMPLIES (IN hm6ba_ (VEC hm6md_))
            (= ((hm6ev_ hm6bx_) ((ACT hm6md_) hm6bf_ hm6ba_))
               ((ACT (hm6hh_ hm6bx_)) (hm6bf_ hm6bx_) ((hm6ev_ hm6bx_) hm6ba_)))))))))
   (AND (FORALL hm6ba_ (IMPLIES (IN hm6ba_ (VEC hm6md_)) (FORALL hm6bb_ (IMPLIES (IN hm6bb_ (VEC hm6md_))
          (IMPLIES (FORALL hm6bx_ (IMPLIES (IN hm6bx_ hm6om_) (= ((hm6ev_ hm6bx_) hm6ba_) ((hm6ev_ hm6bx_) hm6bb_))))
                   (= hm6ba_ hm6bb_))))))
   (AND (FORALL hm6bz_ (IMPLIES (IN hm6bz_ (EV-IMAGE hm6om_ hm6hh_ hm6md_ hm6ev_))
          (FORALL hm6bw_ (IMPLIES (IN hm6bw_ (EV-IMAGE hm6om_ hm6hh_ hm6md_ hm6ev_))
            (IS-COMPLEX-MEASURABLE-FN hm6om_ hm6ca_ (SECT-IP hm6om_ hm6hh_ hm6bz_ hm6bw_))))))
        (FORSOME hm6bd_ (AND (IN hm6bd_ (FUN NN (EV-IMAGE hm6om_ hm6hh_ hm6md_ hm6ev_)))
          (IS-GENERATING-SEQ hm6om_ hm6ca_ hm6hh_ (EV-IMAGE hm6om_ hm6hh_ hm6md_ hm6ev_) hm6bd_)))))))))))))))

;;; HOMOMORPHISMS (notes s.7, decision 2: BOUNDED module maps).  Both module bundles over (om, ca); ph a module
;;; homomorphism (the generated IS-HOM-MODULE: additive, M(X)-linear, same scalar ring); and some measurable
;;; c >= 0 with ||fv(x)(ph e)|| <= c(x) ||ev(x) e|| for every e in VEC(E) and x in X.
(def-predicate 'IS-HILBERT-MODULE-HOM '(hm6md_ hm6om_ hm6ca_ hm6hh_ hm6ev_ hm6mt_ hm6kk_ hm6fv_ hm6ph_)
  '(AND (IS-HILBERT-MODULE-BUNDLE hm6md_ hm6om_ hm6ca_ hm6hh_ hm6ev_)
   (AND (IS-HILBERT-MODULE-BUNDLE hm6mt_ hm6om_ hm6ca_ hm6kk_ hm6fv_)
   (AND (IS-HOM-MODULE hm6md_ hm6mt_ hm6ph_)
        (FORSOME hm6bc_ (AND (IN hm6bc_ (FUN hm6om_ RR))
          (AND (IS-REAL-MEASURABLE-FN hm6om_ hm6ca_ hm6bc_)
          (AND (FORALL hm6bx_ (IMPLIES (IN hm6bx_ hm6om_) (<= 0 (hm6bc_ hm6bx_))))
               (FORALL hm6be_ (IMPLIES (IN hm6be_ (VEC hm6md_)) (FORALL hm6bx_ (IMPLIES (IN hm6bx_ hm6om_)
                 (<= (IP-NORM (hm6kk_ hm6bx_) ((hm6fv_ hm6bx_) (hm6ph_ hm6be_)))
                     (* (hm6bc_ hm6bx_) (IP-NORM (hm6hh_ hm6bx_) ((hm6ev_ hm6bx_) hm6be_))))))))))))))))

;;; ==================================================================================================
;;; Notation -- read by wff->english / the proof reader (operators.scm).
(notation! 'MEAS-FNS 'kind 'functoid 'arity 2 'english "the complex measurable functions on $1"
           'tex "\\mathcal{M}({$1})")
(notation! 'MEAS-FN-RING 'kind 'functoid 'arity 2 'english "the ring of complex measurable functions on $1"
           'tex "\\mathcal{M}({$1})")
(notation! 'SECT-MODULE 'kind 'functoid 'arity 1 'english "the module of measurable sections of $1"
           'tex "\\Gamma({$1})")
(notation! 'SECT-EVAL 'kind 'functoid 'arity 1 'english "the evaluations of the sections of $1")
(notation! 'EV-SECTION 'kind 'functoid 'arity 3 'english "the section defined by $3 through $2")
(notation! 'EV-IMAGE 'kind 'functoid 'arity 4 'english "the sections defined through $4 by the elements of $3")
(notation! 'EV-MAP 'kind 'functoid 'arity 3 'english "the map of $2 to sections through $3")
(notation! 'MODULE-BUNDLE 'kind 'functoid 'arity 5 'english "the measurable Hilbert bundle of the module $1")
(notation! 'IS-HILBERT-MODULE-BUNDLE 'kind 'predicate 'arity 5
           'english "$1 with the evaluations $5 into $4 is a Hilbert measurable bundle over $2")
(notation! 'IS-HILBERT-MODULE-HOM 'kind 'predicate 'arity 9
           'english "$9 is a homomorphism of Hilbert module bundles from $1 to $6")
