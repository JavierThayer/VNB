;;; gf1-vocab.scm -- GENERALIZED FUNCTIONS ON AN OPEN SUBSET OF R^n (th-main 6.1).  DEFINITIONS ONLY.
;;; Agent GF-1, wave FT3 (2026-12-07), plan row 13 of scratchpad/triage/FOURIER-MAP-REPORT.md.
;;; DESTINATION: structure-library/gf1-vocab.scm.  Library: operator-algebras (CC-FN-MODULE is complex-analysis,
;;; LEB and COMPLEX-INTEGRAL are measure).  Load window: after structure-library/fpt-vocab (TEST-FNS, FN-SUPPORT,
;;; IS-SMOOTH-ON), structure-library/fla-vocab (LEB, RN-MS), structure-library/fcl-vocab (IS-C-INTEGRABLE),
;;; structure-library/ca5-function-spaces (CC-FN-MODULE), structure-library/tvs-vocab (SEMINORM-TOP),
;;; structure-library/lp-inequalities (EP-NORM); before theorem-library/gf1-*.scm.
;;;
;;; THE USER'S DECISION (2026-12-06): th-main's E(Omega) (Def 6.2: all antilinear functionals on C_0^infty(Omega),
;;; no continuity) is GEN-FUNCTIONS(n, Omega), "generalized functions".  The word "distribution" is reserved for
;;; the continuous ones (th-main 8.4).
;;;
;;; A point of R^n is an element of FUN(INTERVAL(1, n), RR) (rn-vocab, option A); Omega (written u) is an open
;;; subset for the metric NVS-METRIC-SPACE(RN(n)); C_0^infty(u) is FT-PART's TEST-FNS(n, u), a class of elements
;;; of FUN(u, CC).  Integrals over u are integrals over R^n against LEB(n) (FT-LEB-A, the Borel sets of RN-MS(n))
;;; of the function extended by zero off u.
;;;
;;;   ZERO-EXTEND(w, v, f)         the function on v equal to f on w and 0 off w (f 1_w when w is inside v;
;;;                                the extension by zero of f from w to v when f lives on w)
;;;   L1-LOC(n, u)                 L^1_loc(u) (Def 6.1): the f in FUN(u, CC) whose extension by zero is a Borel
;;;                                measurable function on R^n and with f 1_K integrable for every compact K inside u
;;;   LP-LOC(n, u, p)              L^p_loc(u): measurable, with int |f 1_K|^p finite for every compact K inside u
;;;   GEN-FUNCTIONS(n, u)          E(u) (Def 6.2): the antilinear maps w : C_0^infty(u) -> CC,
;;;                                w(a phi + psi) = conj(a) w(phi) + w(psi)
;;;   GEN-MODULE(n, u)             E(u) as a CC vector space (pointwise operations, CC-FN-MODULE)
;;;   GEN-LAMBDA(n, u, f)          Lambda_f(phi) = int_u f(x) conj(phi(x)) dx (th-main, text before Def 6.2)
;;;   GEN-DIRAC(n, u, x)           delta_x(phi) = conj(phi(x)) (Ex 6.3, in the antilinear convention of Def 6.2)
;;;   GEN-RESTRICT(n, u, u1, w)    w restricted to u1 (Obs 6.4 (1)): phi |-> w(phi extended by zero to u)
;;;   GEN-LOC-EQ(n, u, u1, v, w)   v = w on u1 (Obs 6.4 (2)): the restrictions to u1 agree
;;;   GEN-VANISHES-ON(n, u, u1, w) w = 0 on u1: the restriction of w to u1 is 0
;;;   GEN-SUPPORT(n, u, w)         Supp w (Obs 6.4 (3)): u minus the union of the open sets inside u where w is 0
;;;   GEN-IS-SMOOTH-ON(n, u, u1, w) w is C^infty on u1 (Def 6.5): w restricted to u1 is Lambda_g, g smooth on u1
;;;   GEN-SING-SUPPORT(n, u, w)    Sing Supp w (Def 6.5): u minus the union of the open sets where w is C^infty
;;;   GEN-WEAK-SEMINORMS(n, u)     the family phi |-> (w |-> |w(phi)|), indexed by C_0^infty(u)
;;;   GEN-WEAK-TOP(n, u)           the weak topology of E(u) (Def 6.6): pointwise convergence on test functions,
;;;                                the topology of the seminorms GEN-WEAK-SEMINORMS
;;;
;;; BINDERS: every bound name starts with `gfg' and ends with `_', used by no other body in the tree.

(def-functoid 'ZERO-EXTEND '(w v f)
  '(VNB-LAMBDA gfgy_ v (IF (IN gfgy_ w) (f gfgy_) 0)))
(notation! 'ZERO-EXTEND 'kind 'functoid 'arity 3
           'english "the function on $2 equal to $3 on $1 and to 0 off $1")

(def-functoid 'L1-LOC '(n u)
  '(SEP gfgf_ (FUN u CC)
     (AND (IS-COMPLEX-MEASURABLE-FN (FUN (INTERVAL 1 n) RR) (BOREL-SETS (RN-MS n))
                                    (ZERO-EXTEND u (FUN (INTERVAL 1 n) RR) gfgf_))
          (FORALL gfgk_ (IMPLIES (IN gfgk_ (POWER u))
            (IMPLIES (IS-COMPACT (SUBSPACE-MS (NVS-METRIC-SPACE (RN n)) gfgk_))
                     (IS-C-INTEGRABLE (FUN (INTERVAL 1 n) RR) (BOREL-SETS (RN-MS n)) (LEB n)
                                      (ZERO-EXTEND gfgk_ (FUN (INTERVAL 1 n) RR) gfgf_))))))))
(notation! 'L1-LOC 'kind 'functoid 'arity 2
           'english "the locally integrable complex functions on the open set $2 of R^$1"
           'noun "L^1_loc($2)"
           'tex "\\mathcal{L}^{1}_{\\mathrm{loc}}($2)")   ; FNSPACE-2

(def-functoid 'LP-LOC '(n u p)
  '(SEP gfgf_ (FUN u CC)
     (AND (IS-COMPLEX-MEASURABLE-FN (FUN (INTERVAL 1 n) RR) (BOREL-SETS (RN-MS n))
                                    (ZERO-EXTEND u (FUN (INTERVAL 1 n) RR) gfgf_))
          (FORALL gfgk_ (IMPLIES (IN gfgk_ (POWER u))
            (IMPLIES (IS-COMPACT (SUBSPACE-MS (NVS-METRIC-SPACE (RN n)) gfgk_))
                     (IN (EP-NORM (FUN (INTERVAL 1 n) RR) (BOREL-SETS (RN-MS n)) (LEB n) p
                                  (VNB-LAMBDA gfgx_ (FUN (INTERVAL 1 n) RR)
                                    (magnitude (IF (IN gfgx_ gfgk_) (gfgf_ gfgx_) 0))))
                         RR)))))))
(notation! 'LP-LOC 'kind 'functoid 'arity 3
           'english "the locally $3-integrable complex functions on the open set $2 of R^$1"
           'noun "L^$3_loc($2)"
           'tex "\\mathcal{L}^{$3}_{\\mathrm{loc}}($2)")   ; FNSPACE-2

(def-functoid 'GEN-FUNCTIONS '(n u)
  '(SEP gfgw_ (FUN (TEST-FNS n u) CC)
     (FORALL gfga_ (IMPLIES (IN gfga_ CC)
       (FORALL gfgp_ (IMPLIES (IN gfgp_ (TEST-FNS n u))
         (FORALL gfgq_ (IMPLIES (IN gfgq_ (TEST-FNS n u))
           (= (gfgw_ (VNB-LAMBDA gfgy_ u (+ (* gfga_ (gfgp_ gfgy_)) (gfgq_ gfgy_))))
              (+ (* (conjugate gfga_) (gfgw_ gfgp_)) (gfgw_ gfgq_)))))))))))
(notation! 'GEN-FUNCTIONS 'kind 'functoid 'arity 2
           'english "the generalized functions on the open set $2 of R^$1"
           'noun "E($2)"
           'tex "\\mathbf{E}($2)")   ; BOLDSPACE: the set; GEN-MODULE, the structure, prints alike

(def-functoid 'GEN-MODULE '(n u)
  '(CC-FN-MODULE (TEST-FNS n u) (GEN-FUNCTIONS n u)))
(notation! 'GEN-MODULE 'kind 'functoid 'arity 2
           'english "the complex vector space of the generalized functions on the open set $2 of R^$1"
           'tex "\\mathbf{E}($2)")   ; FNSPACE-2: the structure

(def-functoid 'GEN-LAMBDA '(n u f)
  '(VNB-LAMBDA gfgp_ (TEST-FNS n u)
     (COMPLEX-INTEGRAL (FUN (INTERVAL 1 n) RR) (BOREL-SETS (RN-MS n)) (LEB n)
       (VNB-LAMBDA gfgx_ (FUN (INTERVAL 1 n) RR)
         (IF (IN gfgx_ u) (* (f gfgx_) (conjugate (gfgp_ gfgx_))) 0)))))
(notation! 'GEN-LAMBDA 'kind 'functoid 'arity 3
           'english "the generalized function of the locally integrable function $3 on $2 in R^$1"
           'noun "Lambda_$3")

(def-functoid 'GEN-DIRAC '(n u x)
  '(VNB-LAMBDA gfgp_ (TEST-FNS n u) (conjugate (gfgp_ x))))
(notation! 'GEN-DIRAC 'kind 'functoid 'arity 3
           'english "the Dirac generalized function at $3 on $2 in R^$1"
           'noun "delta_$3")

(def-functoid 'GEN-RESTRICT '(n u u1 w)
  '(VNB-LAMBDA gfgp_ (TEST-FNS n u1) (w (ZERO-EXTEND u1 u gfgp_))))
(notation! 'GEN-RESTRICT 'kind 'functoid 'arity 4
           'english "the restriction of the generalized function $4 on $2 to the open set $3"
           'noun "$4|$3")

(def-predicate 'GEN-LOC-EQ '(n u u1 v w)
  '(FORALL gfgp_ (IMPLIES (IN gfgp_ (TEST-FNS n u1))
     (= (v (ZERO-EXTEND u1 u gfgp_)) (w (ZERO-EXTEND u1 u gfgp_))))))
(notation! 'GEN-LOC-EQ 'kind 'predicate 'arity 5
           'english "the generalized functions $4 and $5 on $2 are equal on the open set $3")

(def-predicate 'GEN-VANISHES-ON '(n u u1 w)
  '(FORALL gfgp_ (IMPLIES (IN gfgp_ (TEST-FNS n u1))
     (= (w (ZERO-EXTEND u1 u gfgp_)) 0))))
(notation! 'GEN-VANISHES-ON 'kind 'predicate 'arity 4
           'english "the generalized function $4 on $2 vanishes on the open set $3")

(def-functoid 'GEN-SUPPORT '(n u w)
  '(SEP gfgx_ u
     (FORALL gfgo_ (IMPLIES (IN gfgo_ (POWER u))
       (IMPLIES (IS-OPEN (NVS-METRIC-SPACE (RN n)) gfgo_)
         (IMPLIES (GEN-VANISHES-ON n u gfgo_ w) (NOT (IN gfgx_ gfgo_))))))))
(notation! 'GEN-SUPPORT 'kind 'functoid 'arity 3
           'english "the support of the generalized function $3 on $2"
           'noun "Supp $3")

(def-predicate 'GEN-IS-SMOOTH-ON '(n u u1 w)
  '(FORSOME gfgg_ (AND (IN gfgg_ (FUN u1 CC)) (AND (IS-SMOOTH-ON n u1 gfgg_)
     (FORALL gfgp_ (IMPLIES (IN gfgp_ (TEST-FNS n u1))
       (= (w (ZERO-EXTEND u1 u gfgp_)) ((GEN-LAMBDA n u1 gfgg_) gfgp_))))))))
(notation! 'GEN-IS-SMOOTH-ON 'kind 'predicate 'arity 4
           'english "the generalized function $4 on $2 is C^infinity on the open set $3")

(def-functoid 'GEN-SING-SUPPORT '(n u w)
  '(SEP gfgx_ u
     (FORALL gfgo_ (IMPLIES (IN gfgo_ (POWER u))
       (IMPLIES (IS-OPEN (NVS-METRIC-SPACE (RN n)) gfgo_)
         (IMPLIES (GEN-IS-SMOOTH-ON n u gfgo_ w) (NOT (IN gfgx_ gfgo_))))))))
(notation! 'GEN-SING-SUPPORT 'kind 'functoid 'arity 3
           'english "the singular support of the generalized function $3 on $2"
           'noun "Sing Supp $3")

(def-functoid 'GEN-WEAK-SEMINORMS '(n u)
  '(VNB-LAMBDA gfgp_ (TEST-FNS n u)
     (VNB-LAMBDA gfgw_ (GEN-FUNCTIONS n u) (magnitude (gfgw_ gfgp_)))))
(notation! 'GEN-WEAK-SEMINORMS 'kind 'functoid 'arity 2
           'english "the seminorms w |-> |w(phi)| on the generalized functions on $2 in R^$1, one for each test function phi")

(def-functoid 'GEN-WEAK-TOP '(n u)
  '(SEMINORM-TOP (GEN-MODULE n u) (TEST-FNS n u) (GEN-WEAK-SEMINORMS n u)))
(notation! 'GEN-WEAK-TOP 'kind 'functoid 'arity 2
           'english "the weak topology on the generalized functions on $2 in R^$1")
