;;; sob1d-vocab.scm -- th-main ch. 8 bundle 3, end (SOB-1D): the operator I - Delta and its powers, on the test
;;; functions and, by transpose, on the generalized functions E(R^n).  DEFINITIONS ONLY: no proof, no support, no
;;; axiom.  Agent SOB-1D, 2026-12-11.
;;; DESTINATION: structure-library/sob1d-vocab.scm.  Library: compact-groups (beside sob1a-vocab, sob1c-vocab).
;;; Load window: after structure-library/gf1-vocab (GEN-FUNCTIONS), fpt-vocab (TEST-FNS), the PARTIAL-D file,
;;; gal-op-vocab (OP-ITER, the iterate T^k w by recursion on k).  Nothing is cited.
;;;
;;; Notation.  V = FUN(INTERVAL(1, n), RR) is R^n, T = TEST-FNS(n, V) is C_0^inf(R^n), E = GEN-FUNCTIONS(n, V).
;;;
;;;   NEG-LAP-TEST(n, p)    -Delta p = -sum_j d_j d_j p for p in C_0^inf(R^n): letter for letter the body of the
;;;                         operator of the theorems laplacian-test (it maps T to T) and laplacian-symbol (its symbol
;;;                         is |t|^2), CC-1C, at p (theorem neg-lap-test-unfold).
;;;   ID-LAP-TEST(n)        I - Delta on C_0^inf(R^n): p |-> p + (-Delta p), pointwise.
;;;   ID-LAP-POW-TEST(n, m) (I - Delta)^m on C_0^inf(R^n): OP-ITER of ID-LAP-TEST, m times.
;;;   GEN-ID-LAP(n)         I - Delta on E(R^n), by transpose: ((I - Delta) u)(p) = u((I - Delta) p).  For u = Lambda_f
;;;                         this is Lambda_{(I - Delta) f}: Delta has real coefficients and even order, and generalized
;;;                         functions are antilinear (Lambda_f(p) = int f conj(p)), so no conjugation or sign enters.
;;;   GEN-ID-LAP-POW(n, m)  (I - Delta)^m on E(R^n), by transpose of ID-LAP-POW-TEST(n, m).
;;;
;;; Binders sbl*_ (sblb_ sblj_ sblp_ sbly_ sblq_ sblu_ sblr_ sblv_ sblw_), parameters sbln_ sblm_ sbla_; used by no
;;; other file.

(def-functoid 'NEG-LAP-TEST '(sbln_ sbla_)
  '(VNB-LAMBDA sblb_ (FUN (INTERVAL 1 sbln_) RR)
     (FINSUM (NORMED-AG-AS-ABELIAN-GROUP CC-NAG)
       (VNB-LAMBDA sblj_ (INTERVAL 1 sbln_)
         (* (- 1) ((PARTIAL-D sbln_ (FUN (INTERVAL 1 sbln_) RR) sblj_
                     (PARTIAL-D sbln_ (FUN (INTERVAL 1 sbln_) RR) sblj_ sbla_)) sblb_)))
       (INTERVAL 1 sbln_))))
(notation! 'NEG-LAP-TEST 'kind 'functoid 'arity 2
           'english "minus the Laplacian of the test function $2 on R^$1" 'noun "-Delta $2" 'tex "-\\Delta {$2}")

(def-functoid 'ID-LAP-TEST '(sbln_)
  '(VNB-LAMBDA sblp_ (TEST-FNS sbln_ (FUN (INTERVAL 1 sbln_) RR))
     (VNB-LAMBDA sbly_ (FUN (INTERVAL 1 sbln_) RR) (+ (sblp_ sbly_) ((NEG-LAP-TEST sbln_ sblp_) sbly_)))))
(notation! 'ID-LAP-TEST 'kind 'functoid 'arity 1
           'english "the operator I - Delta on the test functions of R^$1" 'noun "I - Delta" 'tex "(I - \\Delta)")

(def-functoid 'ID-LAP-POW-TEST '(sbln_ sblm_)
  '(VNB-LAMBDA sblq_ (TEST-FNS sbln_ (FUN (INTERVAL 1 sbln_) RR))
     (OP-ITER (TEST-FNS sbln_ (FUN (INTERVAL 1 sbln_) RR)) (ID-LAP-TEST sbln_) sblq_ sblm_)))
(notation! 'ID-LAP-POW-TEST 'kind 'functoid 'arity 2
           'english "the operator (I - Delta)^$2 on the test functions of R^$1" 'noun "(I - Delta)^$2"
           'tex "(I - \\Delta)^{$2}")

(def-functoid 'GEN-ID-LAP '(sbln_)
  '(VNB-LAMBDA sblu_ (GEN-FUNCTIONS sbln_ (FUN (INTERVAL 1 sbln_) RR))
     (VNB-LAMBDA sblr_ (TEST-FNS sbln_ (FUN (INTERVAL 1 sbln_) RR)) (sblu_ ((ID-LAP-TEST sbln_) sblr_)))))
(notation! 'GEN-ID-LAP 'kind 'functoid 'arity 1
           'english "the operator I - Delta on the generalized functions of R^$1" 'noun "I - Delta"
           'tex "(I - \\Delta)")

(def-functoid 'GEN-ID-LAP-POW '(sbln_ sblm_)
  '(VNB-LAMBDA sblv_ (GEN-FUNCTIONS sbln_ (FUN (INTERVAL 1 sbln_) RR))
     (VNB-LAMBDA sblw_ (TEST-FNS sbln_ (FUN (INTERVAL 1 sbln_) RR)) (sblv_ ((ID-LAP-POW-TEST sbln_ sblm_) sblw_)))))
(notation! 'GEN-ID-LAP-POW 'kind 'functoid 'arity 2
           'english "the operator (I - Delta)^$2 on the generalized functions of R^$1" 'noun "(I - Delta)^$2"
           'tex "(I - \\Delta)^{$2}")
