;;; sob1a-vocab.scm -- th-main ch. 8 bundle 3 (SOB-1A): the Sobolev spaces H^s(R^n), every real s, inside the
;;; generalized functions E(R^n).  DEFINITIONS ONLY: no proof, no support, no axiom.  Agent SOB-1A, 2026-12-11.
;;; DESTINATION: structure-library/sob1a-vocab.scm.  Library: compact-groups (CL2D-HILBERT, CL2D-SET, CL2D-CLASS,
;;; FOURIER and GEN-FUNCTIONS are reached there; the Fourier road files live there).
;;; Load window: after structure-library/gf1-vocab (GEN-FUNCTIONS, TEST-FNS through fpt-vocab), fl1-vocab (FOURIER),
;;; cl2-direct-vocab (CL2D-*), fla-vocab (LEB, RN-MS), integral.scm (INTEGRAL, PTWISE-ETIMES,
;;; INDICATOR), the RPOW-STAR file, the OP-ADJOINT file; before theorem-library/sob1a-*.scm.  Nothing is cited.
;;;
;;; THE USER'S DECISION D2 (2026-12-11, "inside E"): H^s(R^n) is defined for EVERY real s concretely INSIDE
;;; GEN-FUNCTIONS(n, R^n), one carrier for all s: u is in H^s iff u(phi) = int w conj(F phi) dx for some w in
;;; L^2_{nu_s}, nu_s = (1 + |x|^2)^s dx.  The notes' Def 8.13 (H^s of minus the Laplacian) is a THEOREM later
;;; (bundle SC-2G); both are kept.  Notation: bold, the set and the structure alike.
;;;
;;; A point of R^n is an element of FUN(INTERVAL(1, n), RR); L^2(R^n) is CL2D-HILBERT(R^n, Borel, LEB(n)) (the
;;; Fourier road's L^2).  Generalized functions are antilinear: GEN-LAMBDA(f)(phi) = int f conj(phi).
;;;
;;;   FOURIER-L2(n)         the Fourier-Plancherel transform of L^2(R^n): THE unitary U of L^2(R^n) with
;;;                         U[f] = [F f] for every Schwartz f (exists and is unique: plancherel-unitary-extension).
;;;   FOURIER-L2-INV(n)     its inverse F^-1 = F*, the adjoint of FOURIER-L2(n).
;;;   SOB-WEIGHT(n)         x |-> 1 + |x|^2 on R^n (|x|^2 = RN-DOT(n, x, x)); a weight >= 1 in SC-2M's sense.
;;;   SOB-MEASURE(n, s)     nu_s = (1 + |x|^2)^s dx: E |-> int (1 + |x|^2)^s 1_E dLEB, written letter for letter as
;;;                         SC-2M's SCALE-MEASURE(R^n, Borel, LEB(n), SOB-WEIGHT(n), s) unfolds, so the bridge
;;;                         sob-measure-scale is two unfoldings (this file does not need sc2m-vocab to load).
;;;   SOB-L2(n, s)          the Hilbert space L^2_{nu_s}(R^n) = CL2D-HILBERT(R^n, Borel, nu_s).
;;;   SOB-PAIR(n, g, p)     int g(x) conj((F p)(x)) dx, the pairing of a Fourier-side function g with a test
;;;                         function p (Lebesgue measure; F the integral Fourier transform FOURIER).
;;;   SOB-GEN(n, g)         the generalized function phi |-> SOB-PAIR(n, g, phi) on C_0^inf(R^n) (the element of
;;;                         E(R^n) whose Fourier transform is g: F^-1 g read in E(R^n)).
;;;   SOBOLEV-H(n, s)       H^s(R^n): the u in GEN-FUNCTIONS(n, R^n) with u = SOB-GEN(n, g) on every test function
;;;                         for some g in L^2_{nu_s} (Def 8.13 in the form of decision D2).
;;;   SOBOLEV-H-INF(n)      H^-inf(R^n) = the union of the H^s(R^n), s real (Def 8.13).
;;;
;;; Binders sbv*_ (sbvu_ sbvf_ sbvx_ sbvp_ sbvg_ sbvs_), parameters sbv*_ ; used by no other file.

(def-functoid 'FOURIER-L2 '(sbvn_)
  '(IOTA sbvu_
     (AND (IS-UNITARY-OP (CL2D-HILBERT (FUN (INTERVAL 1 sbvn_) RR) (BOREL-SETS (RN-MS sbvn_)) (LEB sbvn_))
                         (CL2D-HILBERT (FUN (INTERVAL 1 sbvn_) RR) (BOREL-SETS (RN-MS sbvn_)) (LEB sbvn_)) sbvu_)
          (FORALL sbvf_ (IMPLIES (IN sbvf_ (SCHWARTZ sbvn_))
            (= (sbvu_ (CL2D-CLASS (FUN (INTERVAL 1 sbvn_) RR) (BOREL-SETS (RN-MS sbvn_)) (LEB sbvn_) sbvf_))
               (CL2D-CLASS (FUN (INTERVAL 1 sbvn_) RR) (BOREL-SETS (RN-MS sbvn_)) (LEB sbvn_) (FOURIER sbvn_ sbvf_))))))))
(notation! 'FOURIER-L2 'kind 'functoid 'arity 1
           'english "the Fourier-Plancherel transform of L^2(R^$1)"
           'noun "F" 'tex "\\mathcal{F}")

(def-functoid 'FOURIER-L2-INV '(sbvn_)
  '(OP-ADJOINT (CL2D-HILBERT (FUN (INTERVAL 1 sbvn_) RR) (BOREL-SETS (RN-MS sbvn_)) (LEB sbvn_))
               (CL2D-HILBERT (FUN (INTERVAL 1 sbvn_) RR) (BOREL-SETS (RN-MS sbvn_)) (LEB sbvn_))
               (FOURIER-L2 sbvn_)))
(notation! 'FOURIER-L2-INV 'kind 'functoid 'arity 1
           'english "the inverse Fourier-Plancherel transform of L^2(R^$1)"
           'noun "F^-1" 'tex "\\mathcal{F}^{-1}")

(def-functoid 'SOB-WEIGHT '(sbvn_)
  '(VNB-LAMBDA sbvx_ (FUN (INTERVAL 1 sbvn_) RR) (+ 1 (RN-DOT sbvn_ sbvx_ sbvx_))))
(notation! 'SOB-WEIGHT 'kind 'functoid 'arity 1
           'english "the weight 1 + |x|^2 on R^$1" 'tex "(1 + |x|^2)")

(def-functoid 'SOB-MEASURE '(sbvn_ sbvs_)
  '(VNB-LAMBDA sbve_ (BOREL-SETS (RN-MS sbvn_))
     (INTEGRAL (FUN (INTERVAL 1 sbvn_) RR) (BOREL-SETS (RN-MS sbvn_)) (LEB sbvn_)
       (PTWISE-ETIMES (FUN (INTERVAL 1 sbvn_) RR)
         (VNB-LAMBDA sbvx_ (FUN (INTERVAL 1 sbvn_) RR) (RPOW-STAR ((SOB-WEIGHT sbvn_) sbvx_) sbvs_))
         (INDICATOR (FUN (INTERVAL 1 sbvn_) RR) sbve_)))))
(notation! 'SOB-MEASURE 'kind 'functoid 'arity 2
           'english "the measure (1 + |x|^2)^$2 dx on R^$1" 'tex "\\nu_{$2}")

(def-functoid 'SOB-L2 '(sbvn_ sbvs_)
  '(CL2D-HILBERT (FUN (INTERVAL 1 sbvn_) RR) (BOREL-SETS (RN-MS sbvn_)) (SOB-MEASURE sbvn_ sbvs_)))
(notation! 'SOB-L2 'kind 'functoid 'arity 2
           'english "the Hilbert space L^2 of (1 + |x|^2)^$2 dx on R^$1" 'tex "\\mathbf{L}^2_{\\nu_{$2}}(\\mathbb{R}^{$1})")

(def-functoid 'SOB-PAIR '(sbvn_ sbvg_ sbvp_)
  '(COMPLEX-INTEGRAL (FUN (INTERVAL 1 sbvn_) RR) (BOREL-SETS (RN-MS sbvn_)) (LEB sbvn_)
     (VNB-LAMBDA sbvx_ (FUN (INTERVAL 1 sbvn_) RR) (* (sbvg_ sbvx_) (conjugate ((FOURIER sbvn_ sbvp_) sbvx_))))))
(notation! 'SOB-PAIR 'kind 'functoid 'arity 3
           'english "the pairing int $2 conj(F $3) dx on R^$1" 'tex "\\langle {$2}, \\mathcal{F}{$3}\\rangle")

(def-functoid 'SOB-GEN '(sbvn_ sbvg_)
  '(VNB-LAMBDA sbvp_ (TEST-FNS sbvn_ (FUN (INTERVAL 1 sbvn_) RR)) (SOB-PAIR sbvn_ sbvg_ sbvp_)))
(notation! 'SOB-GEN 'kind 'functoid 'arity 2
           'english "the generalized function on R^$1 with Fourier transform $2" 'tex "\\mathcal{F}^{-1}{$2}")

(def-functoid 'SOBOLEV-H '(sbvn_ sbvs_)
  '(SEP sbvu_ (GEN-FUNCTIONS sbvn_ (FUN (INTERVAL 1 sbvn_) RR))
     (FORSOME sbvg_ (AND (IN sbvg_ (CL2D-SET (FUN (INTERVAL 1 sbvn_) RR) (BOREL-SETS (RN-MS sbvn_)) (SOB-MEASURE sbvn_ sbvs_)))
       (FORALL sbvp_ (IMPLIES (IN sbvp_ (TEST-FNS sbvn_ (FUN (INTERVAL 1 sbvn_) RR)))
         (= (sbvu_ sbvp_) (SOB-PAIR sbvn_ sbvg_ sbvp_))))))))
(notation! 'SOBOLEV-H 'kind 'functoid 'arity 2
           'english "the Sobolev space of order $2 on R^$1" 'noun "H^$2(R^$1)" 'tex "\\mathbf{H}^{$2}(\\mathbb{R}^{$1})")

(def-functoid 'SOBOLEV-H-INF '(sbvn_)
  '(SEP sbvu_ (GEN-FUNCTIONS sbvn_ (FUN (INTERVAL 1 sbvn_) RR))
     (FORSOME sbvs_ (AND (IN sbvs_ RR) (IN sbvu_ (SOBOLEV-H sbvn_ sbvs_))))))
(notation! 'SOBOLEV-H-INF 'kind 'functoid 'arity 1
           'english "the union of the Sobolev spaces on R^$1" 'noun "H^-inf(R^$1)" 'tex "\\mathbf{H}^{-\\infty}(\\mathbb{R}^{$1})")
