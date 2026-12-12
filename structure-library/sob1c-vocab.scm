;;; sob1c-vocab.scm -- th-main ch. 8 bundle 3, second half (SOB-1C): the Hilbert structure of H^s(R^n).
;;; DEFINITIONS ONLY: no proof, no support, no axiom.  Agent SOB-1C, 2026-12-11.
;;; DESTINATION: structure-library/sob1c-vocab.scm.  Library: compact-groups (beside sob1a-vocab).
;;; Load window: after structure-library/sob1a-vocab (SOBOLEV-H, SOB-PAIR, SOB-GEN, SOB-L2, SOB-MEASURE),
;;; ipf-vocab (MODULE-WITH-FORM), ca5-function-spaces (CC-FN-MODULE), cl2-direct-vocab (CL2D-*),
;;; complex-inner-product (IP, IP-NORM).  Nothing is cited.
;;;
;;; THE USER'S DECISION D2 (2026-12-11, "inside E"): H^s(R^n) = SOBOLEV-H(n, s) is a set of generalized functions,
;;; one carrier for every real s (sob1a-vocab).  This file gives it the Hilbert structure of th-main Def 8.13 /
;;; Prop 8.14 (1).  Notation: bold = structure, plain = carrier.
;;;
;;;   SOBOLEV-FOURIER(n, s)      F : H^s(R^n) -> L^2_{nu_s}(R^n), u |-> [g], g a representative of u: some g in
;;;                              L^2_{nu_s} with u(p) = SOB-PAIR(n, g, p) on every test function p.  The class does
;;;                              not depend on the representative (theorem sobolev-fourier-rep).
;;;   SOBOLEV-FOURIER-INV(n, s)  F^-1 : L^2_{nu_s}(R^n) -> H^s(R^n), z |-> SOB-GEN(n, g) for g in the class z.
;;;   SOBOLEV-IP(n, s)           <u, v>_s = <F u, F v> in L^2_{nu_s}, a form on H^s(R^n).
;;;   SOBOLEV-H-SPACE(n, s)      bold H^s(R^n): H^s(R^n) with the pointwise operations of E(R^n) (CC-FN-MODULE over
;;;                              the test functions, as GEN-MODULE) and the inner product SOBOLEV-IP(n, s).
;;;   SOBOLEV-NORM(n, s, u)      ||u||_s, the norm of u in bold H^s(R^n).
;;;
;;; Binders sbw*_ (sbwu_ sbwv_ sbwg_ sbwp_ sbwz_), used by no other file.

(def-functoid 'SOBOLEV-FOURIER '(sbwn_ sbws_)
  '(VNB-LAMBDA sbwu_ (SOBOLEV-H sbwn_ sbws_)
     (CL2D-CLASS (FUN (INTERVAL 1 sbwn_) RR) (BOREL-SETS (RN-MS sbwn_)) (SOB-MEASURE sbwn_ sbws_)
       (CHOICE (SEP sbwg_ (CL2D-SET (FUN (INTERVAL 1 sbwn_) RR) (BOREL-SETS (RN-MS sbwn_)) (SOB-MEASURE sbwn_ sbws_))
                 (FORALL sbwp_ (IMPLIES (IN sbwp_ (TEST-FNS sbwn_ (FUN (INTERVAL 1 sbwn_) RR)))
                   (= (sbwu_ sbwp_) (SOB-PAIR sbwn_ sbwg_ sbwp_)))))))))
(notation! 'SOBOLEV-FOURIER 'kind 'functoid 'arity 2
           'english "the Fourier transform from H^$2(R^$1) onto L^2 of (1 + |x|^2)^$2 dx"
           'noun "F" 'tex "\\mathcal{F}_{$2}")

(def-functoid 'SOBOLEV-FOURIER-INV '(sbwn_ sbws_)
  '(VNB-LAMBDA sbwz_ (VEC (SOB-L2 sbwn_ sbws_)) (SOB-GEN sbwn_ (CHOICE sbwz_))))
(notation! 'SOBOLEV-FOURIER-INV 'kind 'functoid 'arity 2
           'english "the inverse Fourier transform from L^2 of (1 + |x|^2)^$2 dx onto H^$2(R^$1)"
           'noun "F^-1" 'tex "\\mathcal{F}_{$2}^{-1}")

(def-functoid 'SOBOLEV-IP '(sbwn_ sbws_)
  '(VNB-LAMBDA (LIST sbwu_ sbwv_) (CARTESIAN (SOBOLEV-H sbwn_ sbws_) (SOBOLEV-H sbwn_ sbws_))
     ((IP (SOB-L2 sbwn_ sbws_)) ((SOBOLEV-FOURIER sbwn_ sbws_) sbwu_) ((SOBOLEV-FOURIER sbwn_ sbws_) sbwv_))))
(notation! 'SOBOLEV-IP 'kind 'functoid 'arity 2
           'english "the inner product of H^$2(R^$1)" 'tex "\\langle \\cdot, \\cdot \\rangle_{$2}")

(def-functoid 'SOBOLEV-H-SPACE '(sbwn_ sbws_)
  '(MODULE-WITH-FORM (CC-FN-MODULE (TEST-FNS sbwn_ (FUN (INTERVAL 1 sbwn_) RR)) (SOBOLEV-H sbwn_ sbws_))
                     (SOBOLEV-IP sbwn_ sbws_)))
(notation! 'SOBOLEV-H-SPACE 'kind 'functoid 'arity 2
           'english "the Sobolev Hilbert space of order $2 on R^$1" 'noun "bold H^$2(R^$1)"
           'tex "\\mathbf{H}^{$2}(\\mathbb{R}^{$1})")

(def-functoid 'SOBOLEV-NORM '(sbwn_ sbws_ sbwu_)
  '(IP-NORM (SOBOLEV-H-SPACE sbwn_ sbws_) sbwu_))
(notation! 'SOBOLEV-NORM 'kind 'functoid 'arity 3
           'english "the H^$2 norm of $3 on R^$1" 'tex "\\|{$3}\\|_{$2}")
