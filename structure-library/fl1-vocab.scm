;;; fl1-vocab.scm -- THE FOURIER TRANSFORM ON L^1(R^n).  DEFINITIONS ONLY.
;;; Agent FT-L1, wave FT3 (plan row 9 of scratchpad/triage/FOURIER-MAP-REPORT.md; new definitions, the user's to
;;; confirm).  DESTINATION: structure-library/fl1-vocab.scm.  Library: operator-algebras (CC-EXP and PI are in
;;; complex-analysis, LEB and RN-DOT in measure; operator-algebras imports both).
;;; Load window: after structure-library/flb-vocab (RN-DOT), structure-library/fla-vocab (RN-MS, LEB),
;;; structure-library/complex-measure (COMPLEX-INTEGRAL) and structure-library/cc-elementary (CC-EXP),
;;; structure-library/cc-pi (PI); before theorem-library/fl1-l1.  Nothing is cited.
;;;
;;; A point of R^n is a function on INTERVAL(1, n) (rn-vocab); R^n carries the Borel sets of RN-MS(n) and LEB(n);
;;; x.theta = RN-DOT(n, x, theta).  Normalisation as in both notes (th-main 7.1, FI Def 4.16):
;;;     F f(theta) = (2 pi)^(-n/2) int f(x) exp(-i x.theta) dx,    F^ f(y) = (2 pi)^(-n/2) int f(x) exp(i x.y) dx.
;;;
;;;   FOURIER-CONST(n)              (2 pi)^(-n/2), written (1 / sqrt(2 pi))^n.
;;;   FOURIER-INTEGRAND(n, s, f, th)  x |-> f(x) exp(i (s x.th)), s a real number: s = -1 for F, s = 1 for the
;;;                                 inverse; one name so that every law about the integrand is proved once.
;;;   FOURIER(n, f)                 theta |-> (2 pi)^(-n/2) int f(x) exp(-i x.theta) dLEB(n)(x)     (F, FI's F^)
;;;   FOURIER-INV(n, f)             y |-> (2 pi)^(-n/2) int f(x) exp(i x.y) dLEB(n)(x)              (FI's F-check)
;;;   MODULATE(n, xi, f)            x |-> exp(-i xi.x) f(x)                                       (FI (144), M_xi)
;;;   TRANSLATE-FN(n, eta, f)       x |-> f(x - eta)                                              (FI (145), T_eta)
;;;   REFLECT-J(n, f)               x |-> f(-x)                                                   (th-main J)
;;;   RN-SUMABS(n, x)               |x(1)| + ... + |x(n)|  (the l^1 norm of a point; a Lipschitz constant of x.th)
;;;
;;; BINDERS: ftx_ ftth_ fti_ (nothing else binds them).

(def-functoid 'FOURIER-CONST '(n) '(POWER (RECIP (SQRT (* 2 PI))) n))
(notation! 'FOURIER-CONST 'kind 'functoid 'arity 1
           'english "the Fourier normalisation (2 pi)^(-$1/2)" 'tex "(2\\pi)^{-{$1}/2}")

(def-functoid 'FOURIER-INTEGRAND '(n s f th)
  '(VNB-LAMBDA ftx_ (FUN (INTERVAL 1 n) RR) (* (f ftx_) (CC-EXP (* +i (* s (RN-DOT n ftx_ th)))))))
(notation! 'FOURIER-INTEGRAND 'kind 'functoid 'arity 4
           'english "the function x |-> $3(x) exp(i $2 x.$4) on R^$1")

(def-functoid 'FOURIER '(n f)
  '(VNB-LAMBDA ftth_ (FUN (INTERVAL 1 n) RR)
     (* (FOURIER-CONST n)
        (COMPLEX-INTEGRAL (FUN (INTERVAL 1 n) RR) (BOREL-SETS (RN-MS n)) (LEB n) (FOURIER-INTEGRAND n (- 1) f ftth_)))))
(notation! 'FOURIER 'kind 'functoid 'arity 2
           'english "the Fourier transform of $2 on R^$1" 'noun "F $2" 'tex "\\mathcal{F}{$2}")

(def-functoid 'FOURIER-INV '(n f)
  '(VNB-LAMBDA ftth_ (FUN (INTERVAL 1 n) RR)
     (* (FOURIER-CONST n)
        (COMPLEX-INTEGRAL (FUN (INTERVAL 1 n) RR) (BOREL-SETS (RN-MS n)) (LEB n) (FOURIER-INTEGRAND n 1 f ftth_)))))
(notation! 'FOURIER-INV 'kind 'functoid 'arity 2
           'english "the inverse Fourier transform of $2 on R^$1" 'noun "F^ $2" 'tex "\\check{\\mathcal{F}}{$2}")

(def-functoid 'MODULATE '(n xi f)
  '(VNB-LAMBDA ftx_ (FUN (INTERVAL 1 n) RR) (* (CC-EXP (* +i (* (- 1) (RN-DOT n xi ftx_)))) (f ftx_))))
(notation! 'MODULATE 'kind 'functoid 'arity 3
           'english "the modulation x |-> exp(-i $2.x) $3(x) on R^$1" 'noun "M_$2 $3")

(def-functoid 'TRANSLATE-FN '(n eta f)
  '(VNB-LAMBDA ftx_ (FUN (INTERVAL 1 n) RR) (f (VNB-LAMBDA fti_ (INTERVAL 1 n) (- (ftx_ fti_) (eta fti_))))))
(notation! 'TRANSLATE-FN 'kind 'functoid 'arity 3
           'english "the translate x |-> $3(x - $2) on R^$1" 'noun "T_$2 $3")

(def-functoid 'REFLECT-J '(n f)
  '(VNB-LAMBDA ftx_ (FUN (INTERVAL 1 n) RR) (f (VNB-LAMBDA fti_ (INTERVAL 1 n) (- (ftx_ fti_))))))
(notation! 'REFLECT-J 'kind 'functoid 'arity 2
           'english "the reflection x |-> $2(-x) on R^$1" 'noun "J $2")

(def-functoid 'RN-SUMABS '(n x)
  '(FINSUM (COMMUTATIVE-RING-ADDITIVE-AG RR-NORMED-FIELD) (VNB-LAMBDA fti_ (INTERVAL 1 n) (abs (x fti_))) (INTERVAL 1 n)))
(notation! 'RN-SUMABS 'kind 'functoid 'arity 2
           'english "the sum of the absolute values of the coordinates of $2 in R^$1")
