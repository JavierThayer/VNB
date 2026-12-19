;;; ba-spec-vocab.scm -- BanachAlgebras.pdf ch. 1 sec. 9: M(X), spectral homomorphisms, spectral measures (Def 1.61),
;;; and the integral of a bounded measurable function against a complex measure.
;;; DEFINITIONS ONLY.  Agent BA-1125-C, 2026-11-25.  DESTINATION: structure-library/ba-spec-vocab.scm.
;;; Library: operator-algebras.  Load window: after structure-library/complex-measure.scm (IS-COMPLEX-MEASURE,
;;; IS-COMPLEX-MEASURABLE-FN, COMPLEX-INTEGRAL, IS-FINITE-MEASURE), structure-library/integral.scm (INDICATOR),
;;; structure-library/ba-ops-vocab.scm (BH-ALGEBRA), structure-library/ba-vocab.scm (IS-STAR-HOM).
;;;
;;;   BMEAS(omega, ca)        the bounded measurable complex functions on (omega, ca): the notes' M(X) as a set
;;;   MEAS-SUP-NORM(omega, f) ESUP of {|f(x)| : x in omega}
;;;   MEAS-ALGEBRA(omega, ca) the 10-tuple of the UNITAL-INVOLUTIVE-BANACH-ALGEBRA shape on BMEAS(omega, ca), with
;;;                           pointwise operations, the sup norm, the constant 1 and pointwise conjugation (the
;;;                           layout of CCONT-ALGEBRA, ba-cx-vocab.scm).  Not modulo null sets: the notes' M(X).
;;;   SPECTRAL-MEASURE(omega, ca, v, pi, xi, eta)   A |-> <pi(1_A) xi | eta> on ca   (28)
;;;   IS-SPECTRAL-HOMOMORPHISM(omega, ca, v, pi)    Def 1.61: (omega, ca) a measurable space, v a Hilbert space, pi a
;;;                           unital *-homomorphism M(X) -> L(H) (a representation, decision D3), and every
;;;                           S_pi(xi, eta) a complex measure on ca.
;;;   IS-COMPLEX-MEASURE-INTEGRAL(omega, ca, nu, u, c)   c is the integral of u against the complex measure nu:
;;;                           for EVERY decomposition nu = m1 - m2 + i (m3 - m4) into four finite measures (the
;;;                           tree's IS-COMPLEX-MEASURE), c = int u dm1 - int u dm2 + i (int u dm3 - int u dm4).
;;;                           Stated over every decomposition, so no choice of one is made and the independence
;;;                           of the decomposition is part of what a theorem concluding it proves.
;;;
;;; Binders smf_ smg_ smp_ smc_ smx_ sma_ smxi_ smeta_ smm1_ .. smm4_ smb_, used by no other file.

(def-functoid 'BMEAS '(omega ca)
  '(SEP smf_ (FUN omega CC)
     (AND (IS-COMPLEX-MEASURABLE-FN omega ca smf_)
          (FORSOME smc_ (AND (IN smc_ RR) (FORALL smx_ (IMPLIES (IN smx_ omega) (<= (magnitude (smf_ smx_)) smc_))))))))

(def-functoid 'MEAS-SUP-NORM '(omega smf_)
  '(ESUP (IMAGE (VNB-LAMBDA smp_ omega (magnitude (smf_ smp_))) omega)))

(def-functoid 'MEAS-VADD '(omega ca)
  '(VNB-LAMBDA (LIST smf_ smg_) (CARTESIAN (BMEAS omega ca) (BMEAS omega ca))
     (VNB-LAMBDA smp_ omega (+ (smf_ smp_) (smg_ smp_)))))
(def-functoid 'MEAS-VZERO '(omega)
  '(VNB-LAMBDA smp_ omega 0))
(def-functoid 'MEAS-VNEG '(omega ca)
  '(VNB-LAMBDA smf_ (BMEAS omega ca) (VNB-LAMBDA smp_ omega (- (smf_ smp_)))))
(def-functoid 'MEAS-ACT '(omega ca)
  '(VNB-LAMBDA (LIST smc_ smf_) (CARTESIAN CC (BMEAS omega ca))
     (VNB-LAMBDA smp_ omega (* smc_ (smf_ smp_)))))
(def-functoid 'MEAS-VNRM '(omega ca)
  '(VNB-LAMBDA smf_ (BMEAS omega ca) (MEAS-SUP-NORM omega smf_)))
(def-functoid 'MEAS-VMUL '(omega ca)
  '(VNB-LAMBDA (LIST smf_ smg_) (CARTESIAN (BMEAS omega ca) (BMEAS omega ca))
     (VNB-LAMBDA smp_ omega (* (smf_ smp_) (smg_ smp_)))))
(def-functoid 'MEAS-VONE '(omega)
  '(VNB-LAMBDA smp_ omega 1))
(def-functoid 'MEAS-VSTAR '(omega ca)
  '(VNB-LAMBDA smf_ (BMEAS omega ca) (VNB-LAMBDA smp_ omega (conjugate (smf_ smp_)))))

(def-functoid 'MEAS-ALGEBRA '(omega ca)
  '(LIST (NORMED-FIELD-AS-COMMUTATIVE-RING CC-NORMED-FIELD) (BMEAS omega ca) (MEAS-VADD omega ca)
         (MEAS-VZERO omega) (MEAS-VNEG omega ca) (MEAS-ACT omega ca) (MEAS-VNRM omega ca)
         (MEAS-VMUL omega ca) (MEAS-VONE omega) (MEAS-VSTAR omega ca)))

(def-functoid 'SPECTRAL-MEASURE '(omega ca v smf_ smxi_ smeta_)
  '(VNB-LAMBDA sma_ ca ((IP v) ((smf_ (INDICATOR omega sma_)) smxi_) smeta_)))

(def-predicate 'IS-SPECTRAL-HOMOMORPHISM '(omega ca v smf_)
  '(AND (IS-SIGMA-ALGEBRA omega ca)
     (AND (IS-HILBERT-SPACE v)
       (AND (IS-STAR-HOM (MEAS-ALGEBRA omega ca) (BH-ALGEBRA v) smf_)
            (FORALL smxi_ (IMPLIES (IN smxi_ (VEC v))
              (FORALL smeta_ (IMPLIES (IN smeta_ (VEC v))
                (IS-COMPLEX-MEASURE omega ca (SPECTRAL-MEASURE omega ca v smf_ smxi_ smeta_))))))))))

(def-predicate 'IS-COMPLEX-MEASURE-INTEGRAL '(omega ca smb_ smf_ smc_)
  '(FORALL smm1_ (FORALL smm2_ (FORALL smm3_ (FORALL smm4_
     (IMPLIES (IS-FINITE-MEASURE omega ca smm1_)
       (IMPLIES (IS-FINITE-MEASURE omega ca smm2_)
         (IMPLIES (IS-FINITE-MEASURE omega ca smm3_)
           (IMPLIES (IS-FINITE-MEASURE omega ca smm4_)
             (IMPLIES (FORALL sma_ (IMPLIES (IN sma_ ca)
                        (= (smb_ sma_) (+ (- (smm1_ sma_) (smm2_ sma_)) (* +i (- (smm3_ sma_) (smm4_ sma_)))))))
               (= smc_ (+ (- (COMPLEX-INTEGRAL omega ca smm1_ smf_) (COMPLEX-INTEGRAL omega ca smm2_ smf_))
                          (* +i (- (COMPLEX-INTEGRAL omega ca smm3_ smf_) (COMPLEX-INTEGRAL omega ca smm4_ smf_)))))))))))))))

(notation! 'BMEAS 'kind 'functoid 'arity 2 'english "the bounded measurable complex functions on $1 with $2" 'tex "\\mathbf{M}^{b}($1)")
(notation! 'MEAS-SUP-NORM 'kind 'functoid 'arity 2 'english "the supremum norm of $2 on $1")
(notation! 'MEAS-VADD 'kind 'functoid 'arity 2 'english "pointwise addition on M($1)")
(notation! 'MEAS-VZERO 'kind 'functoid 'arity 1 'english "the zero function on $1")
(notation! 'MEAS-VNEG 'kind 'functoid 'arity 2 'english "pointwise negation on M($1)")
(notation! 'MEAS-ACT 'kind 'functoid 'arity 2 'english "pointwise scalar multiplication on M($1)")
(notation! 'MEAS-VNRM 'kind 'functoid 'arity 2 'english "the supremum norm on M($1)")
(notation! 'MEAS-VMUL 'kind 'functoid 'arity 2 'english "pointwise multiplication on M($1)")
(notation! 'MEAS-VONE 'kind 'functoid 'arity 1 'english "the constant function 1 on $1")
(notation! 'MEAS-VSTAR 'kind 'functoid 'arity 2 'english "pointwise conjugation on M($1)")
(notation! 'MEAS-ALGEBRA 'kind 'functoid 'arity 2 'english "the C*-algebra of bounded measurable complex functions on $1 with $2"
           'tex "\\mathbf{M}^{b}($1)")
(notation! 'SPECTRAL-MEASURE 'kind 'functoid 'arity 6 'english "the spectral measure of $4 at $5 and $6")
(notation! 'IS-SPECTRAL-HOMOMORPHISM 'kind 'predicate 'arity 4
           'english "$4 is a spectral homomorphism of the measurable space $1 with $2 on the Hilbert space $3")
(notation! 'IS-COMPLEX-MEASURE-INTEGRAL 'kind 'predicate 'arity 5
           'english "$5 is the integral of $4 with respect to the complex measure $3")
