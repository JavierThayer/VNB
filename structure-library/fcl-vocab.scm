;;; fcl-vocab.scm -- COMPLEX INTEGRABLE FUNCTIONS (complex L^1) ON A GENERAL MEASURE SPACE.  DEFINITIONS ONLY.
;;; Agent FT-CL1, 2026-12-06 (wave FT1, plan row 4 of scratchpad/triage/FOURIER-MAP-REPORT.md; new definitions,
;;; the user's to confirm).  DESTINATION: structure-library/fcl-vocab.scm.  Library: measure.
;;; Load window: after structure-library/complex-measure (COMPLEX-INTEGRAL, IS-COMPLEX-MEASURABLE-FN),
;;; structure-library/real-integral (IS-INTEGRABLE, INTEGRAL) and the product-measure vocabulary (X-SECTION-INTEGRAL,
;;; POS-PART, NEG-PART, CARTESIAN); before theorem-library/fcl-l1.
;;; Nothing is cited.
;;;
;;;   IS-C-INTEGRABLE(omega, ca, mu, f)   f : omega -> CC is integrable: its real and imaginary parts are
;;;                                       integrable real functions.  This is the same decomposition as
;;;                                       COMPLEX-INTEGRAL (complex-measure.scm): int f = int Re f + i int Im f,
;;;                                       with the same binder, so an unfolded IS-C-INTEGRABLE names literally
;;;                                       the two functions an unfolded COMPLEX-INTEGRAL integrates.  It is
;;;                                       equivalent to "f measurable and int abs(f) dmu finite"
;;;                                       (theorem c-integrable-iff-cl1-norm, fcl-l1.scm).
;;;   CL1-NORM(omega, ca, mu, f)          ||f||_1 = int abs(f) dmu, the integral (in [0, +inf]) of the
;;;                                       magnitude of f.
;;;
;;; BINDERS: cix_ (the binder of COMPLEX-INTEGRAL's own body, reused on purpose: see above).

(def-predicate 'IS-C-INTEGRABLE '(omega ca mu f)
  '(AND (IN f (FUN omega CC))
     (AND (IS-INTEGRABLE omega ca mu (VNB-LAMBDA cix_ omega (REAL-PART (f cix_))))
          (IS-INTEGRABLE omega ca mu (VNB-LAMBDA cix_ omega (IMAG-PART (f cix_)))))))
(notation! 'IS-C-INTEGRABLE 'kind 'predicate 'arity 4
           'english "$4 is an integrable complex function on $1 with respect to $3")

(def-functoid 'CL1-NORM '(omega ca mu f)
  '(INTEGRAL omega ca mu (VNB-LAMBDA cix_ omega (magnitude (f cix_)))))
(notation! 'CL1-NORM 'kind 'functoid 'arity 4
           'english "the L^1 norm of the complex function $4 with respect to $3"
           'noun "||$4||_1"
           'tex "\\|{$4}\\|_{1}")

;;;   CX-SECTION-INTEGRAL(xs, ys, cB, nu, f)   for f on cartesian(xs, ys) with values in CC: the function
;;;                                       x -> int f(x, y) dnu(y), written as signed-fubini writes the real one
;;;                                       (a section integral that is not finite counts as 0), applied to the real
;;;                                       and the imaginary part:  S(Re f)(x) + i S(Im f)(x).
;;; BINDERS: fcxs_ (the point of xs), sgx_ (signed-fubini's own binder), cix_ (as above).
(def-functoid 'CX-SECTION-INTEGRAL '(xs ys cb nu f)
  '(VNB-LAMBDA fcxs_ xs
     (+ ((VNB-LAMBDA sgx_ xs
           (- (IF (IN ((X-SECTION-INTEGRAL xs ys cb nu (POS-PART (CARTESIAN xs ys) (VNB-LAMBDA cix_ (CARTESIAN xs ys) (REAL-PART (f cix_))))) sgx_) RR)
                  ((X-SECTION-INTEGRAL xs ys cb nu (POS-PART (CARTESIAN xs ys) (VNB-LAMBDA cix_ (CARTESIAN xs ys) (REAL-PART (f cix_))))) sgx_)
                  0)
              (IF (IN ((X-SECTION-INTEGRAL xs ys cb nu (NEG-PART (CARTESIAN xs ys) (VNB-LAMBDA cix_ (CARTESIAN xs ys) (REAL-PART (f cix_))))) sgx_) RR)
                  ((X-SECTION-INTEGRAL xs ys cb nu (NEG-PART (CARTESIAN xs ys) (VNB-LAMBDA cix_ (CARTESIAN xs ys) (REAL-PART (f cix_))))) sgx_)
                  0)))
         fcxs_)
        (* +i
           ((VNB-LAMBDA sgx_ xs
              (- (IF (IN ((X-SECTION-INTEGRAL xs ys cb nu (POS-PART (CARTESIAN xs ys) (VNB-LAMBDA cix_ (CARTESIAN xs ys) (IMAG-PART (f cix_))))) sgx_) RR)
                     ((X-SECTION-INTEGRAL xs ys cb nu (POS-PART (CARTESIAN xs ys) (VNB-LAMBDA cix_ (CARTESIAN xs ys) (IMAG-PART (f cix_))))) sgx_)
                     0)
                 (IF (IN ((X-SECTION-INTEGRAL xs ys cb nu (NEG-PART (CARTESIAN xs ys) (VNB-LAMBDA cix_ (CARTESIAN xs ys) (IMAG-PART (f cix_))))) sgx_) RR)
                     ((X-SECTION-INTEGRAL xs ys cb nu (NEG-PART (CARTESIAN xs ys) (VNB-LAMBDA cix_ (CARTESIAN xs ys) (IMAG-PART (f cix_))))) sgx_)
                     0)))
            fcxs_)))))
(notation! 'CX-SECTION-INTEGRAL 'kind 'functoid 'arity 5
           'english "the function x -> integral of the complex function $5(x, .) with respect to $4"
           'noun "x -> int $5(x, y) d$4(y)")
