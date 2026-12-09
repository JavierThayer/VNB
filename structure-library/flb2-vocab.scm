;;; flb2-vocab.scm -- THE DILATE OF A FUNCTION ON R^n.  DEFINITIONS ONLY.
;;; Agent FT-L1B, wave FT3 (the open half of plan row 9; new definition, the user's to confirm).
;;; DESTINATION: structure-library/flb2-vocab.scm.  Library: measure (it names RN-DILATE of FT-LEB-B's
;;; flb-vocab and the product-measure vocabulary Y-SECTION-INTEGRAL, POS-PART, NEG-PART).  Load window: after
;;; structure-library/flb-vocab (RN-DILATE) and structure-library/product-measure; before theorem-library/flb2-l1b.
;;; Nothing is cited.
;;;
;;;   DILATE-FN(n, s, f)   x |-> f(s x) on R^n = FUN(INTERVAL(1, n), RR); s a real number.  For s /= 0 this is
;;;                        th-main's T_M f(x) = f(M^-1 x) with M = s^-1 I (section 7.2), the dilation of the
;;;                        Fourier rules.
;;;
;;; BINDERS: fdlx_ (nothing else binds it); flcys_ below.

(def-functoid 'DILATE-FN '(n s f)
  '(VNB-LAMBDA fdlx_ (FUN (INTERVAL 1 n) RR) (f ((RN-DILATE n s) fdlx_))))
(notation! 'DILATE-FN 'kind 'functoid 'arity 3
           'english "the dilate x |-> $3($2 x) on R^$1" 'noun "$3($2 .)")

;;;   CY-SECTION-INTEGRAL(xs, cb, nu, ys, f)   for f on cartesian(xs, ys) with values in CC: the function
;;;                                       y -> int f(x, y) dnu(x), written as signed-fubini-y writes the real one
;;;                                       (a section integral that is not finite counts as 0), applied to the real
;;;                                       and the imaginary part:  S(Re f)(y) + i S(Im f)(y).  The y-order twin of
;;;                                       FT-CL1's CX-SECTION-INTEGRAL.
;;; BINDERS: flcys_ (the point of ys), sgx_ (signed-fubini-y's own binder), cix_ (complex-integral's).
(def-functoid 'CY-SECTION-INTEGRAL '(xs cb nu ys f)
  '(VNB-LAMBDA flcys_ ys
     (+ ((VNB-LAMBDA sgx_ ys
           (- (IF (IN ((Y-SECTION-INTEGRAL xs cb nu ys (POS-PART (CARTESIAN xs ys) (VNB-LAMBDA cix_ (CARTESIAN xs ys) (REAL-PART (f cix_))))) sgx_) RR)
                  ((Y-SECTION-INTEGRAL xs cb nu ys (POS-PART (CARTESIAN xs ys) (VNB-LAMBDA cix_ (CARTESIAN xs ys) (REAL-PART (f cix_))))) sgx_)
                  0)
              (IF (IN ((Y-SECTION-INTEGRAL xs cb nu ys (NEG-PART (CARTESIAN xs ys) (VNB-LAMBDA cix_ (CARTESIAN xs ys) (REAL-PART (f cix_))))) sgx_) RR)
                  ((Y-SECTION-INTEGRAL xs cb nu ys (NEG-PART (CARTESIAN xs ys) (VNB-LAMBDA cix_ (CARTESIAN xs ys) (REAL-PART (f cix_))))) sgx_)
                  0)))
         flcys_)
        (* +i
           ((VNB-LAMBDA sgx_ ys
              (- (IF (IN ((Y-SECTION-INTEGRAL xs cb nu ys (POS-PART (CARTESIAN xs ys) (VNB-LAMBDA cix_ (CARTESIAN xs ys) (IMAG-PART (f cix_))))) sgx_) RR)
                     ((Y-SECTION-INTEGRAL xs cb nu ys (POS-PART (CARTESIAN xs ys) (VNB-LAMBDA cix_ (CARTESIAN xs ys) (IMAG-PART (f cix_))))) sgx_)
                     0)
                 (IF (IN ((Y-SECTION-INTEGRAL xs cb nu ys (NEG-PART (CARTESIAN xs ys) (VNB-LAMBDA cix_ (CARTESIAN xs ys) (IMAG-PART (f cix_))))) sgx_) RR)
                     ((Y-SECTION-INTEGRAL xs cb nu ys (NEG-PART (CARTESIAN xs ys) (VNB-LAMBDA cix_ (CARTESIAN xs ys) (IMAG-PART (f cix_))))) sgx_)
                     0)))
            flcys_)))))
(notation! 'CY-SECTION-INTEGRAL 'kind 'functoid 'arity 5
           'english "the function y -> integral of the complex function $5(., y) with respect to $3"
           'noun "y -> int $5(x, y) d$3(x)")
