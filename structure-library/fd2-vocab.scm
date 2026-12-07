;;; fd2-vocab.scm -- CONVOLUTION on R^n (FI Def 4.22).  Agent FT-DENSE2, wave FT3 (2026-12-07).
;;; Destination: structure-library/fd2-vocab.scm (definitions only, no proof).
;;;   CONVOLVE(n, f, g)   the convolution f * g: x |-> int f(x - y) g(y) dy over R^n (Lebesgue measure, Borel sets),
;;;                       the complex integral of y |-> f(x - y) g(y).  The value is the complex integral whether or
;;;                       not the integrand is integrable; the theorems say when it is.

(def-functoid 'CONVOLVE '(n f g)
  '(VNB-LAMBDA fcvx_ (FUN (INTERVAL 1 n) RR)
     (COMPLEX-INTEGRAL (FUN (INTERVAL 1 n) RR) (BOREL-SETS (RN-MS n)) (LEB n)
       (VNB-LAMBDA fcvy_ (FUN (INTERVAL 1 n) RR)
         (* (f (VNB-LAMBDA fti_ (INTERVAL 1 n) (- (fcvx_ fti_) (fcvy_ fti_)))) (g fcvy_))))))
(notation! 'CONVOLVE 'kind 'functoid 'arity 3
           'english "the convolution of $2 and $3 on R^$1" 'noun "$2 * $3")
