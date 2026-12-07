;;; flb-vocab.scm -- R^n: affine coordinate maps (translation, reflection, dilation); the Euclidean
;;; dot product and norm.
;;; DEFINITIONS ONLY.  Agent FT-LEB-B, wave FT2 (2026-12-06).  Destination: structure-library/flb-vocab.scm.
;;; Library: measure.  Load window: after structure-library/fla-vocab (FT-LEB-A) and
;;; structure-library/rn-vocab; before theorem-library/flb-leb.scm.
;;;
;;; A point of R^n is a function on INTERVAL(1, n) (rn-vocab, the user's option A).
;;;
;;;   RN-AFFINE(n, s, c)   the map x |-> s x + c of R^n, s a real scalar, c a point:
;;;                        (s x + c)(i) = s x(i) + c(i)
;;;   TRANSLATE-RN(n, c)   x |-> x + c        (= RN-AFFINE(n, 1, c))
;;;   RN-REFLECT(n)        x |-> -x           (= RN-AFFINE(n, -1, 0))
;;;   RN-DILATE(n, s)      x |-> s x          (= RN-AFFINE(n, s, 0))
;;;   RN-DOT(n, x, y)      the Euclidean dot product x(1) y(1) + ... + x(n) y(n) (a FINSUM over
;;;                        INTERVAL(1, n) in the reals, the form of cauchy-schwarz-finite)
;;;   RN-ENORM(n, x)       the Euclidean norm sqrt(RN-DOT(n, x, x))
;;;
;;; The three named maps are instances of RN-AFFINE by definition, so every law proved for RN-AFFINE
;;; reaches them by one unfold.

(def-functoid 'RN-AFFINE '(n s c)
  '(VNB-LAMBDA fafx_ (FUN (INTERVAL 1 n) RR)
     (VNB-LAMBDA fafi_ (INTERVAL 1 n) (+ (* s (fafx_ fafi_)) (c fafi_)))))
(notation! 'RN-AFFINE 'kind 'functoid 'arity 3
           'english "the map x |-> $2 x + $3 of R^$1")

(def-functoid 'TRANSLATE-RN '(n c) '(RN-AFFINE n 1 c))
(notation! 'TRANSLATE-RN 'kind 'functoid 'arity 2
           'english "the translation x |-> x + $2 of R^$1")

(def-functoid 'RN-REFLECT '(n) '(RN-AFFINE n (- 1) (VNB-LAMBDA fli_ (INTERVAL 1 n) 0)))
(notation! 'RN-REFLECT 'kind 'functoid 'arity 1
           'english "the reflection x |-> -x of R^$1")

(def-functoid 'RN-DILATE '(n s) '(RN-AFFINE n s (VNB-LAMBDA fli_ (INTERVAL 1 n) 0)))
(notation! 'RN-DILATE 'kind 'functoid 'arity 2
           'english "the dilation x |-> $2 x of R^$1")

(def-functoid 'RN-DOT '(n x y)
  '(FINSUM (COMMUTATIVE-RING-ADDITIVE-AG RR-NORMED-FIELD)
           (VNB-LAMBDA frdi_ (INTERVAL 1 n) (* (x frdi_) (y frdi_)))
           (INTERVAL 1 n)))
(notation! 'RN-DOT 'kind 'functoid 'arity 3
           'english "the Euclidean dot product of $2 and $3 in R^$1")

(def-functoid 'RN-ENORM '(n x) '(SQRT (RN-DOT n x x)))
(notation! 'RN-ENORM 'kind 'functoid 'arity 2
           'english "the Euclidean norm of $2 in R^$1")
