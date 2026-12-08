;;; cmg-vocab.scm -- complex symmetric matrices with positive definite real part (FI's H+), their Gaussians
;;; K_M, the inverse M^{-1} and the branch sqrt(det M) of FI Def 4.10/4.11.
;;; DEFINITIONS ONLY.  Agent CC-MAT, wave FT3 (2026-12-07).  Destination: structure-library/cmg-vocab.scm.
;;; Library: operator-algebras (beside fmg-gvocab: CN-BIL, CN-MATACT, CC-EXP, CC-LOG).
;;; Load window: after structure-library/fmg-gvocab, fmg-mvocab, fsd-vocab and analytic-log; before
;;; theorem-library/cmg-*.scm.
;;;
;;; A complex n x n matrix is an element of MAT(n, n, CC) (MAT, ENTRY, MATOF and DET are ring-generic).  A point
;;; of C^n is a function on INTERVAL(1, n) with complex values; a point of R^n is in FUN(INTERVAL(1, n), RR).
;;;
;;;   GAUSS-PHI-DIAG(n, z, v)        x |-> exp(-(sum_k z(k) x(k) + 1/2 v(k) x(k)^2)) on R^n, z, v in C^n: the
;;;                                  diagonal Gaussian, one complex variance per coordinate
;;;   CMAT-RE(n, m), CMAT-IM(n, m)   the real and imaginary parts of the complex n x n matrix m, real matrices
;;;   IS-HPLUS-MAT(n, m)             FI 4.2: m = S + iT in H+(W_C): m a complex n x n matrix, S = Re m real
;;;                                  positive definite (so symmetric), T = Im m real symmetric
;;;   IS-HPLUS-DIAG(n, m, r, q, l)   a simultaneous diagonalisation of S and T (FI proof of Prop 4.12):
;;;                                  r, q real n x n, q r = I = r q, r^T r = S, r^T diag(l) r = T, l in R^n
;;;                                  (r = O^T S^{1/2}, l the eigenvalues of S^{-1/2} T S^{-1/2})
;;;   GAUSS-PHI-CMAT(n, xi, m)       FI (140)'s integrand x |-> exp(-x . xi) K_m(x) = exp(-(<xi x> + 1/2 <m x, x>))
;;;                                  on R^n, xi in C^n, <., .> = CN-BIL, m x = CN-MATACT
;;;   CN-GAUSS-K(n, m, z)            FI (134): K_m(z) = exp(-1/2 <m z, z>) at a point z of C^n
;;;   SQRT-DET-H(n, m)               FI Def 4.11: sqrt(det m) = exp(1/2 lgdet m),
;;;                                  lgdet m = log det S + sum_k log(1 + i l(k)) (FI Def 4.10), read off any
;;;                                  diagonalisation (independence of the choice is a theorem)
;;;
;;; M^{-1} is not a defined term: FI's K_{M^{-1}}(i xi) = exp(1/2 <M^{-1} xi, xi>) is stated through a point z of
;;; C^n with M z = xi (CN-MATACT(n, m, z) = xi pointwise); cmg-hplus-inverse-exists gives one.

(def-functoid 'GAUSS-PHI-DIAG '(n z v)
  '(VNB-LAMBDA gphx_ (FUN (INTERVAL 1 n) RR)
     (CC-EXP (- (FINSUM (NORMED-AG-AS-ABELIAN-GROUP CC-NAG)
                        (VNB-LAMBDA gphk_ (INTERVAL 1 n)
                          (+ (* (z gphk_) (gphx_ gphk_)) (* (* 1/2 (v gphk_)) (* (gphx_ gphk_) (gphx_ gphk_)))))
                        (INTERVAL 1 n))))))
(notation! 'GAUSS-PHI-DIAG 'kind 'functoid 'arity 3
           'english "the diagonal Gaussian x |-> exp(-sum_k ($2(k) x(k) + $3(k)/2 x(k)^2)) on R^$1")

(def-functoid 'CMAT-RE '(n m)
  '(MATOF n n (VNB-LAMBDA (LIST cmgi_ cmgj_) (CARTESIAN (INTERVAL 1 n) (INTERVAL 1 n))
     (REAL-PART (ENTRY m cmgi_ cmgj_)))))
(notation! 'CMAT-RE 'kind 'functoid 'arity 2
           'english "the real part of the complex $1 x $1 matrix $2")

(def-functoid 'CMAT-IM '(n m)
  '(MATOF n n (VNB-LAMBDA (LIST cmgi_ cmgj_) (CARTESIAN (INTERVAL 1 n) (INTERVAL 1 n))
     (IMAG-PART (ENTRY m cmgi_ cmgj_)))))
(notation! 'CMAT-IM 'kind 'functoid 'arity 2
           'english "the imaginary part of the complex $1 x $1 matrix $2")

(def-predicate 'IS-HPLUS-MAT '(n m)
  '(AND (IN m (MAT n n CC))
     (AND (IS-POS-DEF-MAT n (CMAT-RE n m))
          (IS-SYMMETRIC-MAT n (CMAT-IM n m)))))
(notation! 'IS-HPLUS-MAT 'kind 'predicate 'arity 2
           'english "$2 is a complex symmetric $1 x $1 matrix with positive definite real part")

(def-predicate 'IS-HPLUS-DIAG '(n m r q l)
  '(AND (IN r (MAT n n RR))
     (AND (IN q (MAT n n RR))
       (AND (IN l (FUN (INTERVAL 1 n) RR))
         (AND (= (MATMUL (FIELD-AS-INTEGRAL-DOMAIN RR-FIELD) q r) (IDENTMAT (FIELD-AS-INTEGRAL-DOMAIN RR-FIELD) n))
           (AND (= (MATMUL (FIELD-AS-INTEGRAL-DOMAIN RR-FIELD) r q) (IDENTMAT (FIELD-AS-INTEGRAL-DOMAIN RR-FIELD) n))
             (AND (= (MATMUL (FIELD-AS-INTEGRAL-DOMAIN RR-FIELD) (TRANSPOSE r n n) r) (CMAT-RE n m))
                  (= (MATMUL (FIELD-AS-INTEGRAL-DOMAIN RR-FIELD)
                             (MATMUL (FIELD-AS-INTEGRAL-DOMAIN RR-FIELD) (TRANSPOSE r n n) (RDIAGMAT n l)) r)
                     (CMAT-IM n m)))))))))
(notation! 'IS-HPLUS-DIAG 'kind 'predicate 'arity 5
           'english "$3, $4, $5 diagonalise the real and imaginary parts of $2 at once: $4 $3 = I = $3 $4, $3^T $3 = Re $2, $3^T diag($5) $3 = Im $2")

(def-functoid 'GAUSS-PHI-CMAT '(n xi m)
  '(VNB-LAMBDA cmgx_ (FUN (INTERVAL 1 n) RR)
     (CC-EXP (- (+ (CN-BIL n xi cmgx_) (* 1/2 (CN-BIL n (CN-MATACT n m cmgx_) cmgx_)))))))
(notation! 'GAUSS-PHI-CMAT 'kind 'functoid 'arity 3
           'english "the Gaussian x |-> exp(-(<$2 x> + 1/2 <$3 x, x>)) on R^$1, $3 complex")

(def-functoid 'CN-GAUSS-K '(n m z)
  '(CC-EXP (- (* 1/2 (CN-BIL n (CN-MATACT n m z) z)))))
(notation! 'CN-GAUSS-K 'kind 'functoid 'arity 3
           'english "K_$2($3) = exp(-1/2 <$2 $3, $3>) on C^$1")

(def-functoid 'SQRT-DET-H '(n m)
  '(IOTA cmgw_
     (FORSOME cmgr_ (FORSOME cmgq_ (FORSOME cmgl_
       (AND (IS-HPLUS-DIAG n m cmgr_ cmgq_ cmgl_)
            (= cmgw_ (CC-EXP (* 1/2 (+ (CC-LOG (DET (FIELD-AS-INTEGRAL-DOMAIN RR-FIELD) n (CMAT-RE n m)))
                                       (FINSUM (NORMED-AG-AS-ABELIAN-GROUP CC-NAG)
                                               (VNB-LAMBDA cmgk_ (INTERVAL 1 n) (CC-LOG (+ 1 (* +i (cmgl_ cmgk_)))))
                                               (INTERVAL 1 n))))))))))))
(notation! 'SQRT-DET-H 'kind 'functoid 'arity 2
           'english "the branch sqrt(det $2) = exp(1/2 lgdet $2) of FI Def 4.11, $2 in H+ of size $1")
