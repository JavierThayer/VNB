;;; fmg-gvocab.scm -- the bilinear form of C^n, a real matrix acting on C^n, and the matrix Gaussian of th-main Ex 7.5.
;;; DEFINITIONS ONLY.  Agent FT-MGAUSS, wave FT3.  Destination: structure-library/fmg-gvocab.scm.
;;; Library: operator-algebras (GAUSS-PHI-MAT uses CC-EXP, and RN-DOT / RN-MATACT of the measure library).
;;; Load window: after structure-library/fli-vocab (FT-LIN: RN-MATACT), flb-vocab (FT-LEB-B: RN-DOT); before
;;; theorem-library/fmg-gauss.
;;;
;;; A point of C^n is a function on INTERVAL(1, n) with complex values; a point of R^n is in FUN(INTERVAL(1, n), RR).
;;;
;;;   CN-BIL(n, u, v)          th-main Obs 7.4's bilinear form <u v> = sum_k u(k) v(k) on C^n (not the inner product)
;;;   CN-MATACT(n, m, u)       the real matrix m acting on the point u of C^n:  (m u)(k) = sum_j m(k, j) u(j)
;;;   GAUSS-PHI-MAT(n, xi, s)  th-main Ex 7.5: Phi_{xi,S}(x) = exp(-(<xi x> + 1/2 <S x, x>)) on R^n, for a real
;;;                            matrix s; FI (140): exp(-x . xi) K_S(x)

(def-functoid 'CN-BIL '(n u v)
  '(FINSUM (NORMED-AG-AS-ABELIAN-GROUP CC-NAG)
           (VNB-LAMBDA fmgk_ (INTERVAL 1 n) (* (u fmgk_) (v fmgk_)))
           (INTERVAL 1 n)))

(notation! 'CN-BIL 'kind 'functoid 'arity 3
           'english "the bilinear form <$2 $3> of C^$1")

(def-functoid 'CN-MATACT '(n m u)
  '(VNB-LAMBDA fmgk_ (INTERVAL 1 n)
     (FINSUM (NORMED-AG-AS-ABELIAN-GROUP CC-NAG)
             (VNB-LAMBDA fmgj_ (INTERVAL 1 n) (* (ENTRY m fmgk_ fmgj_) (u fmgj_)))
             (INTERVAL 1 n))))

(notation! 'CN-MATACT 'kind 'functoid 'arity 3
           'english "the real matrix $2 acting on the point $3 of C^$1")

(def-functoid 'GAUSS-PHI-MAT '(n xi s)
  '(VNB-LAMBDA fmgx_ (FUN (INTERVAL 1 n) RR)
     (CC-EXP (- (+ (CN-BIL n xi fmgx_) (* 1/2 (RN-DOT n fmgx_ ((RN-MATACT n s) fmgx_))))))))

(notation! 'GAUSS-PHI-MAT 'kind 'functoid 'arity 3
           'english "the matrix Gaussian x |-> exp(-(<$2 x> + 1/2 <$3 x, x>)) on R^$1")
