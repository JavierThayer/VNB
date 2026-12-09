;;; fga-vocab.scm -- the Gaussians Phi_{z,sigma} of th-main (7.2).
;;; DEFINITIONS ONLY.  Agent FT-GAUSS1, wave FT3 (2026-12-06).  Destination: structure-library/fga-vocab.scm.
;;; Library: measure.  Load window: after structure-library/rn-vocab (FUN(INTERVAL(1, n), RR) is a point of
;;; R^n, the user's option A); before theorem-library/fga-*.scm.
;;;
;;;   GAUSS-PHI(n, z, sigma)   th-main (7.2): x |-> exp(-(<z x> + sigma/2 x.x)) on R^n, z in CC^n (a function on
;;;                            INTERVAL(1, n) with complex values), <z x> = sum_k z(k) x(k) the bilinear form of
;;;                            Obs. 7.4, x.x = sum_k x(k)^2; one finite sum over INTERVAL(1, n) in CC.
;;;   GAUSS-PHI1(z, sigma)     the case n = 1 written on the line RR: x |-> exp(-(z x + sigma/2 x^2)).
;;;                            FI Prop 4.5's integrand exp(-(u x + 1/2 v x^2)) is GAUSS-PHI1(u, v).

(def-functoid 'GAUSS-PHI '(n z sigma)
  '(VNB-LAMBDA gphx_ (FUN (INTERVAL 1 n) RR)
     (CC-EXP (- (FINSUM (NORMED-AG-AS-ABELIAN-GROUP CC-NAG)
                        (VNB-LAMBDA gphk_ (INTERVAL 1 n)
                          (+ (* (z gphk_) (gphx_ gphk_)) (* (* 1/2 sigma) (* (gphx_ gphk_) (gphx_ gphk_)))))
                        (INTERVAL 1 n))))))
(notation! 'GAUSS-PHI 'kind 'functoid 'arity 3
           'english "the Gaussian x |-> exp(-(<$2 x> + $3/2 x.x)) on R^$1")

(def-functoid 'GAUSS-PHI1 '(z sigma)
  '(VNB-LAMBDA gphx_ RR (CC-EXP (- (+ (* z gphx_) (* (* 1/2 sigma) (* gphx_ gphx_)))))))
(notation! 'GAUSS-PHI1 'kind 'functoid 'arity 2
           'english "the Gaussian x |-> exp(-($1 x + $2/2 x^2)) on the line")
