;;; mmg-rn-ems-vocab.scm -- R^n with the Euclidean metric (construction-of-measures.pdf Example 7.27,
;;; Corollary 7.29: "R^n with the Euclidean metric").
;;; DEFINITIONS ONLY.  Bundle MC7-E1 (wave M67, 2026-12-08).  Helper prefix mmg-.
;;; DESTINATION: structure-library/rn-ems-vocab.scm.  Library: measure.
;;; Load window: after structure-library/flb-vocab (RN-ENORM);
;;; before theorem-library/rn-euclidean.
;;;
;;; RN-EMS(n)   the metric space [R^n, d_E] with d_E(u, v) = rn-enorm(n, u - v) = sqrt(sum_i (u_i - v_i)^2).
;;;             RN-MS(n) is R^n with the sup metric (FT-LEB-A); the two are Lipschitz equivalent
;;;             (rn-ems-sup-compare in theorem-library/rn-euclidean.scm).
;;;
;;; BINDERS: remn_ remu_ remv_ remi_; none folds onto a class name, an accessor or a registered constant.

(def-functoid 'RN-EMS '(remn_)
  '(LIST (FUN (INTERVAL 1 remn_) RR)
         (VNB-LAMBDA (LIST remu_ remv_) (CARTESIAN (FUN (INTERVAL 1 remn_) RR) (FUN (INTERVAL 1 remn_) RR))
           (RN-ENORM remn_ (VNB-LAMBDA remi_ (INTERVAL 1 remn_) (- (remu_ remi_) (remv_ remi_)))))))
(notation! 'RN-EMS 'kind 'functoid 'arity 1
           'english "$1-dimensional Euclidean space R^$1 with the Euclidean metric")
