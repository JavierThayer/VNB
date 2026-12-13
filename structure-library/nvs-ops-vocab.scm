;;; nvs-ops-vocab.scm -- the operator norm and the normed space of bounded linear maps
;;; between REAL normed spaces (functional-analysis, section 1.8; PARTIAL-B5, 2026-12-12).
;;;
;;; The notes write L(E, F) for the space of bounded linear maps E -> F, with the pointwise
;;; operations and the norm ||T|| = inf{C >= 0 : ||T eta|| <= C ||eta|| for all eta}.  The set
;;; L(E, F) is already HOM-BOUNDED-LINEAR(v, w) (theorem-library/categories.scm).  Two names are
;;; added here.
;;;
;;;   NVS-OPNORM(v, w, t) -- the operator norm of t : v -> w.  Same body as CNVS-OPNORM
;;;     (structure-library/cnvs-vocab.scm), which reads only VEC and VNRM: the supremum in RR of 0
;;;     and the ratios |t x|.recip|x| over the x with |x| =/= 0.  The 0 makes the set nonempty when
;;;     v is the zero space.
;;;
;;;   NVS-OPS(v, w) -- the NORMED-VECTOR-SPACE of bounded linear maps: the seven slots SCAL, VEC,
;;;     VADD, VZERO, VNEG, ACT, VNRM in the order of structure-library/normed-vector-space.scm, in
;;;     the form DUAL(m) has.
;;;
;;; The theorems (the operator norm is the least bound, the slots of NVS-OPS,
;;; IS-NORMED-VECTOR-SPACE(NVS-OPS(v, w)), agreement with CNVS-OPNORM and DUAL-NORM) are in
;;; theorem-library/partial-b5b-opnorm.scm.
;;;
;;; LOAD WINDOW: after theorem-library/categories (HOM-BOUNDED-LINEAR).  Library: analysis.

(def-functoid 'NVS-OPNORM '(nov_ now_ not_)
  '(SUP (SEP noa_ RR
          (OR (= noa_ 0)
              (FORSOME nox_ (AND (IN nox_ (VEC nov_))
                            (AND (NOT (= ((VNRM nov_) nox_) 0))
                                 (= noa_ (* ((VNRM now_) (not_ nox_)) (recip ((VNRM nov_) nox_)))))))))))

(def-functoid 'NVS-OPS '(nov_ now_)
  '(LIST (NORMED-FIELD-AS-COMMUTATIVE-RING RR-NORMED-FIELD)
         (HOM-BOUNDED-LINEAR nov_ now_)
         (VNB-LAMBDA (LIST nos_ not_) (CARTESIAN (HOM-BOUNDED-LINEAR nov_ now_) (HOM-BOUNDED-LINEAR nov_ now_))
           (VNB-LAMBDA nox_ (VEC nov_) ((VADD now_) (nos_ nox_) (not_ nox_))))
         (VNB-LAMBDA nox_ (VEC nov_) (VZERO now_))
         (VNB-LAMBDA not_ (HOM-BOUNDED-LINEAR nov_ now_)
           (VNB-LAMBDA nox_ (VEC nov_) ((VNEG now_) (not_ nox_))))
         (VNB-LAMBDA (LIST noc_ not_) (CARTESIAN RR (HOM-BOUNDED-LINEAR nov_ now_))
           (VNB-LAMBDA nox_ (VEC nov_) ((ACT now_) noc_ (not_ nox_))))
         (VNB-LAMBDA not_ (HOM-BOUNDED-LINEAR nov_ now_) (NVS-OPNORM nov_ now_ not_))))

(notation! 'NVS-OPNORM 'kind 'functoid 'arity 3 'english "the operator norm of $3")
(notation! 'NVS-OPS 'kind 'functoid 'arity 2
           'english "the normed space of bounded linear maps from $1 to $2")
