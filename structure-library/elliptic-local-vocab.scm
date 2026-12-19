;;; elliptic-local-vocab.scm -- distributions (th-main 8.45) and elliptic operators on an open set (th-main sec. 9.2).
;;; Vocabulary only.  (PARTIAL-B50, 2026-12-15.)
;;; u is an open subset of R^n, R^n the set FUN(INTERVAL(1, n), RR).  D_i = -i d/dx_i.

(def-functoid 'DISTRIBUTIONS '(n u)
  '(SEP edsw_ (GEN-FUNCTIONS n u)
     (FORALL edsf_ (IMPLIES (IN edsf_ (TEST-FNS n u))
       (FORSOME edss_ (AND (IN edss_ RR) (IN (GEN-MUL-EXT n u edsf_ edsw_) (SOBOLEV-H n edss_))))))))
(notation! 'DISTRIBUTIONS 'kind 'functoid 'arity 2
           'english "the distributions on the open set $2 of R^$1: the generalized functions w such that f w is in some H^s(R^$1), for every test function f on $2"
           'noun "D($2)"
           'tex "\\mathbf{D}({$2})")

(def-predicate 'IS-ONE-NEAR-SUPPORT '(n u f g)
  '(AND (IN f (TEST-FNS n u))
   (AND (IN g (TEST-FNS n u))
   (AND (FORALL eony_ (IMPLIES (IN eony_ u) (AND (IN (g eony_) RR) (<= 0 (g eony_)))))
    (FORSOME eonv_ (AND (IS-OPEN (NVS-METRIC-SPACE (RN n)) eonv_)
      (AND (IN eonv_ (POWER u))
       (AND (SUBSET (FN-SUPPORT n u f) eonv_)
            (FORALL eony_ (IMPLIES (IN eony_ eonv_) (= (g eony_) 1)))))))))))
(notation! 'IS-ONE-NEAR-SUPPORT 'kind 'predicate 'arity 4
           'english "$3 and $4 are test functions on $2 in R^$1, $4 >= 0, and $4 is 1 on an open neighbourhood of the support of $3"
           'tex "{$3} \\prec {$4}")

(def-predicate 'IS-SECOND-ORDER-OP-ON '(n u eoa_ eob_ eoc_ p)
  '(AND (IN eoa_ (FUN (INTERVAL 1 n) (FUN (INTERVAL 1 n) (FUN u CC))))
   (AND (FORALL eoi_ (IMPLIES (IN eoi_ (INTERVAL 1 n)) (FORALL eoj_ (IMPLIES (IN eoj_ (INTERVAL 1 n)) (IS-SMOOTH-ON n u ((eoa_ eoi_) eoj_))))))
   (AND (IN eob_ (FUN (INTERVAL 1 n) (FUN u CC)))
   (AND (FORALL eoi_ (IMPLIES (IN eoi_ (INTERVAL 1 n)) (IS-SMOOTH-ON n u (eob_ eoi_))))
   (AND (IN eoc_ (FUN u CC))
   (AND (IS-SMOOTH-ON n u eoc_)
   (AND (IN p (FUN (TEST-FNS n u) (TEST-FNS n u)))
    (FORALL eof_ (IMPLIES (IN eof_ (TEST-FNS n u))
     (FORALL eoy_ (IMPLIES (IN eoy_ u)
      (= ((p eof_) eoy_)
         (+ (FINSUM (NORMED-AG-AS-ABELIAN-GROUP CC-NAG)
              (VNB-LAMBDA eoi_ (INTERVAL 1 n)
                (FINSUM (NORMED-AG-AS-ABELIAN-GROUP CC-NAG)
                  (VNB-LAMBDA eoj_ (INTERVAL 1 n)
                    (* (((eoa_ eoi_) eoj_) eoy_) (- ((PARTIAL-D n u eoi_ (PARTIAL-D n u eoj_ eof_)) eoy_))))
                  (INTERVAL 1 n)))
              (INTERVAL 1 n))
            (+ (FINSUM (NORMED-AG-AS-ABELIAN-GROUP CC-NAG)
                 (VNB-LAMBDA eoi_ (INTERVAL 1 n) (* ((eob_ eoi_) eoy_) (* (- +i) ((PARTIAL-D n u eoi_ eof_) eoy_))))
                 (INTERVAL 1 n))
               (* (eoc_ eoy_) (eof_ eoy_)))))))))))))))))
(notation! 'IS-SECOND-ORDER-OP-ON 'kind 'predicate 'arity 6
           'english "$6 is the differential operator sum_ij $3_ij D_i D_j + sum_i $4_i D_i + $5 on the test functions on the open set $2 of R^$1, D_i = -i d/dx_i, with smooth coefficients")

(def-predicate 'IS-ELLIPTIC-ON '(n u p)
  '(FORSOME eoa_ (FORSOME eob_ (FORSOME eoc_
     (AND (IS-SECOND-ORDER-OP-ON n u eoa_ eob_ eoc_ p)
     (AND (FORALL eoy_ (IMPLIES (IN eoy_ u)
            (FORALL eoi_ (IMPLIES (IN eoi_ (INTERVAL 1 n)) (FORALL eoj_ (IMPLIES (IN eoj_ (INTERVAL 1 n))
              (AND (IN (((eoa_ eoi_) eoj_) eoy_) RR) (= (((eoa_ eoi_) eoj_) eoy_) (((eoa_ eoj_) eoi_) eoy_)))))))))
      (FORALL eoy_ (IMPLIES (IN eoy_ u)
       (FORSOME eog_ (AND (IN eog_ RR) (AND (< 0 eog_)
         (FORALL eox_ (IMPLIES (IN eox_ (FUN (INTERVAL 1 n) RR))
          (<= (* eog_ (FINSUM (NORMED-AG-AS-ABELIAN-GROUP CC-NAG) (VNB-LAMBDA eoi_ (INTERVAL 1 n) (* (eox_ eoi_) (eox_ eoi_))) (INTERVAL 1 n)))
              (FINSUM (NORMED-AG-AS-ABELIAN-GROUP CC-NAG)
                (VNB-LAMBDA eoi_ (INTERVAL 1 n)
                  (FINSUM (NORMED-AG-AS-ABELIAN-GROUP CC-NAG)
                    (VNB-LAMBDA eoj_ (INTERVAL 1 n) (* (((eoa_ eoi_) eoj_) eoy_) (* (eox_ eoi_) (eox_ eoj_))))
                    (INTERVAL 1 n)))
                (INTERVAL 1 n))))))))))))))))
(notation! 'IS-ELLIPTIC-ON 'kind 'predicate 'arity 3
           'english "$3 is an elliptic differential operator of order 2 on the open set $2 of R^$1: the matrix of its leading coefficients is real and symmetric and, at every point x of $2, >= g I for some g > 0 that may depend on x")
