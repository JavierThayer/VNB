;;; elliptic-op-vocab.scm -- elliptic operators of order 2 on R^n, th-main sec. 9.1 (PARTIAL-B49B, 2026-12-15).
;;; The derivation D_i of the notes is - i d/dx_i, so that it is symmetric.

(def-functoid 'SOBOLEV-PAIRING '(n v u)
  '((IP (SOBOLEV-H-SPACE n -1)) v ((GEN-ID-LAP n) u)))
(notation! 'SOBOLEV-PAIRING 'kind 'functoid 'arity 3
           'english "the pairing of $2 in H^-1(R^$1) with $3 in H^1(R^$1), linear in $2 and antilinear in $3"
           'tex "\\langle {$2} \\mid {$3}\\rangle")

(def-predicate 'IS-COERCIVE-OP '(n p)
  '(AND (IN p (BOUNDED-OPS (SOBOLEV-H-SPACE n 1) (SOBOLEV-H-SPACE n -1)))
     (FORSOME coc1_ (AND (IN coc1_ RR) (AND (< 0 coc1_)
       (FORSOME coc0_ (AND (IN coc0_ RR) (AND (< 0 coc0_)
         (FORALL cou_ (IMPLIES (IN cou_ (SOBOLEV-H n 1))
           (<= (- (* coc1_ (* (SOBOLEV-NORM n 1 cou_) (SOBOLEV-NORM n 1 cou_))) (* coc0_ (* (SOBOLEV-NORM n 0 cou_) (SOBOLEV-NORM n 0 cou_))))
               (real-part (SOBOLEV-PAIRING n (p cou_) cou_)))))))))))))
(notation! 'IS-COERCIVE-OP 'kind 'predicate 'arity 2
           'english "$2 is a coercive operator from H^1(R^$1) to H^-1(R^$1): Re <$2 u | u> >= c1 ||u||_1^2 - c0 ||u||_0^2 for some c1, c0 > 0")

(def-predicate 'IS-SECOND-ORDER-OP '(n eoa_ eob_ eoc_ p)
  '(AND (IN eoa_ (FUN (INTERVAL 1 n) (FUN (INTERVAL 1 n) (CB-SMOOTH n))))
   (AND (IN eob_ (FUN (INTERVAL 1 n) (CB-SMOOTH n)))
   (AND (IN eoc_ (CB-SMOOTH n))
   (AND (IN p (FUN (TEST-FNS n (FUN (INTERVAL 1 n) RR)) (TEST-FNS n (FUN (INTERVAL 1 n) RR))))
    (FORALL eof_ (IMPLIES (IN eof_ (TEST-FNS n (FUN (INTERVAL 1 n) RR)))
     (FORALL eoy_ (IMPLIES (IN eoy_ (FUN (INTERVAL 1 n) RR))
      (= ((p eof_) eoy_)
         (+ (FINSUM (NORMED-AG-AS-ABELIAN-GROUP CC-NAG)
              (VNB-LAMBDA eoi_ (INTERVAL 1 n)
                (FINSUM (NORMED-AG-AS-ABELIAN-GROUP CC-NAG)
                  (VNB-LAMBDA eoj_ (INTERVAL 1 n)
                    (* (((eoa_ eoi_) eoj_) eoy_)
                       (- ((PARTIAL-D n (FUN (INTERVAL 1 n) RR) eoi_ (PARTIAL-D n (FUN (INTERVAL 1 n) RR) eoj_ eof_)) eoy_))))
                  (INTERVAL 1 n)))
              (INTERVAL 1 n))
            (+ (FINSUM (NORMED-AG-AS-ABELIAN-GROUP CC-NAG)
                 (VNB-LAMBDA eoi_ (INTERVAL 1 n)
                   (* ((eob_ eoi_) eoy_) (* (- +i) ((PARTIAL-D n (FUN (INTERVAL 1 n) RR) eoi_ eof_) eoy_))))
                 (INTERVAL 1 n))
               (* (eoc_ eoy_) (eof_ eoy_))))))))))))))
(notation! 'IS-SECOND-ORDER-OP 'kind 'predicate 'arity 5
           'english "$5 is the differential operator sum_ij $2_ij D_i D_j + sum_i $3_i D_i + $4 on the test functions of R^$1, D_i = -i d/dx_i, with smooth coefficients bounded with all their derivatives")

(def-predicate 'IS-STRICTLY-ELLIPTIC '(n p)
  '(FORSOME eoa_ (FORSOME eob_ (FORSOME eoc_
     (AND (IS-SECOND-ORDER-OP n eoa_ eob_ eoc_ p)
     (AND (FORALL eoy_ (IMPLIES (IN eoy_ (FUN (INTERVAL 1 n) RR))
            (FORALL eoi_ (IMPLIES (IN eoi_ (INTERVAL 1 n)) (FORALL eoj_ (IMPLIES (IN eoj_ (INTERVAL 1 n))
              (AND (IN (((eoa_ eoi_) eoj_) eoy_) RR) (= (((eoa_ eoi_) eoj_) eoy_) (((eoa_ eoj_) eoi_) eoy_)))))))))
      (FORSOME eog_ (AND (IN eog_ RR) (AND (< 0 eog_)
        (FORALL eoy_ (IMPLIES (IN eoy_ (FUN (INTERVAL 1 n) RR))
         (FORALL eox_ (IMPLIES (IN eox_ (FUN (INTERVAL 1 n) RR))
          (<= (* eog_ (FINSUM (NORMED-AG-AS-ABELIAN-GROUP CC-NAG) (VNB-LAMBDA eoi_ (INTERVAL 1 n) (* (eox_ eoi_) (eox_ eoi_))) (INTERVAL 1 n)))
              (FINSUM (NORMED-AG-AS-ABELIAN-GROUP CC-NAG)
                (VNB-LAMBDA eoi_ (INTERVAL 1 n)
                  (FINSUM (NORMED-AG-AS-ABELIAN-GROUP CC-NAG)
                    (VNB-LAMBDA eoj_ (INTERVAL 1 n) (* (((eoa_ eoi_) eoj_) eoy_) (* (eox_ eoi_) (eox_ eoj_))))
                    (INTERVAL 1 n)))
                (INTERVAL 1 n))))))))))))))))
(notation! 'IS-STRICTLY-ELLIPTIC 'kind 'predicate 'arity 2
           'english "$2 is a strictly elliptic differential operator of order 2 on R^$1: the matrix of its leading coefficients is real, symmetric and >= g I at every point, for one g > 0")
