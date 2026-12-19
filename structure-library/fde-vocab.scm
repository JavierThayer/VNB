;;; fde-vocab.scm -- vocabulary for density in L^1 and L^2 (FT-DENSE, plan row 10).
;;; DEFINITIONS ONLY.  Agent FT-DENSE, wave FT3 (2026-12-06).  Destination: structure-library/fde-vocab.scm.
;;; Library: measure.  Load window: after structure-library/fcl-vocab (CL1-NORM) and structure-library/fla-vocab
;;; (RN-MS); before theorem-library/fde-*.scm.
;;;
;;;   CL2-SQNORM(omega, ca, mu, f)   the square of the L^2 norm of a complex function: int |f|^2 dmu
;;;                                  (an extended nonnegative real; the twin of FT-CL1's CL1-NORM)
;;;   IS-L12-APPROXIMABLE(omega, ca, mu, gg, f)
;;;                                  for every eps > 0 some g in gg has ||f - g||_1 <= eps and
;;;                                  ||f - g||_2^2 <= eps (simultaneous L^1 / L^2 approximation by gg)
;;;   CONT-CPT-FNS(n, om)            C_c(om): the continuous complex functions on R^n (real and imaginary
;;;                                  parts continuous) vanishing outside a compact subset of om (the
;;;                                  compact set is a member of POWER(R^n), which confines the binder)

(def-functoid 'CL2-SQNORM '(omega ca mu f)
  '(INTEGRAL omega ca mu (VNB-LAMBDA fdsx_ omega (* (magnitude (f fdsx_)) (magnitude (f fdsx_))))))
(notation! 'CL2-SQNORM 'kind 'functoid 'arity 4
           'english "the square of the L^2 norm of the complex function $4 with respect to $3"
           'noun "||$4||_2^2"
           'tex "\\|{$4}\\|_{2}^{2}")

(def-predicate 'IS-L12-APPROXIMABLE '(omega ca mu gg f)
  '(FORALL fdae_ (IMPLIES (POS-RR fdae_)
     (FORSOME fdag_ (AND (IN fdag_ gg)
       (AND (<= (CL1-NORM omega ca mu (VNB-LAMBDA fdax_ omega (- (f fdax_) (fdag_ fdax_)))) fdae_)
            (<= (CL2-SQNORM omega ca mu (VNB-LAMBDA fdax_ omega (- (f fdax_) (fdag_ fdax_)))) fdae_)))))))
(notation! 'IS-L12-APPROXIMABLE 'kind 'predicate 'arity 5
           'english "$5 is approximable in L^1 and in L^2 of $3, simultaneously, by members of $4")

(def-functoid 'CONT-CPT-FNS '(n om)
  '(SEP fdcg_ (FUN (FUN (INTERVAL 1 n) RR) CC)
     (AND (IN (VNB-LAMBDA fdcx_ (FUN (INTERVAL 1 n) RR) (REAL-PART (fdcg_ fdcx_))) (CONT-FNS (RN-MS n)))
       (AND (IN (VNB-LAMBDA fdcx_ (FUN (INTERVAL 1 n) RR) (IMAG-PART (fdcg_ fdcx_))) (CONT-FNS (RN-MS n)))
            (FORSOME fdck_ (AND (IN fdck_ (POWER (FUN (INTERVAL 1 n) RR)))
                            (AND (SUBSET fdck_ om)
                             (AND (IS-COMPACT (SUBSPACE-MS (RN-MS n) fdck_))
                                  (FORALL fdcy_ (IMPLIES (IN fdcy_ (FUN (INTERVAL 1 n) RR))
                                    (IMPLIES (NOT (IN fdcy_ fdck_)) (= (fdcg_ fdcy_) 0))))))))))))
(notation! 'CONT-CPT-FNS 'kind 'functoid 'arity 2
           'english "the continuous complex functions on R^$1 with compact support inside $2"
           'noun "C_c($2)"
           'tex "\\mathbf{C}_{c}($2)")
