;;; fli-vocab.scm -- R^n: the action of a real n x n matrix, and the Lebesgue scaling factor of a map.
;;; DEFINITIONS ONLY.  Agent FT-LIN, wave FT3 (2026-12-06).  Destination: structure-library/fli-vocab.scm.
;;; Library: measure.  Load window: after structure-library/flb-vocab (FT-LEB-B) and structure-library/fla-vocab
;;; (FT-LEB-A: RN-MS, LEB); before theorem-library/fli-lin.scm.
;;;
;;; A point of R^n is a function on INTERVAL(1, n) (rn-vocab, the user's option A); a real matrix is an element
;;; of MAT(n, n, RR), the matrix library's list-of-rows representation, over the ring of the real field
;;; FIELD-AS-INTEGRAL-DOMAIN(RR-FIELD) (the ring of rr-field-is-field-ring and rr-scal-*).
;;;
;;;   RN-COLVEC(n, x)        the column matrix (an n x 1 matrix) of the point x of R^n
;;;   RN-MATACT(n, m)        the linear map x |-> m x of R^n:  (m x)(i) = sum_j m(i, j) x(j), read off the
;;;                          matrix product m . RN-COLVEC(n, x)
;;;   IS-LEB-SCALING(n, tm, t)  tm is a Borel map R^n -> R^n, t > 0 is real, and
;;;                          LEB(n)(e) = t . LEB(n)(tm^-1 e) for every Borel set e
;;;                          (t is the factor by which tm multiplies Lebesgue measure: LEB(n)(tm^-1 e) = LEB(n)(e) / t)

(def-functoid 'RN-COLVEC '(n x)
  '(MATOF n 1 (VNB-LAMBDA (LIST fcvu_ fcvv_) (CARTESIAN (INTERVAL 1 n) (INTERVAL 1 1)) (x fcvu_))))
(notation! 'RN-COLVEC 'kind 'functoid 'arity 2
           'english "the column matrix of the point $2 of R^$1")

(def-functoid 'RN-MATACT '(n m)
  '(VNB-LAMBDA fmax_ (FUN (INTERVAL 1 n) RR)
     (VNB-LAMBDA fmai_ (INTERVAL 1 n)
       (ENTRY (MATMUL (FIELD-AS-INTEGRAL-DOMAIN RR-FIELD) m (RN-COLVEC n fmax_)) fmai_ 1))))
(notation! 'RN-MATACT 'kind 'functoid 'arity 2
           'english "the linear map x |-> $2 x of R^$1")

(def-predicate 'IS-LEB-SCALING '(n tm t)
  '(AND (IN tm (FUN (FUN (INTERVAL 1 n) RR) (FUN (INTERVAL 1 n) RR)))
     (AND (IS-MEASURABLE-MAP (FUN (INTERVAL 1 n) RR) (BOREL-SETS (RN-MS n))
                             (FUN (INTERVAL 1 n) RR) (BOREL-SETS (RN-MS n)) tm)
       (AND (IN t RR)
         (AND (< 0 t)
           (FORALL flse_ (IMPLIES (IN flse_ (BOREL-SETS (RN-MS n)))
             (= ((LEB n) flse_)
                (ETIMES t ((LEB n) (SEP pwx_ (FUN (INTERVAL 1 n) RR) (IN (tm pwx_) flse_))))))))))))
(notation! 'IS-LEB-SCALING 'kind 'predicate 'arity 3
           'english "$2 is a Borel map of R^$1 that multiplies Lebesgue measure by 1 / $3")

;;;   RN-TRANSP(n, p, q)     the transposition (p q) of INTERVAL(1, n): p -> q, q -> p, other indices fixed
;;;                          (the tree's swap lambda of swap-bijection, named so that applying it is not a beta-redex)
(def-functoid 'RN-TRANSP '(n p q)
  '(VNB-LAMBDA tpw_ (INTERVAL 1 n) (IF (= tpw_ p) q (IF (= tpw_ q) p tpw_))))
(notation! 'RN-TRANSP 'kind 'functoid 'arity 3
           'english "the transposition of $2 and $3 in {1, ..., $1}")
