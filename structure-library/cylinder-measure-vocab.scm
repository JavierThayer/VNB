;;; mmh-vocab.scm -- the cylinder measure on X^N (construction-of-measures.pdf ch. 7 s.2.1, the product
;;; measure of Props 7.35 and 7.38).  DEFINITIONS ONLY.  Bundle MC7-E2 (wave M67, 2026-12-08), prefix mmh-.
;;; DESTINATION: structure-library/cylinder-measure-vocab.scm.  Library: measure.
;;; Load window: after structure-library/ftc-vocab (load.scm 4743: LEB-LINE; it follows mb12-vocab for
;;; PREFIX-PROD, one-sided-derivative for COINT and push-forward for PUSH-FORWARD); before
;;; theorem-library/cylinder-measure.scm.
;;;
;;; The product measure nu on X^N with point masses b_w (b_w > 0, sum b_w = 1) is built as the image of
;;; Lebesgue measure on [0, 1) under the digit map: X is enumerated as e(0), ..., e(q-1); [0, 1) is cut
;;; into the intervals [C_k, C_(k+1)), C_k = b_e(0) + ... + b_e(k-1), and each interval is cut again in the
;;; same proportions.  The address of t is the sequence of the pieces containing t.
;;;
;;;   IS-DIGIT-DATA(X, b, e, q)   q in NN, e a bijection from ORD-SEGMENT(q) onto X, b in FUN(X, RR),
;;;                               b_w > 0 for w in X, and C_q = 1.
;;;   CUM-WEIGHT(b, e, k)         C_k = b(e(0)) + ... + b(e(k-1)), by recursion on k.
;;;   ADDR-DIGIT(b, e, q, t)      the k < q with C_k <= t < C_(k+1).
;;;   ADDR-SHIFT(b, e, q, t)      (t - C_k) / b(e(k)) for that k: the position of t inside its piece.
;;;   ADDR-STATE(b, e, q, t, n)   the n-th iterate of ADDR-SHIFT starting at t.
;;;   DIGIT-ADDRESS(b, e, q, t)   the sequence n |-> e(ADDR-DIGIT(state n)) in X^N.
;;;   SEQ-CYL(X, z, n)            the cylinder of z of length n: the sequences in X that agree with z
;;;                               at the indices j < n.
;;;   CYL-LEFT(b, e, ix, x, n)    the left end of the interval of the points whose address agrees with x
;;;                               below n: L_0 = 0, L_(n+1) = L_n + P_n C_(ix(x_n)), P_n = PREFIX-PROD(b, x, n);
;;;                               ix is the inverse of e.
;;;   ADDR-MAP(b, e, q)           t |-> the digit address of t on [0, 1), and of 0 elsewhere on RR.
;;;   CYL-MEASURE(b, e, q, cb)    the push-forward, to the sigma-algebra cb on X^N, of Lebesgue measure on
;;;                               [0, 1) under the address map (extended by the address of 0 off [0, 1)).
;;;
;;; BINDERS: cwb_ cwe_ cwn_ cwv_ adb_ ade_ adq_ adt_ adk_ asb_ ase_ asq_ ast_ stb_ ste_ stq_ stt_ stn_ stv_
;;; dab_ dae_ daq_ dat_ dak_ cyx_ cyz_ cyn_ cyy_ cyj_ clb_ cle_ cli_ clx_ cln_ clv_ cmb_ cme_ cmq_ cmc_ cmr_
;;; ddx_ ddb_ dde_ ddq_ ddw_ amb_ ame_ amq_ amt_.

(def-by-nn-recursion 'CUM-WEIGHT '(cwb_ cwe_) 0 '(cwn_ cwv_) '(+ cwv_ (cwb_ (cwe_ cwn_))))
(notation! 'CUM-WEIGHT 'kind 'functoid 'arity 3 'english "the sum of $1 over the first $3 values of $2")

(def-predicate 'IS-DIGIT-DATA '(ddx_ ddb_ dde_ ddq_)
  '(AND (IN ddq_ NN) (AND (IN dde_ (BIJECTION (ORD-SEGMENT ddq_) ddx_)) (AND (IN ddb_ (FUN ddx_ RR))
     (AND (FORALL ddw_ (IMPLIES (IN ddw_ ddx_) (< 0 (ddb_ ddw_))))
          (= (CUM-WEIGHT ddb_ dde_ ddq_) 1))))))
(notation! 'IS-DIGIT-DATA 'kind 'predicate 'arity 4
           'english "$2 is a probability weight on $1 and $3 enumerates $1 in $4 steps")

(def-functoid 'ADDR-DIGIT '(adb_ ade_ adq_ adt_)
  '(IOTA adk_ (AND (IN adk_ NN) (AND (< adk_ adq_)
     (AND (<= (CUM-WEIGHT adb_ ade_ adk_) adt_) (< adt_ (CUM-WEIGHT adb_ ade_ (succ adk_))))))))
(notation! 'ADDR-DIGIT 'kind 'functoid 'arity 4 'english "the digit of $4 for the weights $1 along $2")

(def-functoid 'ADDR-SHIFT '(asb_ ase_ asq_ ast_)
  '(* (- ast_ (CUM-WEIGHT asb_ ase_ (ADDR-DIGIT asb_ ase_ asq_ ast_)))
      (recip (asb_ (ase_ (ADDR-DIGIT asb_ ase_ asq_ ast_))))))
(notation! 'ADDR-SHIFT 'kind 'functoid 'arity 4 'english "the position of $4 inside its digit interval")

(def-by-nn-recursion 'ADDR-STATE '(stb_ ste_ stq_ stt_) 'stt_ '(stn_ stv_) '(ADDR-SHIFT stb_ ste_ stq_ stv_))
(notation! 'ADDR-STATE 'kind 'functoid 'arity 5 'english "the $5-th digit state of $4")

(def-functoid 'DIGIT-ADDRESS '(dab_ dae_ daq_ dat_)
  '(VNB-LAMBDA dak_ NN (dae_ (ADDR-DIGIT dab_ dae_ daq_ (ADDR-STATE dab_ dae_ daq_ dat_ dak_)))))
(notation! 'DIGIT-ADDRESS 'kind 'functoid 'arity 4 'english "the digit address of $4")

(def-functoid 'SEQ-CYL '(cyx_ cyz_ cyn_)
  '(SEP cyy_ (FUN NN cyx_) (FORALL cyj_ (IMPLIES (IN cyj_ NN) (IMPLIES (< cyj_ cyn_) (= (cyy_ cyj_) (cyz_ cyj_)))))))
(notation! 'SEQ-CYL 'kind 'functoid 'arity 3 'english "the cylinder of length $3 about $2 in the sequences of $1")

(def-by-nn-recursion 'CYL-LEFT '(clb_ cle_ cli_ clx_) 0 '(cln_ clv_)
  '(+ clv_ (* (PREFIX-PROD clb_ clx_ cln_) (CUM-WEIGHT clb_ cle_ (cli_ (clx_ cln_))))))
(notation! 'CYL-LEFT 'kind 'functoid 'arity 5 'english "the left end of the address interval of $4 at length $5")

(def-functoid 'ADDR-MAP '(amb_ ame_ amq_)
  '(VNB-LAMBDA amt_ RR (IF (IN amt_ (COINT 0 1)) (DIGIT-ADDRESS amb_ ame_ amq_ amt_) (DIGIT-ADDRESS amb_ ame_ amq_ 0))))
(notation! 'ADDR-MAP 'kind 'functoid 'arity 3 'english "the address map of the weights $1 along $2")

(def-functoid 'CYL-MEASURE '(cmb_ cme_ cmq_ cmc_)
  '(PUSH-FORWARD RR cmc_ (VNB-LAMBDA cmr_ (BOREL-SETS RR-MS) (LEB-LINE (INTERSECTION cmr_ (COINT 0 1))))
     (ADDR-MAP cmb_ cme_ cmq_)))
(notation! 'CYL-MEASURE 'kind 'functoid 'arity 4 'english "the cylinder measure of the weights $1 on $4")
