;;; fla-vocab.scm -- Lebesgue measure on R^n: the names.
;;; DEFINITIONS ONLY.  Agent FT-LEB-A, wave FT2 (2026-12-06).  Destination: structure-library/fla-vocab.scm.
;;; Library: measure.  Load window: after structure-library/rn-vocab (RN), structure-library/borel
;;; (BOREL-SETS), structure-library/measure-ch1-vocab and structure-library/ftc-vocab; before
;;; theorem-library/fla-leb.scm.
;;;
;;; A point of R^n is a function on INTERVAL(1, n) (rn-vocab, the user's option A).  The measure lives on
;;; the BOREL sets of the sup-norm metric of RN(n) (the Fourier plan, section 6 item 1); the completed
;;; Lebesgue sets can be added later as a declared alternative (mb-completion): nothing here fixes the
;;; sigma-algebra beyond IS-LEBESGUE-RN's first conjunct.
;;;
;;;   RN-MS(n)               the metric space of RN(n): NVS-METRIC-SPACE(RN(n)) (the sup metric)
;;;   RN-CCBOX(n, a, b)      the closed box [a(1), b(1)] x ... x [a(n), b(n)] of R^n (empty when some
;;;                          a(i) > b(i))
;;;   RN-BOXES(n)            the closed boxes of R^n: RN-CCBOX(n, a, b) for a, b in R^n
;;;   BOX-VOLUME(a, b, k)    (b(1) - a(1)) * ... * (b(k) - a(k)), and 1 for k = 0 (primitive recursion
;;;                          on k); the volume of RN-CCBOX(n, a, b) is BOX-VOLUME(a, b, n)
;;;   RN-SPLICE(n)           the splice map R^n x R -> R^(n+1), [x, t] |-> (x(1), ..., x(n), t)
;;;   RN1-EMBED              the map R -> R^1, t |-> (t)
;;;   IS-LEBESGUE-RN(n, mu)  mu is a measure on the Borel sets of R^n and every closed box
;;;                          RN-CCBOX(n, a, b) with a(i) <= b(i) for all i has measure BOX-VOLUME(a, b, n)
;;;   LEB(n)                 THE measure with that property (IOTA; it exists and is unique for n >= 1,
;;;                          theorem-library/fla-leb.scm)

(def-functoid 'RN-MS '(n) '(NVS-METRIC-SPACE (RN n)))
(notation! 'RN-MS 'kind 'functoid 'arity 1
           'english "the metric space of the real $1-tuples with the sup metric")

(def-functoid 'RN-CCBOX '(n a b)
  '(SEP fcbx_ (FUN (INTERVAL 1 n) RR)
     (FORALL fcbi_ (IMPLIES (IN fcbi_ (INTERVAL 1 n))
                            (AND (<= (a fcbi_) (fcbx_ fcbi_)) (<= (fcbx_ fcbi_) (b fcbi_)))))))
(notation! 'RN-CCBOX 'kind 'functoid 'arity 3
           'english "the closed box in R^$1 with lower corner $2 and upper corner $3")

(def-functoid 'RN-BOXES '(n)
  '(SEP fbxe_ (POWER (FUN (INTERVAL 1 n) RR))
     (FORSOME fbxa_ (AND (IN fbxa_ (FUN (INTERVAL 1 n) RR))
                         (FORSOME fbxb_ (AND (IN fbxb_ (FUN (INTERVAL 1 n) RR))
                                             (= fbxe_ (RN-CCBOX n fbxa_ fbxb_))))))))
(notation! 'RN-BOXES 'kind 'functoid 'arity 1
           'english "the closed boxes of R^$1")

(def-by-nn-recursion 'BOX-VOLUME '(fbva_ fbvb_)
  '1
  '(fbvk_ fbvv_)
  '(* fbvv_ (- (fbvb_ (succ fbvk_)) (fbva_ (succ fbvk_)))))
(notation! 'BOX-VOLUME 'kind 'functoid 'arity 3
           'english "the product of the side lengths $2(i) - $1(i) for i = 1, ..., $3")

(def-functoid 'RN-SPLICE '(n)
  '(VNB-LAMBDA fspp_ (CARTESIAN (FUN (INTERVAL 1 n) RR) RR)
     (VNB-LAMBDA fspi_ (INTERVAL 1 (succ n))
       (IF (<= fspi_ n) ((NTH 1 fspp_) fspi_) (NTH 2 fspp_)))))
(notation! 'RN-SPLICE 'kind 'functoid 'arity 1
           'english "the splice map from R^$1 x R to R^($1 + 1)")

(def-constant 'RN1-EMBED
  (list 'rn1-embed-def
        '(== RN1-EMBED (VNB-LAMBDA fe1t_ RR (VNB-LAMBDA fe1i_ (INTERVAL 1 1) fe1t_)))))
(notation! 'RN1-EMBED 'kind 'constant 'arity 0
           'english "the map from R to R^1" 'tex "\\iota_1")

(def-predicate 'IS-LEBESGUE-RN '(n mu)
  '(AND (IS-MEASURE (FUN (INTERVAL 1 n) RR) (BOREL-SETS (RN-MS n)) mu)
        (FORALL flra_ (IMPLIES (IN flra_ (FUN (INTERVAL 1 n) RR))
          (FORALL flrb_ (IMPLIES (IN flrb_ (FUN (INTERVAL 1 n) RR))
            (IMPLIES (FORALL flri_ (IMPLIES (IN flri_ (INTERVAL 1 n)) (<= (flra_ flri_) (flrb_ flri_))))
                     (= (mu (RN-CCBOX n flra_ flrb_)) (BOX-VOLUME flra_ flrb_ n)))))))))
(notation! 'IS-LEBESGUE-RN 'kind 'predicate 'arity 2
           'english "$2 is Lebesgue measure on the Borel sets of R^$1")

(def-functoid 'LEB '(n) '(IOTA flmu_ (IS-LEBESGUE-RN n flmu_)))
(notation! 'LEB 'kind 'functoid 'arity 1
           'english "Lebesgue measure on the Borel sets of R^$1")
