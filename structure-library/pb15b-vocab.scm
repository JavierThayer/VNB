;;; pb15b-vocab.scm -- ENTIRE FUNCTIONS ON C^n AND THE H^2 NORMS OVER POLYDISKS (FourierIntegrals.pdf sec. 11.1:
;;; (359), Def 11.1, Def 11.2, Cor 11.8).  DEFINITIONS ONLY.
;;; Library: that of its user, theorem-library/partial-b15b-h2-loc.  Load window: after structure-library/fla-vocab
;;; (RN-MS, LEB), structure-library/fde-vocab (CL2-SQNORM), structure-library/tvs-vocab (SEMINORM-TOP),
;;; structure-library/ca57-vocab (MS-CC-CONT-FNS), structure-library/ca5-function-spaces (CC-FN-MODULE).
;;;
;;; A point of C^n is a function on INTERVAL(1, n) with complex values (as in fmg-gvocab, cmg-vocab); a point of
;;; R^(n+n) is in FUN(INTERVAL(1, n + n), RR).  Lebesgue measure on C^n is LEB(n + n) through CN-OF-RN.
;;;
;;; NORMALISATION: (359) is stated with Lebesgue measure nu; section 1.1 of the notes scales nu so that the unit disk
;;; has measure 1 (a factor pi^-n).  Here nu is LEB(n + n), unscaled.  Each norm differs from the notes' by the
;;; constant factor pi^(n/2), so the topology and completeness are the same.  The radius is the notes' R, written r.
;;;
;;;   CN-MS(n)               the metric space C^n with the sup metric max_k |z(k) - w(k)|
;;;   CN-OF-RN(n)            the map R^(n+n) -> C^n, x |-> (x(k) + i x(n + k))_k
;;;   CN-SLICE(n, f, z, k)   the function t |-> f(z with the k-th coordinate replaced by t) on C
;;;   CN-ENTIRE-FNS(n)       the entire functions on C^n: continuous and holomorphic in each variable (the user's
;;;                          decision D4; the notes' Prop 6.30)
;;;   CN-POLYDISK(n, r)      the closed polydisk { z : |z(k)| <= r for k = 1, ..., n }
;;;   H2-NORM(n, r, f)       (359): ( int over the closed polydisk of radius r of |f|^2 )^(1/2), Lebesgue measure
;;;   CN-ENTIRE-MODULE(n)    the complex vector space of the entire functions on C^n, pointwise operations
;;;   H2-NORMS(n)            the family r |-> H2-NORM(n, r, .), r > 0 real, on the entire functions
;;;   H2-NORMS-NN(n)         the countable subfamily r = k + 1, k in NN
;;;   H2-LOC(n)              Def 11.2: the entire functions on C^n with the topology of the family H2-NORMS(n)
;;;
;;; BINDERS: every bound name starts with `e8' and ends with `_', used by no other body in the tree.

(def-functoid 'CN-MS '(n)
  '(LIST (FUN (INTERVAL 1 n) CC)
         (VNB-LAMBDA (LIST e8p_ e8q_) (CARTESIAN (FUN (INTERVAL 1 n) CC) (FUN (INTERVAL 1 n) CC))
           (RN-MAXABS (VNB-LAMBDA e8i_ (INTERVAL 1 n) (magnitude (- (e8p_ e8i_) (e8q_ e8i_)))) n))))
(notation! 'CN-MS 'kind 'functoid 'arity 1
           'english "the metric space of the complex $1-tuples with the sup metric" 'tex "\\mathbb{C}^{$1}")

(def-functoid 'CN-OF-RN '(n)
  '(VNB-LAMBDA e8x_ (FUN (INTERVAL 1 (+ n n)) RR)
     (VNB-LAMBDA e8i_ (INTERVAL 1 n) (+ (e8x_ e8i_) (* +i (e8x_ (+ n e8i_)))))))
(notation! 'CN-OF-RN 'kind 'functoid 'arity 1
           'english "the map from R^($1 + $1) to C^$1 sending (x, y) to x + iy")

(def-functoid 'CN-SLICE '(n f z k)
  '(VNB-LAMBDA e8t_ CC (f (VNB-LAMBDA e8i_ (INTERVAL 1 n) (IF (= e8i_ k) e8t_ (z e8i_))))))
(notation! 'CN-SLICE 'kind 'functoid 'arity 4
           'english "$2 as a function of the coordinate $4 alone, the other coordinates being those of $3")

(def-functoid 'CN-ENTIRE-FNS '(n)
  '(SEP e8f_ (MS-CC-CONT-FNS (CN-MS n))
     (FORALL e8z_ (IMPLIES (IN e8z_ (FUN (INTERVAL 1 n) CC))
       (FORALL e8k_ (IMPLIES (IN e8k_ (INTERVAL 1 n))
         (HOLOMORPHIC-ON CC (CN-SLICE n e8f_ e8z_ e8k_))))))))
(notation! 'CN-ENTIRE-FNS 'kind 'functoid 'arity 1
           'english "the entire functions on C^$1 (continuous, holomorphic in each variable)"
           'tex "\\mathbf{H}(\\mathbb{C}^{$1})")

(def-functoid 'CN-POLYDISK '(n r)
  '(SEP e8z_ (FUN (INTERVAL 1 n) CC)
     (FORALL e8i_ (IMPLIES (IN e8i_ (INTERVAL 1 n)) (<= (magnitude (e8z_ e8i_)) r)))))
(notation! 'CN-POLYDISK 'kind 'functoid 'arity 2
           'english "the closed polydisk of radius $2 in C^$1")

(def-functoid 'H2-NORM '(n r f)
  '(SQRT (CL2-SQNORM (FUN (INTERVAL 1 (+ n n)) RR) (BOREL-SETS (RN-MS (+ n n))) (LEB (+ n n))
           (VNB-LAMBDA e8x_ (FUN (INTERVAL 1 (+ n n)) RR)
             (IF (IN ((CN-OF-RN n) e8x_) (CN-POLYDISK n r)) (f ((CN-OF-RN n) e8x_)) 0)))))
(notation! 'H2-NORM 'kind 'functoid 'arity 3
           'english "the L^2 norm of $3 over the closed polydisk of radius $2 in C^$1" 'tex "\\|{$3}\\|_{2,{$2}}")

(def-functoid 'CN-ENTIRE-MODULE '(n)
  '(CC-FN-MODULE (FUN (INTERVAL 1 n) CC) (CN-ENTIRE-FNS n)))
(notation! 'CN-ENTIRE-MODULE 'kind 'functoid 'arity 1
           'english "the complex vector space of the entire functions on C^$1"
           'tex "\\mathbf{H}(\\mathbb{C}^{$1})")

(def-functoid 'H2-NORMS '(n)
  '(VNB-LAMBDA e8r_ (SEP e8s_ RR (< 0 e8s_)) (VNB-LAMBDA e8f_ (CN-ENTIRE-FNS n) (H2-NORM n e8r_ e8f_))))
(notation! 'H2-NORMS 'kind 'functoid 'arity 1
           'english "the L^2 norms over the closed polydisks of radius r > 0 on the entire functions on C^$1")

(def-functoid 'H2-NORMS-NN '(n)
  '(VNB-LAMBDA e8j_ NN (VNB-LAMBDA e8f_ (CN-ENTIRE-FNS n) (H2-NORM n (+ e8j_ 1) e8f_))))
(notation! 'H2-NORMS-NN 'kind 'functoid 'arity 1
           'english "the L^2 norms over the closed polydisks of radius 1, 2, 3, ... on the entire functions on C^$1")

(def-functoid 'H2-LOC '(n)
  '(SEMINORM-TOP (CN-ENTIRE-MODULE n) (SEP e8s_ RR (< 0 e8s_)) (H2-NORMS n)))
(notation! 'H2-LOC 'kind 'functoid 'arity 1
           'english "the entire functions on C^$1 with the topology of the L^2 norms over polydisks"
           'tex "\\mathbf{H}^2_{\\mathrm{loc}}(\\mathbb{C}^{$1})")
