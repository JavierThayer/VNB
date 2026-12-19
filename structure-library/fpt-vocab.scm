;;; fpt-vocab.scm -- PARTIAL DERIVATIVES, MULTI-INDICES, C^k, C^infty, SUPPORTS AND TEST FUNCTIONS ON
;;; AN OPEN SUBSET OF R^n.  DEFINITIONS ONLY.
;;; Agent FT-PART, wave FT3 (2026-12-06), plan row 6 of scratchpad/triage/FOURIER-MAP-REPORT.md.
;;; New definitions, the user's to confirm.  DESTINATION: structure-library/fpt-vocab.scm.  Library: analysis.
;;; Load window: after structure-library/rn-vocab (RN, RN-UNIT, HAS-DIR-DERIV), structure-library/rb2-vocab
;;; (LDIR-DERIV), structure-library/la-z6-vocab (multi-indices), structure-library/baire-category (CLOSURE);
;;; before theorem-library/fpt-part.
;;;
;;; A point of R^n is a function on INTERVAL(1, n) (rn-vocab, option A).  Omega (written u below) is an
;;; open subset of R^n for the metric of RN(n); a function on Omega with complex values is an element of
;;; FUN(u, CC), handled through its real and imaginary parts, as COMPLEX-INTEGRAL is.
;;;
;;;   HAS-PARTIAL(n, u, i, f, x, l)   f in FUN(u, CC) has i-th partial derivative l in CC at x: the real
;;;                                   part of f has directional derivative Re l at x in the direction e_i
;;;                                   (HAS-DIR-DERIV of rn-vocab, the LOCAL notion), the imaginary part Im l.
;;;   PARTIAL-D(n, u, i, f)           the function x |-> d_i f(x) on u: LDIR-DERIV of the real part plus i
;;;                                   times LDIR-DERIV of the imaginary part (rb2-vocab's LDIR-DERIV, the
;;;                                   unique directional derivative).  Meaningful where HAS-PARTIAL holds.
;;;   PARTIAL-ITER(n, u, i, f, k)     d_i^k f (k-fold iteration of PARTIAL-D in the direction i).
;;;   MI-DERIV-UPTO(n, u, al, f, j)   d_j^{al(j)} ... d_1^{al(1)} f.
;;;   MI-DERIV(n, u, al, f)           d^al f = MI-DERIV-UPTO(n, u, al, f, n).  A multi-index al is an element
;;;                                   of FUN(INTERVAL(1, n), NN), the carrier of MULTI-INDEX-MONOID(INTERVAL(1, n))
;;;                                   (la-z6-vocab).
;;;   MI-ABS(n, al)                   |al| = al(1) + ... + al(n)   (through MI-ABS-UPTO, recursion on n).
;;;   MI-FACT(n, al)                  al! = al(1)! ... al(n)!      (through MI-FACT-UPTO).
;;;   MI-POW(n, x, al)                x^al = x(1)^al(1) ... x(n)^al(n), x in R^n (through MI-POW-UPTO).
;;;   MI-CHOOSE(n, al, be)            the multi-index binomial (al over be) = prod_i CHOOSE(al(i), be(i)).
;;;   MI-LE(n, be, al)                be <= al coordinatewise.
;;;   MI-SUB(n, al, be)               al - be (coordinatewise truncated difference, NN-MINUS).
;;;   MI-BOX(n, al)                   { be : be <= al }, the index set of the Leibniz sum.
;;;   CK-FNS(n, u, k)                 the class C^k(u) by recursion on k: C^0 = the f in FUN(u, CC) continuous
;;;                                   for the subspace metric of u (IS-CONTINUOUS into CC-MS);
;;;                                   C^{k+1} = the continuous f with every partial derivative d_i f
;;;                                   (1 <= i <= n) existing at every point of u and d_i f in C^k.
;;;   IS-CK-ON(n, k, u, f)            u is open in R^n and f in CK-FNS(n, u, k).
;;;   IS-SMOOTH-ON(n, u, f)           u is open and f is C^k for every k (C^infty).
;;;   FN-SUPPORT(n, u, f)             the support of f: the closure IN R^n of { x in u : f(x) /= 0 }.
;;;   TEST-FNS(n, u)                  C_0^infty(u): the smooth f on u whose support is compact and lies in u.
;;;
;;; Refinements of the plan row's proposal (FOURIER-MAP-REPORT.md s.5 row 6): PARTIAL-D, MI-DERIV and
;;; FN-SUPPORT carry the domain u as an argument (a function in FUN(u, CC) does not name its domain);
;;; HAS-PARTIAL, PARTIAL-ITER, MI-CHOOSE, MI-LE, MI-SUB, MI-BOX, CK-FNS are added.
;;;
;;; BINDERS: every bound name starts with `fp' and ends with `_' (fpdx_ fpdy_ fpa..._ fpc..._), used by no
;;; other body in the tree.  Nothing folds onto a class name, an accessor or a registered constant.

;;; ------------------------------------------------------------------------------------------------
;;; Partial derivatives

(def-predicate 'HAS-PARTIAL '(n u i f x l)
  '(AND (IN l CC)
     (AND (HAS-DIR-DERIV (RN n) (VNB-LAMBDA fpdy_ u (REAL-PART (f fpdy_))) x (RN-UNIT n i) (REAL-PART l))
          (HAS-DIR-DERIV (RN n) (VNB-LAMBDA fpdy_ u (IMAG-PART (f fpdy_))) x (RN-UNIT n i) (IMAG-PART l)))))
(notation! 'HAS-PARTIAL 'kind 'predicate 'arity 6
           'english "$4 has partial derivative $6 at $5 in the coordinate $3 (on the open set $2 of R^$1)")

(def-functoid 'PARTIAL-D '(n u i f)
  '(VNB-LAMBDA fpdx_ u
     (+ (LDIR-DERIV (RN n) (VNB-LAMBDA fpdy_ u (REAL-PART (f fpdy_))) fpdx_ (RN-UNIT n i))
        (* +i (LDIR-DERIV (RN n) (VNB-LAMBDA fpdy_ u (IMAG-PART (f fpdy_))) fpdx_ (RN-UNIT n i))))))
(notation! 'PARTIAL-D 'kind 'functoid 'arity 4
           'english "the partial derivative of $4 in the coordinate $3 (on the open set $2 of R^$1)")

(def-by-nn-recursion 'PARTIAL-ITER '(fpin_ fpiu_ fpii_ fpif_)
  'fpif_
  '(fpik_ fpiv_)
  '(PARTIAL-D fpin_ fpiu_ fpii_ fpiv_))
(notation! 'PARTIAL-ITER 'kind 'functoid 'arity 5
           'english "the $5-fold partial derivative of $4 in the coordinate $3 (on $2 in R^$1)")

(def-by-nn-recursion 'MI-DERIV-UPTO '(fpmn_ fpmu_ fpma_ fpmf_)
  'fpmf_
  '(fpmj_ fpmv_)
  '(PARTIAL-ITER fpmn_ fpmu_ (succ fpmj_) fpmv_ (fpma_ (succ fpmj_))))
(notation! 'MI-DERIV-UPTO 'kind 'functoid 'arity 5
           'english "the derivative of $4 of multi-index $3 in the first $5 coordinates (on $2 in R^$1)")

(def-functoid 'MI-DERIV '(n u al f)
  '(MI-DERIV-UPTO n u al f n))
(notation! 'MI-DERIV 'kind 'functoid 'arity 4
           'english "the derivative of $4 of multi-index $3 (on the open set $2 of R^$1)")

;;; ------------------------------------------------------------------------------------------------
;;; Multi-indices

(def-by-nn-recursion 'MI-ABS-UPTO '(fpaa_)
  '0
  '(fpak_ fpav_)
  '(+ fpav_ (fpaa_ (succ fpak_))))
(notation! 'MI-ABS-UPTO 'kind 'functoid 'arity 2
           'english "the sum of the first $2 entries of the multi-index $1")

(def-functoid 'MI-ABS '(n al) '(MI-ABS-UPTO al n))
(notation! 'MI-ABS 'kind 'functoid 'arity 2
           'english "the order of the multi-index $2 on [1, $1]"
           'noun "|$2|")

(def-by-nn-recursion 'MI-FACT-UPTO '(fpfa_)
  '1
  '(fpfk_ fpfv_)
  '(* fpfv_ (FACTORIAL (fpfa_ (succ fpfk_)))))
(notation! 'MI-FACT-UPTO 'kind 'functoid 'arity 2
           'english "the product of the factorials of the first $2 entries of the multi-index $1")

(def-functoid 'MI-FACT '(n al) '(MI-FACT-UPTO al n))
(notation! 'MI-FACT 'kind 'functoid 'arity 2
           'english "the factorial of the multi-index $2 on [1, $1]"
           'noun "$2!")

(def-by-nn-recursion 'MI-POW-UPTO '(fppx_ fppa_)
  '1
  '(fppk_ fppv_)
  '(* fppv_ (power (fppx_ (succ fppk_)) (fppa_ (succ fppk_)))))
(notation! 'MI-POW-UPTO 'kind 'functoid 'arity 3
           'english "the product of the powers of the first $3 coordinates of $1 by the multi-index $2")

(def-functoid 'MI-POW '(n x al) '(MI-POW-UPTO x al n))
(notation! 'MI-POW 'kind 'functoid 'arity 3
           'english "the power of the point $2 of R^$1 by the multi-index $3"
           'noun "$2^$3")

(def-by-nn-recursion 'MI-CHOOSE-UPTO '(fpca_ fpcb_)
  '1
  '(fpck_ fpcv_)
  '(* fpcv_ (CHOOSE (fpca_ (succ fpck_)) (fpcb_ (succ fpck_)))))
(notation! 'MI-CHOOSE-UPTO 'kind 'functoid 'arity 3
           'english "the product of the binomial coefficients of the first $3 entries of $1 over $2")

(def-functoid 'MI-CHOOSE '(n al be) '(MI-CHOOSE-UPTO al be n))
(notation! 'MI-CHOOSE 'kind 'functoid 'arity 3
           'english "the binomial coefficient of the multi-index $2 over $3 on [1, $1]")

(def-predicate 'MI-LE '(n be al)
  '(FORALL fpli_ (IMPLIES (IN fpli_ (INTERVAL 1 n)) (<= (be fpli_) (al fpli_)))))
(notation! 'MI-LE 'kind 'predicate 'arity 3
           'english "the multi-index $2 is at most $3 in every coordinate of [1, $1]")

(def-functoid 'MI-SUB '(n al be)
  '(VNB-LAMBDA fpsi_ (INTERVAL 1 n) (NN-MINUS (al fpsi_) (be fpsi_))))
(notation! 'MI-SUB 'kind 'functoid 'arity 3
           'english "the difference of the multi-indices $2 and $3 on [1, $1]")

(def-functoid 'MI-BOX '(n al)
  '(SEP fpbb_ (FUN (INTERVAL 1 n) NN) (MI-LE n fpbb_ al)))
(notation! 'MI-BOX 'kind 'functoid 'arity 2
           'english "the multi-indices on [1, $1] below $2")

;;; ------------------------------------------------------------------------------------------------
;;; C^k, C^infty

(def-by-nn-recursion 'CK-FNS '(fpkn_ fpku_)
  '(SEP fpkf_ (FUN fpku_ CC)
     (IS-CONTINUOUS (SUBSPACE-MS (NVS-METRIC-SPACE (RN fpkn_)) fpku_) CC-MS fpkf_))
  '(fpkk_ fpkv_)
  '(SEP fpkf_ (FUN fpku_ CC)
     (AND (IS-CONTINUOUS (SUBSPACE-MS (NVS-METRIC-SPACE (RN fpkn_)) fpku_) CC-MS fpkf_)
          (FORALL fpki_ (IMPLIES (IN fpki_ (INTERVAL 1 fpkn_))
            (AND (FORALL fpkx_ (IMPLIES (IN fpkx_ fpku_)
                   (FORSOME fpkl_ (HAS-PARTIAL fpkn_ fpku_ fpki_ fpkf_ fpkx_ fpkl_))))
                 (IN (PARTIAL-D fpkn_ fpku_ fpki_ fpkf_) fpkv_)))))))
(notation! 'CK-FNS 'kind 'functoid 'arity 3
           'english "the complex functions of class C^$3 on the subset $2 of R^$1" 'tex "\\mathbf{C}^{$3}($2)")

(def-predicate 'IS-CK-ON '(n k u f)
  '(AND (IS-OPEN (NVS-METRIC-SPACE (RN n)) u) (IN f (CK-FNS n u k))))
(notation! 'IS-CK-ON 'kind 'predicate 'arity 4
           'english "$4 is of class C^$2 on the open set $3 of R^$1")

(def-predicate 'IS-SMOOTH-ON '(n u f)
  '(AND (IS-OPEN (NVS-METRIC-SPACE (RN n)) u)
        (FORALL fpok_ (IMPLIES (IN fpok_ NN) (IN f (CK-FNS n u fpok_))))))
(notation! 'IS-SMOOTH-ON 'kind 'predicate 'arity 3
           'english "$3 is of class C^infinity on the open set $2 of R^$1")

;;; ------------------------------------------------------------------------------------------------
;;; Supports and test functions

(def-functoid 'FN-SUPPORT '(n u f)
  '(CLOSURE (NVS-METRIC-SPACE (RN n)) (SEP fpux_ u (NOT (= (f fpux_) 0)))))
(notation! 'FN-SUPPORT 'kind 'functoid 'arity 3
           'english "the support of the function $3 on the subset $2 of R^$1")

(def-functoid 'TEST-FNS '(n u)
  '(SEP fptf_ (FUN u CC)
     (AND (IS-SMOOTH-ON n u fptf_)
          (AND (SUBSET (FN-SUPPORT n u fptf_) u)
               (IS-COMPACT (SUBSPACE-MS (NVS-METRIC-SPACE (RN n)) (FN-SUPPORT n u fptf_)))))))
(notation! 'TEST-FNS 'kind 'functoid 'arity 2
           'english "the test functions (smooth with compact support) on the open set $2 of R^$1"
           'tex "\\mathbf{C}_{c}^{\\infty}($2)")
