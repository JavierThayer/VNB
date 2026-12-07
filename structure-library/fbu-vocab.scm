;;; fbu-vocab.scm -- THE FLAT FUNCTION exp(-1/t), C^k AND C^infty ON THE LINE, THE BUMP ON R^n, CUTOFFS.
;;; DEFINITIONS ONLY.
;;; Agent FT-BUMP, wave FT3 (2026-12-06), plan row 7 of scratchpad/triage/FOURIER-MAP-REPORT.md.
;;; New definitions, the user's to confirm.  DESTINATION: structure-library/fbu-vocab.scm.  Library: analysis.
;;; Load window: after structure-library/fpt-vocab (FT-PART: CK-FNS, TEST-FNS, FN-SUPPORT); before
;;; theorem-library/fbu-bump.
;;;
;;;   FLAT-EXP(j)        the function t |-> t^(-j) exp(-1/t) for t > 0, 0 for t <= 0, on RR (j in NN), written
;;;                      with RECIP-STAR (the total reciprocal of the tree, 0 at 0).  FLAT-EXP(0) is the
;;;                      function exp(-1/t) of the notes; the family j is what its derivatives are made of:
;;;                      FLAT-EXP(j)' = -j FLAT-EXP(j+1) + FLAT-EXP(j+2).
;;;   RR-CK-FNS(k)       the real functions of class C^k on the line, by recursion on k: C^0 = the f in
;;;                      FUN(RR, RR) continuous at every point; C^{k+1} = the f in FUN(RR, RR) with a derivative
;;;                      g in C^k at every point (IS-DIFF-AT, the tree's derivative on the line).
;;;   IS-RR-SMOOTH(f)    f is C^k on the line for every k (C^infty).
;;;   RN-BUMP-UPTO(c, r, x, k)  prod_{i <= k} FLAT-EXP(0)(r^2 - (x(i) - c(i))^2), by recursion on k.
;;;   RN-BUMP(n, u, c, r)       the function y |-> RN-BUMP-UPTO(c, r, y, n) on u (u a subset of R^n), with complex
;;;                      values, as FT-PART's functions are: positive exactly on the open ball of centre c and
;;;                      radius r of the metric of RN(n) (the sup metric), zero off it.
;;;   IS-CUTOFF(n, kk, u, psi)  psi is a smooth cutoff for the compact kk inside the open u: psi in TEST-FNS(n, u),
;;;                      real with 0 <= psi <= 1, and psi = 1 on an open set containing kk.
;;;
;;; BINDERS: every bound name starts with `fb' and ends with `_', used by no other body in the tree.

(def-functoid 'FLAT-EXP '(j)
  '(VNB-LAMBDA fbut_ RR
     (IF (< 0 fbut_) (* (POWER (RECIP-STAR fbut_) j) (R-EXP (- (RECIP-STAR fbut_)))) 0)))
(notation! 'FLAT-EXP 'kind 'functoid 'arity 1
           'english "the flat function t |-> t^(-$1) exp(-1/t) (0 for t <= 0)")

(def-by-nn-recursion 'RR-CK-FNS '()
  '(SEP fbcf_ (FUN RR RR)
     (FORALL fbct_ (IMPLIES (IN fbct_ RR) (IS-CONTINUOUS-AT RR-MS RR-MS fbcf_ fbct_))))
  '(fbck_ fbcv_)
  '(SEP fbcf_ (FUN RR RR)
     (FORSOME fbcg_ (AND (IN fbcg_ fbcv_)
                         (FORALL fbct_ (IMPLIES (IN fbct_ RR) (IS-DIFF-AT fbcf_ fbct_ (fbcg_ fbct_))))))))
(notation! 'RR-CK-FNS 'kind 'functoid 'arity 1
           'english "the real functions of class C^$1 on the line")

(def-predicate 'IS-RR-SMOOTH '(f)
  '(FORALL fbsk_ (IMPLIES (IN fbsk_ NN) (IN f (RR-CK-FNS fbsk_)))))
(notation! 'IS-RR-SMOOTH 'kind 'predicate 'arity 1
           'english "$1 is of class C^infinity on the line")

(def-by-nn-recursion 'RN-BUMP-UPTO '(fbbc_ fbbr_ fbbx_)
  '1
  '(fbbk_ fbbv_)
  '(* fbbv_ ((FLAT-EXP 0) (- (* fbbr_ fbbr_)
                             (* (- (fbbx_ (succ fbbk_)) (fbbc_ (succ fbbk_)))
                                (- (fbbx_ (succ fbbk_)) (fbbc_ (succ fbbk_))))))))
(notation! 'RN-BUMP-UPTO 'kind 'functoid 'arity 4
           'english "the product over the first $4 coordinates of the bump factors of $3 (centre $1, radius $2)")

(def-functoid 'RN-BUMP '(n u c r)
  '(VNB-LAMBDA fbby_ u (RN-BUMP-UPTO c r fbby_ n)))
(notation! 'RN-BUMP 'kind 'functoid 'arity 4
           'english "the bump on $2 in R^$1 with centre $3 and radius $4")

(def-predicate 'IS-CUTOFF '(n kk u psi)
  '(AND (IN psi (TEST-FNS n u))
     (AND (FORALL fbpx_ (IMPLIES (IN fbpx_ u)
            (AND (IN (psi fbpx_) RR) (AND (<= 0 (psi fbpx_)) (<= (psi fbpx_) 1)))))
          (FORSOME fbpv_ (AND (IS-OPEN (NVS-METRIC-SPACE (RN n)) fbpv_)
                           (AND (SUBSET kk fbpv_)
                             (AND (SUBSET fbpv_ u)
                                  (FORALL fbpx_ (IMPLIES (IN fbpx_ fbpv_) (= (psi fbpx_) 1))))))))))
(notation! 'IS-CUTOFF 'kind 'predicate 'arity 4
           'english "$4 is a smooth cutoff for the compact set $2 inside the open set $3 of R^$1")
