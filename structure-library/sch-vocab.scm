;;; sch-vocab.scm -- THE SCHWARTZ SPACE S(R^n) (FourierIntegrals 5.2, Def 5.6).  DEFINITIONS ONLY.
;;; Agent SCH-1, wave FT3 (2026-12-07), plan row 11 of scratchpad/triage/FOURIER-MAP-REPORT.md.
;;; New definitions, the user's to confirm.  DESTINATION: structure-library/sch-vocab.scm.
;;; Library: operator-algebras (CC-SUP-NORM is complex-analysis, RN-DOT is measure (FT-LEB-B's flb-vocab),
;;; MI-POW / MI-DERIV / IS-SMOOTH-ON are analysis (FT-PART's fpt-vocab); operator-algebras imports all three).
;;; Load window: after structure-library/fpt-vocab (FT-PART, with MI-POW stated with POWER), structure-library/
;;; flb-vocab (FT-LEB-B: RN-DOT), structure-library/cc-power-series (CC-SUP-NORM); before theorem-library/sch-*.
;;;
;;; V = FUN(INTERVAL(1, n), RR) is R^n (rn-vocab, option A); a function on R^n with complex values is an element
;;; of FUN(V, CC); V is open in NVS-METRIC-SPACE(RN(n)), so FT-PART's derivatives on an open set apply with u = V.
;;;
;;;   SCHWARTZ-SEMINORM(n, al, be, u)  p_{al,be}(u) = sup_{x in R^n} |x^al d^be u(x)|   (FI (176)); the sup is
;;;                                    CC-SUP-NORM (an extended real; finite exactly when the function is bounded).
;;;   SCHWARTZ-QNORM(n, k, be, u)      sup_{x in R^n} (1 + |x|^2)^k |d^be u(x)|, |x|^2 = RN-DOT(n, x, x): the
;;;                                    weighted family (the second family of the brief; FI 5.7 uses (1 + |x|)^m).
;;;   SCHWARTZ(n)                      S(R^n) (FI Def 5.6): the smooth u in FUN(V, CC) with every p_{al,be}(u)
;;;                                    finite (al, be multi-indices, elements of FUN(INTERVAL(1, n), NN)).
;;;   SCHWARTZ-SPACE(n)                S(R^n) as a CC vector space: CC-FN-MODULE(V, SCHWARTZ(n)) (pointwise
;;;                                    operations; the module of TEST-FNS is built the same way).
;;;
;;; Refinements of the plan row (SCHWARTZ, SCHWARTZ-SEMINORM, SCHWARTZ-SPACE): SCHWARTZ-QNORM is added; the
;;; seminorms carry n.  BINDERS: every bound name starts with `sch' and ends with `_'.

(def-functoid 'SCHWARTZ-SEMINORM '(n al be u)
  '(CC-SUP-NORM
     (VNB-LAMBDA schx_ (FUN (INTERVAL 1 n) RR)
       (* (MI-POW n schx_ al) ((MI-DERIV n (FUN (INTERVAL 1 n) RR) be u) schx_)))
     (FUN (INTERVAL 1 n) RR)))
(notation! 'SCHWARTZ-SEMINORM 'kind 'functoid 'arity 4
           'english "the Schwartz seminorm of $4 for the multi-indices $2 and $3 on R^$1"
           'tex "p_{$2,$3}($4)")

(def-functoid 'SCHWARTZ-QNORM '(n k be u)
  '(CC-SUP-NORM
     (VNB-LAMBDA schx_ (FUN (INTERVAL 1 n) RR)
       (* (power (+ 1 (RN-DOT n schx_ schx_)) k) ((MI-DERIV n (FUN (INTERVAL 1 n) RR) be u) schx_)))
     (FUN (INTERVAL 1 n) RR)))
(notation! 'SCHWARTZ-QNORM 'kind 'functoid 'arity 4
           'english "the weighted Schwartz seminorm of $4 of weight order $2 for the multi-index $3 on R^$1"
           'tex "q_{$2,$3}($4)")

(def-functoid 'SCHWARTZ '(n)
  '(SEP schf_ (FUN (FUN (INTERVAL 1 n) RR) CC)
     (AND (IS-SMOOTH-ON n (FUN (INTERVAL 1 n) RR) schf_)
          (FORALL scha_ (IMPLIES (IN scha_ (FUN (INTERVAL 1 n) NN))
            (FORALL schb_ (IMPLIES (IN schb_ (FUN (INTERVAL 1 n) NN))
              (IN (SCHWARTZ-SEMINORM n scha_ schb_ schf_) RR))))))))
(notation! 'SCHWARTZ 'kind 'functoid 'arity 1
           'english "the Schwartz space of R^$1"
           'tex "\\mathbf{S}(\\mathbb{R}^{$1})")   ; BOLDSPACE: the set; SCHWARTZ-SPACE prints alike

(def-functoid 'SCHWARTZ-SPACE '(n)
  '(CC-FN-MODULE (FUN (INTERVAL 1 n) RR) (SCHWARTZ n)))
(notation! 'SCHWARTZ-SPACE 'kind 'functoid 'arity 1
           'english "the Schwartz space of R^$1 as a complex vector space"
           'tex "\\mathbf{S}(\\mathbb{R}^{$1})")   ; FNSPACE-2: the structure, bold

;;; RN-WEIGHT-UPTO(x, k) = (1 + x(1)^2) ... (1 + x(k)^2), the product weight; 1 / RN-WEIGHT-UPTO(x, n) is integrable
;;; on R^n (a product of 1-d Cauchy densities) and bounds every Schwartz function up to a constant.
(def-by-nn-recursion 'RN-WEIGHT-UPTO '(schwx_)
  '1
  '(schwk_ schwv_)
  '(* schwv_ (+ 1 (* (schwx_ (succ schwk_)) (schwx_ (succ schwk_))))))
(notation! 'RN-WEIGHT-UPTO 'kind 'functoid 'arity 2
           'english "the product of 1 + $1(j)^2 over the first $2 coordinates of $1")
