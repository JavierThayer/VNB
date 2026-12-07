;;; ftc-vocab.scm -- the name of Lebesgue measure on the line.
;;; DEFINITIONS ONLY.  Agent FT-FTC, wave FT1 (2026-12-06).  Destination: structure-library/ftc-vocab.scm.
;;; Library: measure.  Load window: after theorem-library/lebesgue-measure-line (the Caratheodory term) and
;;; structure-library/borel (BOREL-SETS); just before theorem-library/ftc.scm.
;;;
;;;   LEB-LINE = RES(lam, BOREL-SETS(RR-MS))   where
;;;   lam      = RES(lam*, CARATHEODORY-SETS(RR, lam*)),
;;;   lam*     = METHOD-I-OUTER(RR, CLOSED-INTERVALS, ols_ |-> INTERVAL-LENGTH(ols_)),
;;;
;;; i.e. the restriction to the Borel sets of the line of the Caratheodory (Lebesgue) measure that
;;; lebesgue-measure-ccint, lebesgue-translation-invariant and lebesgue-measure-unique write out.
;;; The restriction is to the Borel sets (the decision of the Fourier plan, section 6 item 1): the
;;; product and push-forward machinery of the tree is Borel.

(def-constant 'LEB-LINE
  (list 'leb-line-def
        '(== LEB-LINE
             (RES (RES (METHOD-I-OUTER RR CLOSED-INTERVALS (VNB-LAMBDA ols_ CLOSED-INTERVALS (INTERVAL-LENGTH ols_)))
                       (CARATHEODORY-SETS RR (METHOD-I-OUTER RR CLOSED-INTERVALS
                                                (VNB-LAMBDA ols_ CLOSED-INTERVALS (INTERVAL-LENGTH ols_)))))
                  (BOREL-SETS RR-MS)))))
(notation! 'LEB-LINE 'kind 'constant 'arity 0
           'english "Lebesgue measure on the Borel sets of the line" 'tex "\\lambda")
