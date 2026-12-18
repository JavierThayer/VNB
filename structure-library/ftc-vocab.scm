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

;;; WITNESS (2026-12-15): a constant denotes, so its right side must.  Proved before the definition, without the constant.
;;; The term is a function on the Borel sets: the restriction of the Lebesgue measure, which is a function on the
;;; Caratheodory sets, and every Borel set is one.
(define ftv-outer '(METHOD-I-OUTER RR CLOSED-INTERVALS (VNB-LAMBDA ols_ CLOSED-INTERVALS (INTERVAL-LENGTH ols_))))
(define ftv-sets  (list 'CARATHEODORY-SETS 'RR ftv-outer))
(define ftv-meas  (list 'RES ftv-outer ftv-sets))
(define ftv-borel '(BOREL-SETS RR-MS))
(sp (make-wff (list 'IN (list 'RES ftv-meas ftv-borel) (list 'FUN ftv-borel))))
(fact 'lebesgue-outer-measure)
(let* ((m  (dk-cite! 'caratheodory-measure 'RR ftv-outer))
       (ty (dk-project! (list 'IN ftv-meas (list 'FUN ftv-sets 'RR-POS-STAR)) 'IS-MEASURE m)))
  (dk-project! (list 'IN ftv-meas (list 'FUN ftv-sets)) 'fun-codomain-iff ty))
(fact 'rr-is-metric-space)
(dk-cite! 'pfw-borel-sigma-algebra 'RR-MS)
(dk-have! (list 'SUBSET ftv-borel ftv-sets)
  (dk-lane
    (lambda ()
      (let ((sa (dk-cite! 'pfw-borel-sigma-algebra 'RR-MS)))
        (dk-cite! 'rr-ms@pts)
        (dk-project! (list 'SUBSET ftv-borel '(POWER RR)) 'IS-SIGMA-ALGEBRA (dk-rewrite-h! sa '(PTS RR-MS) 'RR)))
      (mac 'subset-def)
      (let ((z (dk-di-var!)))
        (dk-cite! 'lebesgue-borel-measurable z)
        (dk-cite! 'subset-mem-fwd ftv-borel '(POWER RR) z)
        (dk-have-and! (list 'IN z '(POWER RR)) (list 'IS-CARATHEODORY-MEASURABLE 'RR ftv-outer z))
        (dk-iff-bwd! (dk-cite! 'caratheodory-sets-membership 'RR ftv-outer z))
        (if (not (sequent-node-grounded? (proof-state-focus *ps*))) (dk-ass!))))))
(dk-have-and! (list 'IN ftv-meas (list 'FUN ftv-sets)) (list 'SUBSET ftv-borel ftv-sets))
(dk-cite! 'res-typing ftv-sets ftv-borel ftv-meas)
(dk-ass!)
(qed 'leb-line-term-in-fun)
(definition-witness! 'LEB-LINE 'leb-line-term-in-fun)
(def-constant 'LEB-LINE
  (list 'leb-line-def
        '(== LEB-LINE
             (RES (RES (METHOD-I-OUTER RR CLOSED-INTERVALS (VNB-LAMBDA ols_ CLOSED-INTERVALS (INTERVAL-LENGTH ols_)))
                       (CARATHEODORY-SETS RR (METHOD-I-OUTER RR CLOSED-INTERVALS
                                                (VNB-LAMBDA ols_ CLOSED-INTERVALS (INTERVAL-LENGTH ols_)))))
                  (BOREL-SETS RR-MS)))))
(notation! 'LEB-LINE 'kind 'constant 'arity 0
           'english "Lebesgue measure on the Borel sets of the line" 'tex "\\lambda")
