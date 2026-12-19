;;; l2-linf-vocab.scm -- the functions of L^2 + L^inf (th-main 9.6).
;;; Vocabulary only.  (B48c, 2026-12-15.)
;;;
;;; Sets of complex functions on om, before a.e. identification, for a measure mu on ca.
;;;   LINF-FNS(om, ca, mu)      measurable h, with {x : m < |h(x)|} a null set for some real m >= 0.
;;;   L2-LINF-FNS(om, ca, mu)   the functions g + h, g square integrable (CL2D-SET), h in LINF-FNS.
;;; Dependencies: CL2D-SET, IS-NULL-SET, IS-COMPLEX-MEASURABLE-FN.  Library: compact-groups.

(def-functoid 'LINF-FNS '(slo_ sla_ slm_)
  '(SEP slh_ (FUN slo_ CC)
     (AND (IS-COMPLEX-MEASURABLE-FN slo_ sla_ slh_)
       (FORSOME slk_ (AND (IN slk_ RR) (AND (<= 0 slk_)
         (IS-NULL-SET slo_ sla_ slm_ (SEP slx_ slo_ (< slk_ (magnitude (slh_ slx_)))))))))))
(def-functoid 'L2-LINF-FNS '(slo_ sla_ slm_)
  '(SEP slf_ (FUN slo_ CC)
     (FORSOME slg_ (AND (IN slg_ (CL2D-SET slo_ sla_ slm_))
       (FORSOME slh_ (AND (IN slh_ (LINF-FNS slo_ sla_ slm_))
         (FORALL slx_ (IMPLIES (IN slx_ slo_) (= (slf_ slx_) (+ (slg_ slx_) (slh_ slx_)))))))))))

(notation! 'LINF-FNS 'kind 'functoid 'arity 3 'english "the essentially bounded measurable complex functions on $1 with respect to $3"
           'tex "\\mathcal{L}^{\\infty}({$1},{$3})")
(notation! 'L2-LINF-FNS 'kind 'functoid 'arity 3 'english "the sums of a square-integrable and an essentially bounded function on $1 with respect to $3"
           'tex "(\\mathcal{L}^{2}+\\mathcal{L}^{\\infty})({$1},{$3})")
