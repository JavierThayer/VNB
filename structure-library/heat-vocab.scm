;;; heat-vocab.scm -- the heat equation u' = -A u for a positive self-adjoint A (th-main, Operadores, sec. 9.3).
;;;
;;;   IS-HEAT-SOLUTION(v, G, u0, u)   u : RR -> H is a solution of the heat equation for the operator with graph G
;;;                                   and initial value u0: u(0) = u0; u is norm-continuous at every t >= 0 along
;;;                                   s >= 0; at every t > 0, u has a derivative L (IS-DIFF-AT-V in the real normed
;;;                                   space underlying H) and (u(t), -L) lies in G, that is u'(t) = -A u(t).
;;;   HEAT-EXP(v, G, t, u0)           the value at t of the solution with initial value u0 (an IOTA); the notes write
;;;                                   exp(-tA) u0.  Both binders are guarded (x in VEC v, the solution in FUN(RR, VEC v)),
;;;                                   so that a set-building term holding HEAT-EXP passes the binder-predicativity gate
;;;                                   (HEAT2, 2026-12-20; the body had been IOTA x. FORSOME w. IS-HEAT-SOLUTION(v, G, u0, w)
;;;                                   and w(t) = x).  heat-exp-spec and heat-exp-value (theorem-library/heat-equation.scm)
;;;                                   prove that it is well defined for t >= 0 when A is positive and self-adjoint.
;;;
;;; Parameters hsv_ hsg_ hsu0_ hsu_ hst_; binders hss_ hse_ hsd_ hsl_ hsx_ hsw_.
(def-predicate 'IS-HEAT-SOLUTION '(hsv_ hsg_ hsu0_ hsu_)
  '(AND (IN hsu_ (FUN RR (VEC hsv_)))
   (AND (= (hsu_ 0) hsu0_)
   (AND (FORALL hst_ (IMPLIES (IN hst_ RR) (IMPLIES (<= 0 hst_)
          (FORALL hse_ (IMPLIES (POS-RR hse_)
            (FORSOME hsd_ (AND (POS-RR hsd_)
              (FORALL hss_ (IMPLIES (IN hss_ RR) (IMPLIES (<= 0 hss_) (IMPLIES (< (ABS (- hss_ hst_)) hsd_)
                (< (IP-NORM hsv_ ((VADD hsv_) (hsu_ hss_) ((VNEG hsv_) (hsu_ hst_)))) hse_))))))))))))
        (FORALL hst_ (IMPLIES (IN hst_ RR) (IMPLIES (< 0 hst_)
          (FORSOME hsl_ (AND (IS-DIFF-AT-V (CNVS-AS-NVS (CIPS-CNVS hsv_)) hsu_ hst_ hsl_)
                             (IN (LIST (hsu_ hst_) ((VNEG hsv_) hsl_)) hsg_))))))))))
(notation! 'IS-HEAT-SOLUTION 'kind 'predicate 'arity 4
           'english "$4 solves the heat equation u' = -A u for the operator A with graph $2 in $1, with u(0) = $3"
           'tex "{$4}\\ \\text{solves}\\ u' = -A_{$2}u,\\ u(0) = {$3}")

(def-functoid 'HEAT-EXP '(hsv_ hsg_ hst_ hsu0_)
  '(IOTA hsx_ (AND (IN hsx_ (VEC hsv_))
     (FORSOME hsw_ (AND (IN hsw_ (FUN RR (VEC hsv_))) (AND (IS-HEAT-SOLUTION hsv_ hsg_ hsu0_ hsw_) (= (hsw_ hst_) hsx_)))))))
(notation! 'HEAT-EXP 'kind 'functoid 'arity 4
           'english "exp(-$3 A) $4, the value at $3 of the solution of u' = -A u with u(0) = $4, A with graph $2 in $1"
           'tex "\\exp(-{$3}A_{$2})\\,{$4}")
