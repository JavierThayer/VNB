;;; sc2m-vocab.scm -- th-main ch. 8 bundle 5 (SC-2M): the scale of a multiplication operator in its concrete
;;; weighted form.  DEFINITIONS ONLY: no proof, no support, no axiom.  Agent SC-2M, 2026-12-11.
;;; DESTINATION: structure-library/sc2m-vocab.scm.  Library: compact-groups (CL2D-HILBERT, CL2D-SET and
;;; CL2D-CLASS are assigned there).
;;; Load window: after structure-library/cl2-direct-vocab (CL2D-*), integral.scm (INTEGRAL, PTWISE-ETIMES,
;;; INDICATOR, IS-MEASURABLE-FN), complex-inner-product.scm (IP-NORM), and the RPOW-STAR file.  Nothing is cited.
;;;
;;; THE SETTING (th-main s. 8.2, proof of Thm 8.8: "we may assume A = M(g)"; Ex 8.3).  For a self-adjoint
;;; multiplication operator M(g) on L^2_mu(X), H^s(M(g)) is L^2 of the measure (1 + |g|)^s mu, isometrically.
;;; This file names that scale for an arbitrary measurable weight w >= 1 (w = 1 + |g| for M(g); w = 1 + |x|^2
;;; for -Delta on the Fourier side, th-main Prop 8.14), for EVERY real s (H^-s of M(g) is L^2 of w^-s mu,
;;; th-main Ex 8.6 / Prop 8.7).  It does not depend on how H^s(T) is built for a general self-adjoint T
;;; (decision D1 of CH8-MAP); a bridge "H^s(M(g)) = SCALE-HS(..., 1 + |g|, s)" is one theorem of SC-1.
;;;
;;;   IS-SCALE-WEIGHT(om, ca, w)          w : om -> RR measurable with 1 <= w(x) everywhere.
;;;   SCALE-DENSITY(om, w, s)             x |-> w(x)^s (RPOW-STAR).
;;;   SCALE-MEASURE(om, ca, mu, w, s)     the measure mu_s = w^s mu: E |-> int w^s 1_E dmu, written exactly as
;;;                                       the tree's density theorems state a density measure (density-measure,
;;;                                       weight-rintegral, density-change), so they apply to it as stated.
;;;   SCALE-HS(om, ca, mu, w, s)          H^s = L^2(om, mu_s), the direct complex L^2 (CL2D-HILBERT).
;;;   SCALE-SET(om, ca, mu, w, s)         its representatives: CL2D-SET of mu_s.
;;;   SCALE-CLASS(om, ca, mu, w, s, f)    the class [f]_s of f in H^s.
;;;   SCALE-NORM(om, ca, mu, w, s, f)     ||f||_s = the norm of [f]_s in H^s.
;;;   CL2D-MULT-OP(om, ca, rho, h)        the multiplication operator [f] |-> [h f] on CL2D-HILBERT(om, ca, rho)
;;;                                       (bounded when h is bounded); the representative is the CHOICE of the
;;;                                       class, as in CL2D-COMP-OP.
;;;   SCALE-OP-BOUND(om1, ca1, mu1, w1, s0, s, om2, ca2, mu2, w2, t0, t, tt, c)
;;;                                       "tt maps H^s into H^t with bound c": tt is an operator on H^s0 (the
;;;                                       bottom of the scale) and for every f in H^s there is g in H^t with
;;;                                       tt([f]_s0) = [g]_t0 and ||g||_t <= c ||f||_s.  For s >= s0, t >= t0 this
;;;                                       is the notes' "T maps H^s(A) into H^t(B) with norm <= c": an element of
;;;                                       H^s is an element of H^s0 (w >= 1), read through its representative.
;;;   SCALE-RESTRICT(om1, ca1, mu1, w1, s0, s, om2, ca2, mu2, w2, t0, t, tt)
;;;                                       the operator H^s -> H^t induced by tt (the notes' "T : H^s(A) -> H^t(B)"):
;;;                                       z |-> [g]_t for g in H^t with tt([CHOICE z]_s0) = [g]_t0 (a CHOICE).
;;;   SCALE-INC(om, ca, mu, w, s, r)      the inclusion H^s -> H^r, z |-> [CHOICE z]_r (r <= s).
;;;
;;; Binders s2x_ s2e_ s2z_ s2f_ s2g_; parameters s2*_ ; used by no other file.

(def-predicate 'IS-SCALE-WEIGHT '(s2o_ s2a_ s2w_)
  '(AND (IS-MEASURABLE-FN s2o_ s2a_ s2w_)
        (FORALL s2x_ (IMPLIES (IN s2x_ s2o_) (AND (IN (s2w_ s2x_) RR) (<= 1 (s2w_ s2x_)))))))
(notation! 'IS-SCALE-WEIGHT 'kind 'predicate 'arity 3
           'english "$3 is a measurable weight >= 1 on $1")

(def-functoid 'SCALE-DENSITY '(s2o_ s2w_ s2s_)
  '(VNB-LAMBDA s2x_ s2o_ (RPOW-STAR (s2w_ s2x_) s2s_)))
(notation! 'SCALE-DENSITY 'kind 'functoid 'arity 3
           'english "the function $2^$3 on $1" 'tex "{$2}^{$3}")

(def-functoid 'SCALE-MEASURE '(s2o_ s2a_ s2m_ s2w_ s2s_)
  '(VNB-LAMBDA s2e_ s2a_
     (INTEGRAL s2o_ s2a_ s2m_ (PTWISE-ETIMES s2o_ (SCALE-DENSITY s2o_ s2w_ s2s_) (INDICATOR s2o_ s2e_)))))
(notation! 'SCALE-MEASURE 'kind 'functoid 'arity 5
           'english "the measure $4^$5 $3 on $1" 'tex "{$3}_{[{$5}]}")

(def-functoid 'SCALE-HS '(s2o_ s2a_ s2m_ s2w_ s2s_)
  '(CL2D-HILBERT s2o_ s2a_ (SCALE-MEASURE s2o_ s2a_ s2m_ s2w_ s2s_)))
(notation! 'SCALE-HS 'kind 'functoid 'arity 5
           'english "the Hilbert space H^$5 = L^2 of $4^$5 $3 on $1" 'tex "\\mathbf{H}^{$5}")

(def-functoid 'SCALE-SET '(s2o_ s2a_ s2m_ s2w_ s2s_)
  '(CL2D-SET s2o_ s2a_ (SCALE-MEASURE s2o_ s2a_ s2m_ s2w_ s2s_)))
(notation! 'SCALE-SET 'kind 'functoid 'arity 5
           'english "the functions square-integrable for $4^$5 $3 on $1" 'tex "\\mathcal{H}^{$5}")

(def-functoid 'SCALE-CLASS '(s2o_ s2a_ s2m_ s2w_ s2s_ s2f_)
  '(CL2D-CLASS s2o_ s2a_ (SCALE-MEASURE s2o_ s2a_ s2m_ s2w_ s2s_) s2f_))
(notation! 'SCALE-CLASS 'kind 'functoid 'arity 6
           'english "the class of $6 in H^$5" 'tex "[{$6}]_{$5}")

(def-functoid 'SCALE-NORM '(s2o_ s2a_ s2m_ s2w_ s2s_ s2f_)
  '(IP-NORM (CL2D-HILBERT s2o_ s2a_ (SCALE-MEASURE s2o_ s2a_ s2m_ s2w_ s2s_))
            (CL2D-CLASS s2o_ s2a_ (SCALE-MEASURE s2o_ s2a_ s2m_ s2w_ s2s_) s2f_)))
(notation! 'SCALE-NORM 'kind 'functoid 'arity 6
           'english "the H^$5 norm of $6" 'tex "\\|{$6}\\|_{$5}")

(def-functoid 'CL2D-MULT-OP '(s2o_ s2a_ s2r_ s2h_)
  '(VNB-LAMBDA s2z_ (VEC (CL2D-HILBERT s2o_ s2a_ s2r_))
     (CL2D-CLASS s2o_ s2a_ s2r_ (VNB-LAMBDA s2x_ s2o_ (* (s2h_ s2x_) ((CHOICE s2z_) s2x_))))))
(notation! 'CL2D-MULT-OP 'kind 'functoid 'arity 4
           'english "the multiplication operator by $4 on the direct complex L^2 of $3" 'tex "M({$4})")

(def-predicate 'SCALE-OP-BOUND '(s2o1_ s2a1_ s2m1_ s2w1_ s2s0_ s2s_ s2o2_ s2a2_ s2m2_ s2w2_ s2t0_ s2t_ s2tt_ s2c_)
  '(FORALL s2f_ (IMPLIES (IN s2f_ (SCALE-SET s2o1_ s2a1_ s2m1_ s2w1_ s2s_))
     (FORSOME s2g_ (AND (IN s2g_ (SCALE-SET s2o2_ s2a2_ s2m2_ s2w2_ s2t_))
       (AND (= (s2tt_ (SCALE-CLASS s2o1_ s2a1_ s2m1_ s2w1_ s2s0_ s2f_))
               (SCALE-CLASS s2o2_ s2a2_ s2m2_ s2w2_ s2t0_ s2g_))
            (<= (SCALE-NORM s2o2_ s2a2_ s2m2_ s2w2_ s2t_ s2g_)
                (* s2c_ (SCALE-NORM s2o1_ s2a1_ s2m1_ s2w1_ s2s_ s2f_)))))))))
(notation! 'SCALE-OP-BOUND 'kind 'predicate 'arity 14
           'english "$13 maps H^$6 into H^$12 with bound $14")

(def-functoid 'SCALE-RESTRICT '(s2o1_ s2a1_ s2m1_ s2w1_ s2s0_ s2s_ s2o2_ s2a2_ s2m2_ s2w2_ s2t0_ s2t_ s2tt_)
  '(VNB-LAMBDA s2z_ (VEC (SCALE-HS s2o1_ s2a1_ s2m1_ s2w1_ s2s_))
     (SCALE-CLASS s2o2_ s2a2_ s2m2_ s2w2_ s2t_
       (CHOICE (SEP s2g_ (SCALE-SET s2o2_ s2a2_ s2m2_ s2w2_ s2t_)
                 (= (s2tt_ (SCALE-CLASS s2o1_ s2a1_ s2m1_ s2w1_ s2s0_ (CHOICE s2z_)))
                    (SCALE-CLASS s2o2_ s2a2_ s2m2_ s2w2_ s2t0_ s2g_)))))))
(notation! 'SCALE-RESTRICT 'kind 'functoid 'arity 13
           'english "the operator H^$6 -> H^$12 induced by $13" 'tex "{$13}|_{\\mathbf{H}^{$6}}")

(def-functoid 'SCALE-INC '(s2o_ s2a_ s2m_ s2w_ s2s_ s2r_)
  '(VNB-LAMBDA s2z_ (VEC (SCALE-HS s2o_ s2a_ s2m_ s2w_ s2s_))
     (SCALE-CLASS s2o_ s2a_ s2m_ s2w_ s2r_ (CHOICE s2z_))))
(notation! 'SCALE-INC 'kind 'functoid 'arity 6
           'english "the inclusion H^$5 -> H^$6" 'tex "\\iota_{{$5},{$6}}")
