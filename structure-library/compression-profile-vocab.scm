;;; mmb-vocab.scm -- compression profiles, volume growth functions and boundedly equivalent measures
;;; (construction-of-measures.pdf ch. 7 s.1.2-1.3: Defs 7.8, 7.9, 7.13, 7.18; the right limit f+ before 7.21).
;;; DEFINITIONS ONLY.  Bundle MC7-B (wave M67, 2026-12-08).  Helper prefix mmb-.
;;; DESTINATION: structure-library/compression-profile-vocab.scm.  Library: measure.
;;; Load window: after structure-library/doubling-functions.scm (NNREAL via hausdorff-vocab), the metric balls
;;; (metric-topology.scm), ESUP / EINF (extended-reals-pos.scm), INTEGRAL / INDICATOR / PTWISE-ETIMES
;;; (integral.scm) and IS-MEASURABLE-FN; before theorem-library/compression-profiles.scm.
;;;
;;; COMP-PROFILE(s, nu, sv)         Def 7.8: comp(nu, s) = sup { nu(B(x, r)) / nu(B(x', r)) : x, x' in X, 0 < r <= s }
;;;                                 when every ball of radius 0 < r <= s has positive finite measure, else +inf.
;;;                                 Written as ONE supremum: +inf joins the set exactly when some such ball has
;;;                                 measure 0 or +inf (so the sup is +inf then, and the sup of the ratios else).
;;; HAS-BOUNDED-COMPRESSION(s, nu, r0)  Def 7.9: comp(nu, r) <= C for all 0 < r < r0, some positive C.
;;; HAS-UNIT-COMPRESSION(s, nu, r0)     Def 7.9 with C = 1.
;;; IS-BOUNDEDLY-EQUIVALENT-MEASURES(omega, ca, mu, nu)  Def 7.13: k nu(E) <= mu(E) <= K nu(E) on ca, k, K > 0
;;;                                 (the positivity of the constants is the notes' intent; extended products).
;;; IS-RN-DERIVATIVE(omega, ca, mu, nu, h)  h is a Radon-Nikodym derivative dmu/dnu: measurable, and
;;;                                 mu(E) = integral of h 1_E dnu for every E in ca (Thm 3.10's conclusion).
;;; IS-VOLUME-GROWTH(s, nu, f, r0, cl, cu)  Def 7.18 with Prop 7.17's conditions on f: f : [0, inf) -> [0, inf]
;;;                                 nondecreasing and left continuous (f(t) = sup of f on [0, t) for t > 0),
;;;                                 f(t) > 0 for t > 0, f finite on (0, r0), and cl f(r) <= nu(B(x, r)) <= cu f(r)
;;;                                 for x in X, 0 < r < r0 (inequality (213)); cl, cu are the compression bounds.
;;;                                 f takes values in [0, +inf]: with f finite on all of [0, inf) Prop 7.17 is
;;;                                 false for finite r0 (see the report).
;;; RIGHT-LIMIT-AT(f, r)            f+(r) (before Cor 7.21): inf of f(t) over t > r, t >= 0; for nondecreasing f
;;;                                 the limit of f(t) as t -> r from the right.

(def-functoid 'COMP-PROFILE '(s nu sv)
  '(ESUP (SEP cpq_ RR-POS-STAR
     (OR (AND (= cpq_ POS-INF)
              (FORSOME cpx_ (AND (IN cpx_ (PTS s))
                (FORSOME cpr_ (AND (POS-RR cpr_) (AND (<= cpr_ sv)
                  (NOT (AND (< 0 (nu (BALL s cpx_ cpr_))) (IN (nu (BALL s cpx_ cpr_)) RR)))))))))
         (FORSOME cpx_ (AND (IN cpx_ (PTS s))
           (FORSOME cpy_ (AND (IN cpy_ (PTS s))
             (FORSOME cpr_ (AND (POS-RR cpr_) (AND (<= cpr_ sv)
               (AND (IN (nu (BALL s cpx_ cpr_)) RR)
                 (AND (< 0 (nu (BALL s cpy_ cpr_))) (AND (IN (nu (BALL s cpy_ cpr_)) RR)
                   (= cpq_ (* (recip (nu (BALL s cpy_ cpr_))) (nu (BALL s cpx_ cpr_))))))))))))))))))
(notation! 'COMP-PROFILE 'kind 'functoid 'arity 3
           'english "the compression profile of $2 on $1 at $3")

(def-predicate 'HAS-BOUNDED-COMPRESSION '(s nu r0)
  '(FORSOME bcc_ (AND (POS-RR bcc_)
     (FORALL bcr_ (IMPLIES (POS-RR bcr_) (IMPLIES (< bcr_ r0) (<= (COMP-PROFILE s nu bcr_) bcc_)))))))
(notation! 'HAS-BOUNDED-COMPRESSION 'kind 'predicate 'arity 3
           'english "$2 has bounded compression profile on (0, $3) in $1")

(def-predicate 'HAS-UNIT-COMPRESSION '(s nu r0)
  '(FORALL bcr_ (IMPLIES (POS-RR bcr_) (IMPLIES (< bcr_ r0) (<= (COMP-PROFILE s nu bcr_) 1)))))
(notation! 'HAS-UNIT-COMPRESSION 'kind 'predicate 'arity 3
           'english "$2 has unit compression profile on (0, $3) in $1")

(def-predicate 'IS-BOUNDEDLY-EQUIVALENT-MEASURES '(omega ca mu nu)
  '(FORSOME bmk_ (FORSOME bmu_ (AND (POS-RR bmk_) (AND (POS-RR bmu_)
     (FORALL bme_ (IMPLIES (IN bme_ ca)
       (AND (<= (etimes bmk_ (nu bme_)) (mu bme_)) (<= (mu bme_) (etimes bmu_ (nu bme_)))))))))))
(notation! 'IS-BOUNDEDLY-EQUIVALENT-MEASURES 'kind 'predicate 'arity 4
           'english "$3 and $4 are boundedly equivalent measures on $2")

(def-predicate 'IS-RN-DERIVATIVE '(omega ca mu nu h)
  '(AND (IS-MEASURABLE-FN omega ca h)
     (FORALL rne_ (IMPLIES (IN rne_ ca)
       (= (mu rne_) (INTEGRAL omega ca nu (PTWISE-ETIMES omega h (INDICATOR omega rne_))))))))
(notation! 'IS-RN-DERIVATIVE 'kind 'predicate 'arity 5
           'english "$5 is a Radon-Nikodym derivative of $3 with respect to $4 on $2")

(def-predicate 'IS-VOLUME-GROWTH '(s nu f r0 cl cu)
  '(AND (IN f (FUN NNREAL RR-POS-STAR))
    (AND (FORALL vgt_ (IMPLIES (IN vgt_ NNREAL) (FORALL vgu_ (IMPLIES (IN vgu_ NNREAL)
           (IMPLIES (<= vgt_ vgu_) (<= (f vgt_) (f vgu_)))))))
    (AND (FORALL vgt_ (IMPLIES (IN vgt_ NNREAL) (IMPLIES (< 0 vgt_)
           (= (f vgt_) (ESUP (SEP vgv_ RR-POS-STAR
                               (FORSOME vgu_ (AND (IN vgu_ NNREAL) (AND (< vgu_ vgt_) (= vgv_ (f vgu_)))))))))))
    (AND (FORALL vgt_ (IMPLIES (IN vgt_ NNREAL) (IMPLIES (< 0 vgt_) (< 0 (f vgt_)))))
    (AND (POS-RR cl) (AND (POS-RR cu)
      (FORALL vgx_ (IMPLIES (IN vgx_ (PTS s)) (FORALL vgr_ (IMPLIES (POS-RR vgr_) (IMPLIES (< vgr_ r0)
        (AND (IN (f vgr_) RR)
          (AND (<= (* cl (f vgr_)) (nu (BALL s vgx_ vgr_)))
               (<= (nu (BALL s vgx_ vgr_)) (* cu (f vgr_)))))))))))))))))
(notation! 'IS-VOLUME-GROWTH 'kind 'predicate 'arity 6
           'english "$3 is a volume growth function for $2 on (0, $4) in $1 with compression bounds $5, $6")

(def-functoid 'RIGHT-LIMIT-AT '(f r)
  '(EINF (SEP rlv_ RR-POS-STAR (FORSOME rlt_ (AND (IN rlt_ NNREAL) (AND (< r rlt_) (= rlv_ (f rlt_))))))))
(notation! 'RIGHT-LIMIT-AT 'kind 'functoid 'arity 2
           'english "the right limit $1($2+)")
