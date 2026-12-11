;;; mmk-covering-profile-vocab.scm -- the covering profile and bounded / unit covering profiles
;;; (construction-of-measures.pdf ch. 7 s.3.3: Def 7.49 (Eq. 255), Def 7.51, the unit case after (259)),
;;; and the termwise scaling of a sequence in [0, +inf] (for the scaling law of lim*, used by Prop 7.56).
;;; DEFINITIONS ONLY.  Bundle MC7-H1 (wave M67, 2026-12-08).  Helper prefix mmk-.
;;; Destination: structure-library/mmk-covering-profile-vocab.scm.  Library: measure.
;;; Load window: after structure-library/mmj-covering-vocab.scm (COVN) and structure-library/mmj-ultrafilter-vocab.scm;
;;; before theorem-library/mmk-covering-profile.scm.
;;;
;;;   SEQ-SCALE(c, xq)          the termwise product n |-> etimes(c, xq(n)) of a sequence in [0, +inf] by c.
;;;   COV-PROFILE(s, sv)        Def 7.49, Eq. (255): cov(sv) = sup { N_g(closed B(x, r)) / N_g(closed B(y, r)) :
;;;                             x, y in X, 0 < r <= sv, 0 < g <= sv } when every N_g(closed B(x, r)) with
;;;                             0 < r, g <= sv is finite, else +inf.  Written as ONE supremum (as COMP-PROFILE of
;;;                             MC7-B is): +inf joins the set exactly when some such covering number is infinite.
;;;                             Every covering number of a closed ball of radius >= 0 is >= 1 (Remark 7.50), so
;;;                             the quotient of two finite ones is a real number.
;;;   HAS-BOUNDED-COVERING(s, r0)   Def 7.51: cov(t) <= C for all 0 < t < r0, some positive C.  r0 in (0, +inf].
;;;   HAS-UNIT-COVERING(s, r0)      the unit covering profile (after (259)): Def 7.51 with C = 1.  Remark 7.52's
;;;                             characterisation (c = C = 1 in (259)) is the theorem unit-covering-iff.

(def-functoid 'SEQ-SCALE '(c xq)
  '(VNB-LAMBDA mkn_ NN (etimes c (xq mkn_))))
(notation! 'SEQ-SCALE 'kind 'functoid 'arity 2
           'english "the termwise product of the sequence $2 by $1")

(def-functoid 'COV-PROFILE '(s sv)
  '(ESUP (SEP mkq_ RR-POS-STAR
     (OR (AND (= mkq_ POS-INF)
              (FORSOME mkx_ (AND (IN mkx_ (PTS s))
                (FORSOME mkr_ (AND (POS-RR mkr_) (AND (<= mkr_ sv)
                  (FORSOME mkg_ (AND (POS-RR mkg_) (AND (<= mkg_ sv)
                    (NOT (IN (COVN s mkg_ (CLOSED-BALL s mkx_ mkr_)) RR)))))))))))
         (FORSOME mkx_ (AND (IN mkx_ (PTS s))
           (FORSOME mky_ (AND (IN mky_ (PTS s))
             (FORSOME mkr_ (AND (POS-RR mkr_) (AND (<= mkr_ sv)
               (FORSOME mkg_ (AND (POS-RR mkg_) (AND (<= mkg_ sv)
                 (AND (IN (COVN s mkg_ (CLOSED-BALL s mkx_ mkr_)) RR)
                   (AND (IN (COVN s mkg_ (CLOSED-BALL s mky_ mkr_)) RR)
                     (= mkq_ (* (COVN s mkg_ (CLOSED-BALL s mkx_ mkr_))
                                (recip (COVN s mkg_ (CLOSED-BALL s mky_ mkr_)))))))))))))))))))))
(notation! 'COV-PROFILE 'kind 'functoid 'arity 2
           'english "the covering profile of $1 at $2")

(def-predicate 'HAS-BOUNDED-COVERING '(s r0)
  '(FORSOME mkc_ (AND (POS-RR mkc_)
     (FORALL mkt_ (IMPLIES (POS-RR mkt_) (IMPLIES (< mkt_ r0) (<= (COV-PROFILE s mkt_) mkc_)))))))
(notation! 'HAS-BOUNDED-COVERING 'kind 'predicate 'arity 2
           'english "$1 has a bounded covering profile on (0, $2)")

(def-predicate 'HAS-UNIT-COVERING '(s r0)
  '(FORALL mkt_ (IMPLIES (POS-RR mkt_) (IMPLIES (< mkt_ r0) (<= (COV-PROFILE s mkt_) 1)))))
(notation! 'HAS-UNIT-COVERING 'kind 'predicate 'arity 2
           'english "$1 has a unit covering profile on (0, $2)")
