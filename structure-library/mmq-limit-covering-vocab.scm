;;; mmq-limit-covering-vocab.scm -- the covering ratio in the limit sigma -> 0 (Loomis's form of Theorem 7.72):
;;; limit covering profiles, a declared ALTERNATIVE to the covering profile of Def 7.49 / Def 7.51
;;; (construction-of-measures.pdf ch. 7 s.3.3; COV-PROFILE, HAS-BOUNDED-COVERING and HAS-UNIT-COVERING of
;;; structure-library/mmk-covering-profile-vocab.scm are kept as they are).
;;; DEFINITIONS ONLY.  Bundle MC7-I3 (wave M67).  Helper prefix mmq-.
;;; Destination: structure-library/mmq-limit-covering-vocab.scm.  Library: measure.
;;; Load window: after structure-library/mmj-covering-vocab.scm (COVN) and the files defining CLOSED-BALL,
;;; IS-TOTALLY-BOUNDED-IN and etimes; before theorem-library/mmq-limit-covering.scm.
;;;
;;;   HAS-TOTALLY-BOUNDED-BALLS(s, r0)   every closed ball of radius 0 < r < r0 is totally bounded in s
;;;                             (Remark 7.53: the same as (257), all N_g(closed B(x, r)) finite).
;;;   HAS-SMALL-SCALE-COVERING-BOUND(s, x, y, r, k)
;;;                             N_g(closed B(x, r)) <= k N_g(closed B(y, r)) for every 0 < g <= d, some d > 0:
;;;                             limsup_{g -> 0} N_g(closed B(x, r)) / N_g(closed B(y, r)) <= k.
;;;   HAS-UNIT-LIMIT-COVERING(s, r0)     closed balls of radius < r0 totally bounded, and for all x, y and
;;;                             0 < r < r0 the bound above with k = 1 + e for every e > 0; taken over both
;;;                             orders of x, y this says lim_{g -> 0} N_g(closed B(x, r)) / N_g(closed B(y, r)) = 1.
;;;   HAS-BOUNDED-LIMIT-COVERING(s, r0)  closed balls of radius < r0 totally bounded, and one k = C > 0 bounds
;;;                             limsup_{g -> 0} N_g(closed B(x, r)) / N_g(closed B(y, r)) for all x, y, 0 < r < r0.
;;;
;;; Why the limit and not lim* along an ultrafilter: the limit does not depend on the ultrafilter nor on the
;;; sequence g_n -> 0, it is what Loomis takes, and it implies the lim* comparison of the covering content for
;;; every nonprincipal ultrafilter (theorem small-scale-covering-rho-le).  The product is etimes, so the
;;; bound reads correctly even before the finiteness conjunct is used.

(def-predicate 'HAS-TOTALLY-BOUNDED-BALLS '(s r0)
  '(FORALL mqx_ (IMPLIES (IN mqx_ (PTS s)) (FORALL mqr_ (IMPLIES (POS-RR mqr_) (IMPLIES (< mqr_ r0)
     (IS-TOTALLY-BOUNDED-IN s (CLOSED-BALL s mqx_ mqr_))))))))
(notation! 'HAS-TOTALLY-BOUNDED-BALLS 'kind 'predicate 'arity 2
           'english "every closed ball of radius less than $2 is totally bounded in $1")

(def-predicate 'HAS-SMALL-SCALE-COVERING-BOUND '(s x y r k)
  '(FORSOME mqd_ (AND (POS-RR mqd_)
     (FORALL mqg_ (IMPLIES (POS-RR mqg_) (IMPLIES (<= mqg_ mqd_)
       (<= (COVN s mqg_ (CLOSED-BALL s x r)) (etimes k (COVN s mqg_ (CLOSED-BALL s y r))))))))))
(notation! 'HAS-SMALL-SCALE-COVERING-BOUND 'kind 'predicate 'arity 5
           'english "at every small enough scale the closed ball of radius $4 about $2 is covered by at most $5 times as many balls as the one about $3 in $1")

(def-predicate 'HAS-UNIT-LIMIT-COVERING '(s r0)
  '(AND (HAS-TOTALLY-BOUNDED-BALLS s r0)
     (FORALL mqx_ (IMPLIES (IN mqx_ (PTS s)) (FORALL mqy_ (IMPLIES (IN mqy_ (PTS s))
       (FORALL mqr_ (IMPLIES (POS-RR mqr_) (IMPLIES (< mqr_ r0)
         (FORALL mqe_ (IMPLIES (POS-RR mqe_) (HAS-SMALL-SCALE-COVERING-BOUND s mqx_ mqy_ mqr_ (+ 1 mqe_)))))))))))))
(notation! 'HAS-UNIT-LIMIT-COVERING 'kind 'predicate 'arity 2
           'english "$1 has a unit limit covering profile on (0, $2)")

(def-predicate 'HAS-BOUNDED-LIMIT-COVERING '(s r0)
  '(AND (HAS-TOTALLY-BOUNDED-BALLS s r0)
     (FORSOME mqc_ (AND (POS-RR mqc_)
       (FORALL mqx_ (IMPLIES (IN mqx_ (PTS s)) (FORALL mqy_ (IMPLIES (IN mqy_ (PTS s))
         (FORALL mqr_ (IMPLIES (POS-RR mqr_) (IMPLIES (< mqr_ r0)
           (HAS-SMALL-SCALE-COVERING-BOUND s mqx_ mqy_ mqr_ mqc_))))))))))))
(notation! 'HAS-BOUNDED-LIMIT-COVERING 'kind 'predicate 'arity 2
           'english "$1 has a bounded limit covering profile on (0, $2)")
