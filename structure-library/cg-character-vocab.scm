;;; cg-character-vocab.scm -- CONTINUOUS CHARACTERS of a metric group.
;;; Bundle B25, 2026-12-13.  DEFINITIONS ONLY: no proof, no support, no axiom.
;;; Destination: structure-library/cg-character-vocab.scm.  Library: compact-groups.
;;; Load window: after ccr4-vocab (UNIT-CIRCLE, IS-ADD-CHARACTER) and isom2-vocab (METRIC-GROUP-MS).
;;;
;;; Source: F. J. Thayer, "Compact Groups and their Representations", sec. 3.3.
;;;
;;;   IS-CONTINUOUS-CHARACTER(g, c)   c is a continuous homomorphism of g into the unit circle
;;;   CONTINUOUS-CHARACTERS(g)        the set of the continuous characters of g
;;;
;;; The shape is that of IS-ADD-CHARACTER(k, c), the characters of the additive group of a normed field k;
;;; the theorem additive-character-is-continuous-character says that the two notions agree on that group.

(def-predicate 'IS-CONTINUOUS-CHARACTER '(cgrg_ cgrc_)
  '(AND (IN cgrc_ (FUN (PTS (METRIC-GROUP-MS cgrg_)) UNIT-CIRCLE))
   (AND (FORALL cgrx_ (IMPLIES (IN cgrx_ (PTS (METRIC-GROUP-MS cgrg_)))
          (FORALL cgry_ (IMPLIES (IN cgry_ (PTS (METRIC-GROUP-MS cgrg_)))
            (= (cgrc_ ((OPR cgrg_) cgrx_ cgry_)) (* (cgrc_ cgrx_) (cgrc_ cgry_)))))))
        (IS-CONTINUOUS (METRIC-GROUP-MS cgrg_) CC-MS cgrc_))))

(def-functoid 'CONTINUOUS-CHARACTERS '(cgrg_)
  '(SEP cgrc_ (FUN (PTS (METRIC-GROUP-MS cgrg_)) UNIT-CIRCLE) (IS-CONTINUOUS-CHARACTER cgrg_ cgrc_)))

(notation! 'IS-CONTINUOUS-CHARACTER 'kind 'predicate 'arity 2 'english "$2 is a continuous character of $1")
(notation! 'CONTINUOUS-CHARACTERS 'kind 'functoid 'arity 1 'english "the continuous characters of $1")
