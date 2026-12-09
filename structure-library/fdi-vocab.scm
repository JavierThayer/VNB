;;; fdi-vocab.scm -- DOMINATED RIGHT DIFFERENTIABILITY (FourierIntegrals Def 4.1).  DEFINITIONS ONLY.
;;; Agent FT-DIFFINT (wave FT2, plan row 5 of scratchpad/triage/FOURIER-MAP-REPORT.md; a new definition,
;;; the user's to confirm).  DESTINATION: structure-library/fdi-vocab.scm.  Library: measure.
;;; Load window: after structure-library/real-integral (IS-INTEGRABLE, RINTEGRAL, IS-NULL-SET) and the
;;; one-sided derivative vocabulary (HAS-RIGHT-DERIV-AT), IS-INTERVAL and IS-CONTINUOUS-ON; before
;;; theorem-library/fdi-diffint.  Nothing is cited.
;;;
;;;   IS-DOMINATED-RDIFF(omega, ca, mu, iv, f, p)
;;;       f : omega x iv -> RR (curried: f(x)(theta)), iv an interval, is dominated right differentiable
;;;       with right derivative p (curried the same way):
;;;       (1) for theta in iv, x |-> f(x)(theta) is integrable;
;;;       (2) for almost every x and every t in iv that is not the right end of iv, theta |-> f(x)(theta)
;;;           has right derivative p(x)(t) at t;
;;;       (3) there is an integrable g with |p(x)(t)| <= g(x) for all t in iv and almost all x.
;;;       Two guards the notes leave implicit, both needed for FI Thm 4.2 to hold:
;;;       (G1) for almost every x, theta |-> f(x)(theta) is continuous on iv (without it Thm 4.2 is false:
;;;            the report gives the counterexample);
;;;       (G2) for theta in iv, x |-> p(x)(theta) is real measurable (on a measure space that is not
;;;            complete, an a.e. limit of measurable functions need not be measurable).
;;;       "almost every x" in (2), (3), (G1) is one null set for all t (the notes' order of quantifiers
;;;       in (3)).  The right derivative is a parameter p rather than a function built from f, because it
;;;       is determined only off a null set.
;;;
;;; BINDERS: fdrt_ (the parameter), fdrx_ (the point of omega), fdrs_ (a point of iv to the right),
;;;          fdrn_ (the null set), fdrg_ (the dominating function).

(def-predicate 'IS-DOMINATED-RDIFF '(omega ca mu iv f p)
  '(AND (IS-MEASURE omega ca mu)
   (AND (IS-INTERVAL iv)
   (AND (IN f (FUN omega (FUN iv RR)))
   (AND (IN p (FUN omega (FUN iv RR)))
   (AND (FORALL fdrt_ (IMPLIES (IN fdrt_ iv)
          (IS-INTEGRABLE omega ca mu (VNB-LAMBDA fdrx_ omega ((f fdrx_) fdrt_)))))
   (AND (FORALL fdrt_ (IMPLIES (IN fdrt_ iv)
          (IS-REAL-MEASURABLE-FN omega ca (VNB-LAMBDA fdrx_ omega ((p fdrx_) fdrt_)))))
        (FORSOME fdrn_ (AND (IS-NULL-SET omega ca mu fdrn_)
          (FORSOME fdrg_ (AND (IS-INTEGRABLE omega ca mu fdrg_)
            (FORALL fdrx_ (IMPLIES (IN fdrx_ omega) (IMPLIES (NOT (IN fdrx_ fdrn_))
              (AND (IS-CONTINUOUS-ON (f fdrx_) iv)
                   (FORALL fdrt_ (IMPLIES (IN fdrt_ iv)
                     (AND (<= (ABS ((p fdrx_) fdrt_)) (fdrg_ fdrx_))
                          (IMPLIES (FORSOME fdrs_ (AND (IN fdrs_ iv) (< fdrt_ fdrs_)))
                                   (HAS-RIGHT-DERIV-AT (f fdrx_) fdrt_ ((p fdrx_) fdrt_)))))))))))))))))))))
(notation! 'IS-DOMINATED-RDIFF 'kind 'predicate 'arity 6
           'english "$5 is dominated right differentiable on $4 with right derivative $6, with respect to $3")
