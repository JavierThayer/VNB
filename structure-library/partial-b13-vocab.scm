;;; partial-b13-vocab.scm -- spaces whose topology is given by a set of pseudometrics
;;; (construction-of-measures, Appendix A, section 5, and Lemma 10.14).
;;;   IS-PSEUDOMETRIC-FAMILY(fam, x)           fam is a set of pseudometrics on x that separates the points of x
;;;   IS-PSEUDOMETRIC-FAMILY-OPEN(fam, x, w)   w subset x contains with each point u a set {v : d(u, v) < r for d in F},
;;;                                            F a finite subset of fam and r > 0
;;;   PSEUDOMETRIC-FAMILY-TOP(fam, x)          x with the topology of these sets, (427)-(429)
;;;   IS-PSEUDOMETRIC-CAUCHY-NET(fam, s, y)    the net y on the directed set s is Cauchy for every pseudometric in fam
;;;   IS-COMPLETE-PSEUDOMETRIC-FAMILY(fam, x)  every Cauchy net in x converges in x
;;; Binders pmf*_, used by no other file.  IS-CAUCHY-NET (nets.scm) is the notion of a topological vector space;
;;; IS-COUNTABLE-PSEUDOMETRIC-FAMILY (pseudometric.scm) is a sequence of pseudometric spaces.
;;; Loads after structure-library/nets.
(def-predicate 'IS-PSEUDOMETRIC-FAMILY '(fam x)
  '(AND (IN x SET) (AND (IN fam SET) (AND (SUBSET fam (FUN (CARTESIAN x x) RR))
   (AND (FORALL pmfd_ (IMPLIES (IN pmfd_ fam) (IS-PSEUDOMETRIC pmfd_ x)))
        (FORALL pmfu_ (IMPLIES (IN pmfu_ x) (FORALL pmfv_ (IMPLIES (IN pmfv_ x)
          (IMPLIES (FORALL pmfd_ (IMPLIES (IN pmfd_ fam) (= (pmfd_ pmfu_ pmfv_) 0))) (= pmfu_ pmfv_)))))))))))
(notation! 'IS-PSEUDOMETRIC-FAMILY 'kind 'predicate 'arity 2
           'english "$1 is a set of pseudometrics on $2 that separates its points")
(def-predicate 'IS-PSEUDOMETRIC-FAMILY-OPEN '(fam x w)
  '(AND (SUBSET w x) (FORALL pmfu_ (IMPLIES (IN pmfu_ w) (FORSOME pmfs_ (AND (IN pmfs_ (POWER fam)) (AND (IN (CARD pmfs_) NN)
     (FORSOME pmfr_ (AND (POS-RR pmfr_) (FORALL pmfv_ (IMPLIES (IN pmfv_ x)
       (IMPLIES (FORALL pmfd_ (IMPLIES (IN pmfd_ pmfs_) (< (pmfd_ pmfu_ pmfv_) pmfr_))) (IN pmfv_ w)))))))))))))
(notation! 'IS-PSEUDOMETRIC-FAMILY-OPEN 'kind 'predicate 'arity 3
           'english "$3 is open in $2 for the pseudometrics $1")
(def-functoid 'PSEUDOMETRIC-FAMILY-TOP '(fam x)
  '(LIST x (SEP pmfw_ (POWER x) (IS-PSEUDOMETRIC-FAMILY-OPEN fam x pmfw_))))
(notation! 'PSEUDOMETRIC-FAMILY-TOP 'kind 'functoid 'arity 2
           'english "the set $2 with the topology defined by the pseudometrics $1")
(def-predicate 'IS-PSEUDOMETRIC-CAUCHY-NET '(fam s y)
  '(FORALL pmfd_ (IMPLIES (IN pmfd_ fam) (FORALL pmfr_ (IMPLIES (POS-RR pmfr_) (FORSOME pmfk_ (AND (IN pmfk_ (PTS s))
     (FORALL pmfi_ (IMPLIES (IN pmfi_ (PTS s)) (IMPLIES (IN (LIST pmfk_ pmfi_) (DLEQ s))
       (FORALL pmfj_ (IMPLIES (IN pmfj_ (PTS s)) (IMPLIES (IN (LIST pmfk_ pmfj_) (DLEQ s))
         (< (pmfd_ (y pmfi_) (y pmfj_)) pmfr_))))))))))))))
(notation! 'IS-PSEUDOMETRIC-CAUCHY-NET 'kind 'predicate 'arity 3
           'english "the net $3 on $2 is Cauchy for the pseudometrics $1")
(def-predicate 'IS-COMPLETE-PSEUDOMETRIC-FAMILY '(fam x)
  '(AND (IS-PSEUDOMETRIC-FAMILY fam x)
     (FORALL pmfs_ (IMPLIES (IS-DIRECTED-SET pmfs_) (FORALL pmfy_ (IMPLIES (IN pmfy_ (FUN (PTS pmfs_) x))
       (IMPLIES (IS-PSEUDOMETRIC-CAUCHY-NET fam pmfs_ pmfy_)
         (FORSOME pmfa_ (AND (IN pmfa_ x) (NET-CONVERGES-TO (PSEUDOMETRIC-FAMILY-TOP fam x) pmfs_ pmfy_ pmfa_))))))))))
(notation! 'IS-COMPLETE-PSEUDOMETRIC-FAMILY 'kind 'predicate 'arity 2
           'english "the set $2 is complete for the pseudometrics $1")
