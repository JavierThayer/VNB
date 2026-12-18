;;; measure-class-laws -- the members of SIGMA-GENERATED and CARATHEODORY-SETS.
;;;
;;; PROVEN 2026-12-16 (FACTS-107).  Each was installed with add-axiom! under a hand-written
;;; `definitional' mark, with no defining command and no proof behind it; the statements are unchanged.
;;; Each is a part of a definition, read off by the commands of law-projection.scm.

(law! 'sigma-generated-membership
  '(FORALL omega (FORALL cE (FORALL a_
       (IFF (IN a_ (SIGMA-GENERATED omega cE))
            (AND (IN a_ (POWER omega))
                 (FORALL cB_
                   (IMPLIES (AND (IN cB_ (POWER (POWER omega)))
                                 (AND (IS-SIGMA-ALGEBRA omega cB_) (SUBSET cE cB_)))
                            (IN a_ cB_))))))))
  (lambda () (law-sep! 'SIGMA-GENERATED)))

(law! 'caratheodory-sets-membership
  '(FORALL omega (FORALL mu (FORALL es_
       (IFF (IN es_ (CARATHEODORY-SETS omega mu))
            (AND (IN es_ (POWER omega))
                 (IS-CARATHEODORY-MEASURABLE omega mu es_))))))
  (lambda () (law-sep! 'CARATHEODORY-SETS)))

