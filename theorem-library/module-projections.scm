;;; module-projections -- the laws of modules and submodules, and the membership laws of SPAN and LASTCOEFF-SET.
;;;
;;; PROVEN 2026-12-16 (FACTS-107).  Each was installed with add-axiom! under a hand-written
;;; `definitional' mark, with no defining command and no proof behind it; the statements are unchanged.
;;; Each is a part of a definition, read off by the commands of law-projection.scm.

(law! 'module-scalar-ring
  '(FORALL m (IMPLIES (IS-MODULE m) (IS-RING (SCAL m))))
  (lambda () (law-project! '((is-module (IS-MODULE m))) '())))
(view--transport! 'module-scalar-ring 0)          ; its copy for every view declared so far

(law! 'module-scalar-zero-in
  '(FORALL m (IMPLIES (IS-MODULE m) (IN (ZERO (SCAL m)) (CARR (SCAL m)))))
  (lambda () (fact 'module-scalar-ring 'm) (fact 'ring-zero-in '(SCAL m)) (ass)))
(view--transport! 'module-scalar-zero-in 0)          ; its copy for every view declared so far

(law! 'module-vzero-in
  '(FORALL m (IMPLIES (IS-MODULE m) (IN (VZERO m) (VEC m))))
  (lambda () (law-project! '((is-module (IS-MODULE m))) '())))
(view--transport! 'module-vzero-in 0)          ; its copy for every view declared so far

(law! 'module-act-type
  '(FORALL m (IMPLIES (IS-MODULE m)
       (FORALL r_ (IMPLIES (IN r_ (CARR (SCAL m)))
         (FORALL x_ (IMPLIES (IN x_ (VEC m))
           (IN ((ACT m) r_ x_) (VEC m))))))))
  (lambda () (law-typed! '((is-module (IS-MODULE m))) '(ACT m) '(r_ x_) '((CARR (SCAL m)) (VEC m)) '(VEC m))))
(view--transport! 'module-act-type 0)          ; its copy for every view declared so far

(law! 'module-vadd-type
  '(FORALL m (IMPLIES (IS-MODULE m)
       (FORALL x_ (IMPLIES (IN x_ (VEC m))
         (FORALL y_ (IMPLIES (IN y_ (VEC m))
           (IN ((VADD m) x_ y_) (VEC m))))))))
  (lambda () (law-typed! '((is-module (IS-MODULE m))) '(VADD m) '(x_ y_) '((VEC m) (VEC m)) '(VEC m))))
(view--transport! 'module-vadd-type 0)          ; its copy for every view declared so far

(law! 'module-vneg-type
  '(FORALL m (IMPLIES (IS-MODULE m)
       (FORALL x_ (IMPLIES (IN x_ (VEC m))
         (IN ((VNEG m) x_) (VEC m))))))
  (lambda () (law-typed! '((is-module (IS-MODULE m))) '(VNEG m) '(x_) '((VEC m)) '(VEC m))))
(view--transport! 'module-vneg-type 0)          ; its copy for every view declared so far

(law! 'module-act-distrib-vec
  '(FORALL m (IMPLIES (IS-MODULE m)
       (FORALL r_ (IMPLIES (IN r_ (CARR (SCAL m)))
         (FORALL x_ (IMPLIES (IN x_ (VEC m))
           (FORALL y_ (IMPLIES (IN y_ (VEC m))
             (= ((ACT m) r_ ((VADD m) x_ y_))
                ((VADD m) ((ACT m) r_ x_) ((ACT m) r_ y_)))))))))))
  (lambda () (law-project! '((is-module (IS-MODULE m))) '(r_ x_ y_))))
(view--transport! 'module-act-distrib-vec 0)          ; its copy for every view declared so far

(law! 'module-act-distrib-scalar
  '(FORALL m (IMPLIES (IS-MODULE m)
       (FORALL r_ (IMPLIES (IN r_ (CARR (SCAL m)))
         (FORALL s_ (IMPLIES (IN s_ (CARR (SCAL m)))
           (FORALL x_ (IMPLIES (IN x_ (VEC m))
             (= ((ACT m) ((ADD (SCAL m)) r_ s_) x_)
                ((VADD m) ((ACT m) r_ x_) ((ACT m) s_ x_)))))))))))
  (lambda () (law-project! '((is-module (IS-MODULE m))) '(r_ s_ x_))))
(view--transport! 'module-act-distrib-scalar 0)          ; its copy for every view declared so far

(law! 'module-act-mul-compat
  '(FORALL m (IMPLIES (IS-MODULE m)
       (FORALL r_ (IMPLIES (IN r_ (CARR (SCAL m)))
         (FORALL s_ (IMPLIES (IN s_ (CARR (SCAL m)))
           (FORALL x_ (IMPLIES (IN x_ (VEC m))
             (= ((ACT m) ((MUL (SCAL m)) r_ s_) x_)
                ((ACT m) r_ ((ACT m) s_ x_)))))))))))
  (lambda () (law-project! '((is-module (IS-MODULE m))) '(r_ s_ x_))))
(view--transport! 'module-act-mul-compat 0)          ; its copy for every view declared so far

(law! 'module-act-unital
  '(FORALL m (IMPLIES (IS-MODULE m)
       (FORALL x_ (IMPLIES (IN x_ (VEC m))
         (= ((ACT m) (ONE (SCAL m)) x_) x_)))))
  (lambda () (law-project! '((is-module (IS-MODULE m))) '(x_))))
(view--transport! 'module-act-unital 0)          ; its copy for every view declared so far

(law! 'submodule-subset
  '(FORALL m (FORALL s (IMPLIES (IS-SUBMODULE m s) (SUBSET s (VEC m)))))
  (lambda () (law-project! '((is-submodule (IS-SUBMODULE m s))) '())))

(law! 'submodule-vzero-in
  '(FORALL m (FORALL s (IMPLIES (IS-SUBMODULE m s) (IN (VZERO m) s))))
  (lambda () (law-project! '((is-submodule (IS-SUBMODULE m s))) '())))

(law! 'submodule-vadd-closed
  '(FORALL m (FORALL s (IMPLIES (IS-SUBMODULE m s)
       (FORALL x_ (IMPLIES (IN x_ s)
         (FORALL y_ (IMPLIES (IN y_ s) (IN ((VADD m) x_ y_) s))))))))
  (lambda () (law-project! '((is-submodule (IS-SUBMODULE m s))) '(x_ y_))))

(law! 'submodule-vneg-closed
  '(FORALL m (FORALL s (IMPLIES (IS-SUBMODULE m s)
       (FORALL x_ (IMPLIES (IN x_ s) (IN ((VNEG m) x_) s))))))
  (lambda () (law-project! '((is-submodule (IS-SUBMODULE m s))) '(x_))))

(law! 'submodule-act-closed
  '(FORALL m (FORALL s (IMPLIES (IS-SUBMODULE m s)
       (FORALL r_ (IMPLIES (IN r_ (CARR (SCAL m)))
         (FORALL x_ (IMPLIES (IN x_ s) (IN ((ACT m) r_ x_) s))))))))
  (lambda () (law-project! '((is-submodule (IS-SUBMODULE m s))) '(r_ x_))))

(law! 'span-membership
  '(FORALL md (FORALL n (FORALL u (FORALL x_
       (IFF (IN x_ (SPAN md n u))
            (AND (IN x_ (VEC md))
                 (FORSOME c_ (AND (IN c_ (MAT 1 n (CARR (SCAL md))))
                                  (= x_ (LINCOMB md n c_ u))))))))))
  (lambda () (law-sep! 'SPAN)))

(law! 'lastcoeff-set-membership
  '(FORALL md (FORALL p (FORALL u (FORALL sm (FORALL r_
       (IFF (IN r_ (LASTCOEFF-SET md p u sm))
            (AND (IN r_ (CARR (SCAL md)))
                 (FORSOME c_ (AND (IN c_ (MAT 1 (succ p) (CARR (SCAL md))))
                             (AND (= (ENTRY c_ 1 (succ p)) r_)
                                  (IN (LINCOMB md (succ p) c_ u) sm)))))))))))
  (lambda () (law-sep! 'LASTCOEFF-SET)))

