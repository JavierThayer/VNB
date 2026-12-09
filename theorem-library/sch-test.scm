;;; sch-test.scm -- C_0^infty(R^n) inside S(R^n) (FI 5.2), with the locality of the partial derivative cited
;;; from GF-1's gf1-partial-local (scratchpad/ft/gf1/gf1-loc.scm).
;;; Agent SCH-1, wave FT3 (2026-12-07).  DESTINATION: theorem-library/sch-test.scm.
;;; Library: compact-groups (sch-basic and gf1-loc are compact-groups).  Load window: after theorem-library/sch-basic and theorem-library/gf1-loc (GF-1).
;;; Nothing is asserted.
(define (sch-qed! name) (qed name) (topic! name 'analysis))
(define sch-V '(FUN (INTERVAL 1 n) RR))
(sp (make-wff (list 'FORALL 'n (list 'FORALL 'f
      (list 'IMPLIES '(IN n NN) (list 'IMPLIES (list 'IN 'f (list 'TEST-FNS 'n sch-V)) '(IN f (SCHWARTZ n))))))))
(dk-peel!)
(fact 'gf1-partial-local)
(dk-cite! 'test-fns-in-schwartz-of-partial-local 'n 'f)
(if (not (sequent-node-grounded? (proof-state-focus *ps*))) (ass))
(sch-qed! 'test-fns-in-schwartz)

;;; S(R^n) is closed under multiplication by test functions (FI 5.2): phi in C_0^infty, f in S => phi f in S
(sp (make-wff (dk-foralls '(n phi f h)
  (dk-curry (list '(IN n NN) (list 'IN 'phi (list 'TEST-FNS 'n sch-V)) '(IN f (SCHWARTZ n)) (list 'IN 'h (list 'FUN sch-V 'CC))
                  (list 'FORALL 'schy_ (list 'IMPLIES (list 'IN 'schy_ sch-V) '(= (h schy_) (* (phi schy_) (f schy_))))))
            '(IN h (SCHWARTZ n))))))
(dk-peel!)
(dk-cite! 'test-fns-in-schwartz 'n 'phi)
(dk-split-all! (list (dk-cite! 'schwartz-mul 'n 'phi 'f 'h)))
(if (not (sequent-node-grounded? (proof-state-focus *ps*))) (ass))
(sch-qed! 'schwartz-mul-test-fn)
