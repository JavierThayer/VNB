;;; qgrp-bridge.scm -- THE QUOTIENT GROUP OF AN ABELIAN GROUP IS QUOTIENT-AG (agent QGRP, 2026-12-10).
;;; G abelian, H a subgroup: QUOTIENT-GROUP(G, H) (qgrp-vocab, the left-coset setoid) and QUOTIENT-AG(G, H) (qag-vocab,
;;; the quotient ZZ-module read as an abelian group) are EQUAL as tuples.  QUOTIENT-AG is kept (a declared alternative).
;;; Helper prefix qgb-.  Destination theorem-library/qgrp-bridge.scm.  Library: linear-algebra (QUOTIENT-AG,
;;; AG-ZZ-MODULE and QUOTIENT-MODULE are linear-algebra vocabulary).
;;; LOAD WINDOW.  lo: qgrp-laws (normal-coset-setoids-equal, abelian-subgroup-normal, quotient-group-is-group, ...),
;;; qag-laws (agm-vec, agm-vadd, agm-vneg, agm-vzero, ag-zz-module-is-module, ag-subgroup-submodule),
;;; la-z3-quotient (qmod-ro-*, quotient-module-is-module).  hi: none.

(define (qgb-done! name)
  (if (not (proof-done? *ps*))
      (begin
        (display "\n*** qgrp-bridge: ") (display name) (display " did NOT close.\n")
        (for-each (lambda (l)
                    (display ";;   leaf: ") (display (expression->string (dk-goal-of l))) (newline)
                    (for-each (lambda (a) (display ";;      asm: ") (display (expression->string a)) (newline))
                              (dk-asms-of l)))
                  (dk-open-leaves))))
  (qed name)
  (topic! name 'algebra))
(define (qgb-or-asm f thunk) (if (not (dk-asm? f)) (thunk)))
(define QGB-M '(AG-ZZ-MODULE g))
(define QGB-QS '(QMOD-SETOID (AG-ZZ-MODULE g) h))
(define QGB-QM '(QUOTIENT-MODULE (AG-ZZ-MODULE g) h))
(define QGB-LS '(LEFT-COSET-SETOID g h))
(define QGB-RS '(RIGHT-COSET-SETOID g h))
(define (qgb-agh body) `(FORALL g (IMPLIES (IS-ABELIAN-GROUP g) (FORALL h (IMPLIES (IS-SUBGROUP g h) ,body)))))
;;; the four read-offs of AG-ZZ-MODULE(g) as rewrites of the goal
(define (qgb-agm-subst!)
  (for-each (lambda (thm acc val)
              (let ((e (dk-cite! thm 'g)))
                (if (dk--occurs? (list acc QGB-M) (dk-goal)) (subst e))))
            '(agm-vec agm-vadd agm-vneg agm-vzero) '(VEC VADD VNEG VZERO) '((CARR g) (OPR g) (INV g) (IDEN g))))
(define (qgb-setup!)
  (qgb-or-asm '(IS-GROUP g) (lambda () (dk-cite! 'abelian-group-is-group 'g)))
  (qgb-or-asm '(IS-NORMAL-SUBGROUP g h) (lambda () (dk-cite! 'abelian-subgroup-normal 'g 'h)))
  (qgb-or-asm (list 'IS-MODULE QGB-M) (lambda () (dk-cite! 'ag-zz-module-is-module 'g)))
  (qgb-or-asm (list 'IS-SUBMODULE QGB-M 'h) (lambda () (dk-cite! 'ag-subgroup-submodule 'g 'h))))

;;; the congruence of the quotient module is the right coset relation
(sp (make-wff '(FORALL g (IMPLIES (IS-ABELIAN-GROUP g) (FORALL h
  (== (QMOD-SETOID (AG-ZZ-MODULE g) h) (RIGHT-COSET-SETOID g h)))))))
(dk-peel!)
(mac 'QMOD-SETOID)
(mac 'QMOD-REL)
(qgb-agm-subst!)
(mac 'RIGHT-COSET-SETOID)
(qrfl)
(qgb-done! 'qmod-setoid-right-coset-setoid-q)

(sp (make-wff (qgb-agh (list '= QGB-QS QGB-RS))))
(dk-peel!)
(qgb-setup!)
(dk-cite! 'right-coset-setoid-is-setoid 'g 'h)
(subst (dk-cite! 'qmod-setoid-right-coset-setoid-q 'g 'h))
(rfl)
(qgb-done! 'qmod-setoid-right-coset-setoid)
(gloss! 'qmod-setoid-right-coset-setoid "For an abelian group G and a subgroup H, the congruence modulo H of G read as a Z-module is the right coset relation a b^-1 in H.")

;;; QUOTIENT-AG(g, h) == QUOTIENT-GROUP(g, h): unfold both, and the components agree literally (up to binder names)
(sp (make-wff (qgb-agh '(== (QUOTIENT-AG g h) (QUOTIENT-GROUP g h)))))
(dk-peel!)
(qgb-setup!)
(dk-cite! 'normal-coset-setoids-equal 'g 'h)
(dk-cite! 'qmod-setoid-right-coset-setoid 'g 'h)
(mac 'QUOTIENT-AG)
(mac 'module-vector-ag)
(for-each (lambda (n) (subst (dk-cite! n QGB-M 'h))) '(qmod-ro-vec qmod-ro-vadd qmod-ro-vzero qmod-ro-vneg))
(mac 'QMOD-VADD)
(mac 'QMOD-VNEG)
(subst (list '= QGB-QS QGB-RS))
(subst (list '= QGB-RS QGB-LS))
(qgb-agm-subst!)
(mac 'QUOTIENT-GROUP)
(qrfl)
(qgb-done! 'quotient-ag-quotient-group-q)

;;; THE BRIDGE: G/H as a quotient group is G/H as the abelian quotient
(sp (make-wff (qgb-agh '(= (QUOTIENT-GROUP g h) (QUOTIENT-AG g h)))))
(dk-peel!)
(qgb-setup!)
(dk-cite! 'quotient-group-is-group 'g 'h)
(subst (dk-cite! 'quotient-ag-quotient-group-q 'g 'h))
(rfl)
(qgb-done! 'quotient-group-eq-quotient-ag)
(gloss! 'quotient-group-eq-quotient-ag "For an abelian group G and a subgroup H, the quotient group G/H (classes of the left coset relation, operations descended) is the same tuple as the abelian quotient QUOTIENT-AG(G, H) (the quotient Z-module read as an abelian group).")
