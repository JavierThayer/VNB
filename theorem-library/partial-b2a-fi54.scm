;;; partial-b2a-fi54.scm -- fourier-integrals Corollary 5.4 (PARTIAL-B2a, 2026-12-12).
;;; All PROVEN modulo 0.
;;;
;;; The notes (fourier-integrals, s.5.1, Corollary 5.4): a linear functional f on a space with a
;;; separating family of seminorms {p_i : i in I} is continuous iff |f| <= C max of finitely many
;;; p_i.  The specialisation of Proposition 5.3 (sn-cont-iff-bound-cc, tvs-sub-bound.scm: CC
;;; scalars, ARBITRARY index sets) to the target CC with its one seminorm |.| (CC-SN-MODULE,
;;; CC-SN-PF, CC-SN-TOP; ba-optop-vocab.scm):
;;;
;;;   sn-functional-cont-iff-bound -- f : m -> CC linear is continuous for the seminorm topology iff
;;;     there are a finite F subset I and C > 0 with |f(x)| <= C t whenever p_i(x) <= t for all i
;;;     in F (t >= 0): |f| <= C max_{i in F} p_i, written without forming the maximum, as 5.3 is.
;;;
;;; Helper prefix: pb2f-.  LOAD WINDOW: after theorem-library/tvs-sub-bound (sn-cont-iff-bound-cc)
;;; and theorem-library/ba-optop (cc-sn-family); i.e. right after tvs-sub-bound.
;;; Library: operator-algebras (CC-SN-MODULE is operator-algebras vocabulary).

(define (pb2f-done?) (sequent-node-grounded? (proof-state-focus *ps*)))
(define (pb2f-ass!) (if (not (pb2f-done?)) (dk-ass!)))
(define (pb2f-qed! name)
  (if (not (proof-done? *ps*))
      (begin
        (display "\n*** partial-b2a-fi54: ") (display name) (display " did NOT close.  Open goals:\n")
        (for-each (lambda (l) (display "   GOAL: ") (display (expression->string (dk-goal-of l))) (newline))
                  (dk-open-leaves))))
  (qed name)
  (topic! name 'analysis))

(define (pb2f-body ff cb val)            ; for all x, t >= 0: (p_i(x) <= t on ff) => VAL(x) <= cb t
  (list 'FORALL 'sbx_ (list 'IMPLIES '(IN sbx_ (VEC m1))
    (list 'FORALL 'sbt_ (list 'IMPLIES '(IN sbt_ RR) (list 'IMPLIES '(<= 0 sbt_)
      (list 'IMPLIES (list 'FORALL 'sbi_ (list 'IMPLIES (list 'IN 'sbi_ ff) '(<= ((pf1 sbi_) sbx_) sbt_)))
        (list '<= (val 'sbx_) (list '* cb 'sbt_)))))))))
(define (pb2f-exists val)
  (list 'FORSOME 'sbf_ (list 'AND '(IN sbf_ SET) (list 'AND '(IN (CARD sbf_) NN) (list 'AND '(SUBSET sbf_ ix1)
    (list 'FORSOME 'sbc_ (list 'AND '(IN sbc_ RR) (list 'AND '(POS-RR sbc_) (pb2f-body 'sbf_ 'sbc_ val)))))))))
(define (pb2f-mag x) (list 'magnitude (list 'fnl_ x)))
(define pb2f-lam '(VNB-LAMBDA otk_ (PAIR 0 0) (VNB-LAMBDA otz_ CC (magnitude otz_))))
(define (pb2f-pf0 x) (list (list pb2f-lam 0) (list 'fnl_ x)))
(define pb2f-EXB (pb2f-exists pb2f-mag))
(define pb2f-top2 '(SEMINORM-TOP CC-SN-MODULE (PAIR 0 0) CC-SN-PF))

(sp (make-wff (list 'FORALL 'm1 (list 'FORALL 'ix1 (list 'FORALL 'pf1 (list 'FORALL 'fnl_
  (list 'IMPLIES '(IS-SEMINORM-FAMILY-ON CC-NORMED-FIELD m1 ix1 pf1)
    (list 'IMPLIES '(IS-LINEAR-MAP m1 CC-SN-MODULE fnl_)
      (list 'IFF '(IS-HOM-TOP-SPACE (SEMINORM-TOP m1 ix1 pf1) CC-SN-TOP fnl_) pb2f-EXB)))))))))
(dk-peel!)
(dk-cite! 'nn-zero-in)
(dk-cite! 'membership-implies-sethood 0 'NN)
(dk-cite! 'pair-self-member 0)
(dk-cite! 'cc-sn-module-vec)
(dk-cite! 'cc-scalar-ring-carr)
(let ((lm (dk-pick (lambda (f) (dk-head-is? f 'IS-LINEAR-MAP)) "linearity")))
  (dk-have! '(IN fnl_ (FUN (VEC m1) (VEC CC-SN-MODULE)))
    (lambda () (mac-h 'IS-LINEAR-MAP lm) (dk-split-all!) (pb2f-ass!))))
(dk-have! '(IN fnl_ (FUN (VEC m1) CC))
  (lambda () (dk-rewrite-h! (dk-rewrite-h! '(IN fnl_ (FUN (VEC m1) (VEC CC-SN-MODULE)))
                                           '(VEC CC-SN-MODULE) '(CARR (NORMED-FIELD-AS-COMMUTATIVE-RING CC-NORMED-FIELD)))
                             '(CARR (NORMED-FIELD-AS-COMMUTATIVE-RING CC-NORMED-FIELD)) 'CC)
             (pb2f-ass!)))
(define pb2f-pfdef (dk-cite! 'cc-sn-pf-def))
(dk-rewrite-h! (dk-cite! 'cc-sn-family) 'CC-SN-PF pb2f-lam)
;;; the one seminorm of CC at a value of f:  (CC-SN-PF 0)(f x) = |f x|
(define (pb2f-val! x)
  (let ((e (list '= (pb2f-pf0 x) (pb2f-mag x))))
    (if (not (dk-asm? e))
        (begin
          (dk-cite! 'fun-apply-type-c 'fnl_ '(VEC m1) 'CC x)
          (dk-cite! 'cc-magnitude-closed (list 'fnl_ x))
          (dk-have! e (lambda () (dk-lam-b!) (if (not (pb2f-done?)) (rfl))))))
    e))
(let* ((iff1 (dk-cite! 'sn-cont-iff-bound-cc 'm1 'ix1 'pf1 'CC-SN-MODULE '(PAIR 0 0) pb2f-lam 'fnl_))
       (allb (caddr iff1))
       (l1 (list 'IMPLIES allb pb2f-EXB))
       (l2 (list 'IMPLIES pb2f-EXB allb)))
  ;; ALLB => EXB: the bound at the one index 0
  (dk-have! l1
    (lambda ()
      (let* ((h (dk-landed-1 (lambda () (di))))
             (ex (dk-apply! h 0))
             (ff (dk-skolem! ex #t))
             (cb (dk-skolem! (dk-pick (lambda (f) (and (dk-head-is? f 'FORSOME) (dk-contains? f ff))) "constant") #t))
             (body (dk-pick (lambda (f) (and (dk-head-is? f 'FORALL) (dk-contains? f cb))) "the bound")))
        (ew ff)
        (dk-conj-close!
          (lambda ()
            (cond ((pb2f-done?) #t)
                  ((dk-asm? (dk-goal)) (pb2f-ass!))
                  (#t
                   (ew cb)
                   (dk-conj-close!
                     (lambda ()
                       (cond ((pb2f-done?) #t)
                             ((dk-asm? (dk-goal)) (pb2f-ass!))
                             (#t
                              (let* ((ld (dk-peel!))
                                     (x (cadr (car (filter (lambda (f) (and (dk-head-is? f 'IN) (equal? (caddr f) '(VEC m1)))) ld))))
                                     (t (cadr (car (filter (lambda (f) (and (dk-head-is? f 'IN) (eq? (caddr f) 'RR))) ld)))))
                                (dk-apply! body x t)
                                (pb2f-val! x)
                                (subst (list '= (pb2f-mag x) (pb2f-pf0 x)))
                                (pb2f-ass!)))))))))))))
  ;; EXB => ALLB: the one index is 0
  (dk-have! l2
    (lambda ()
      (let* ((h (dk-landed-1 (lambda () (di))))
             (ff (dk-skolem! h #t))
             (cb (dk-skolem! (dk-pick (lambda (f) (and (dk-head-is? f 'FORSOME) (dk-contains? f ff))) "constant") #t))
             (body (dk-pick (lambda (f) (and (dk-head-is? f 'FORALL) (dk-contains? f cb))) "the bound"))
             (j (cadr (car (filter (lambda (f) (dk-head-is? f 'IN)) (dk-peel!))))))
        (dk-cite! 'pair-self-eq 0 j)
        (subst (list '= j 0))
        (ew ff)
        (dk-conj-close!
          (lambda ()
            (cond ((pb2f-done?) #t)
                  ((dk-asm? (dk-goal)) (pb2f-ass!))
                  (#t
                   (ew cb)
                   (dk-conj-close!
                     (lambda ()
                       (cond ((pb2f-done?) #t)
                             ((dk-asm? (dk-goal)) (pb2f-ass!))
                             (#t
                              (let* ((ld (dk-peel!))
                                     (x (cadr (car (filter (lambda (f) (and (dk-head-is? f 'IN) (equal? (caddr f) '(VEC m1)))) ld))))
                                     (t (cadr (car (filter (lambda (f) (and (dk-head-is? f 'IN) (eq? (caddr f) 'RR))) ld)))))
                                (dk-apply! body x t)
                                (subst (pb2f-val! x))
                                (pb2f-ass!)))))))))))))
  (let ((tdef (dk-cite! 'cc-sn-top-def)))
    (subst tdef)
    (subst pb2f-pfdef)
    (dk-only! iff1 (dk-ctx-form l1) (dk-ctx-form l2))
    (prop)))
(pb2f-qed! 'sn-functional-cont-iff-bound)
