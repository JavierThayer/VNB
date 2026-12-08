;;; ccm-spec.scm -- CC-MULT (wave FT1, 2026-12-06): the spectrum of a self-adjoint graph is real
;;; (th-main s. 5.6, Def 5.35, with the resolvent of s. 5.5).  Agent CC-MULT.
;;; DESTINATION: theorem-library/ccm-spec.scm.  Library: operator-algebras.
;;; Load window: after theorem-library/bsa-bridge (self-adjoint-borel-calculus-exists, resolvent-on-line-bmeas)
;;; and theorem-library/ccm-graph (ccm-graph-resolvent-iff, ccm-graph-spectrum-iff); nothing cites it.
;;;
;;; For l with Im l /= 0 the resolvent is Pi(r_l), r_l(t) = 1/(t - l), Pi the Borel calculus of T
;;; (self-adjoint-borel-calculus-exists, BORELSA): it is bounded, (T - l) Pi(r_l) = I and Pi(r_l) (T - l) = I on
;;; dom T, which is the definition of l in GRAPH-RESOLVENT-SET.
;;;
;;; Helper prefix ccs-.

(define (ccs-iff->! iff)
  (if (not (dk-asm? (caddr iff)))
      (begin (ai iff) (detach! (list 'IMPLIES (cadr iff) (caddr iff)))))
  (caddr iff))
(define (ccs-iff<-! iff)
  (if (not (dk-asm? (cadr iff)))
      (begin (ai iff) (detach! (list 'IMPLIES (caddr iff) (cadr iff)))))
  (cadr iff))
(define (ccs-close! tag)
  (if (and *ps* (not (proof-done? *ps*)) (not (dk-ass!)))
      (begin
        (display "\n--- CCS MISS ") (display tag) (display " GOAL: ") (display (expression->string (dk-goal))) (newline)
        (for-each (lambda (a) (display "      asm: ") (display (expression->string a)) (newline))
                  (list-head (dk-asms) (min 30 (length (dk-asms)))))
        (flush-output))))
(define (ccs-qed! name)
  (if (not (proof-done? *ps*))
      (begin
        (display "\n*** CCS: ") (display name) (display " did NOT close.  Open leaves:\n")
        (for-each (lambda (l) (display "  ") (display (expression->string (dk-goal-of l))) (newline))
                  (dk-open-leaves))))
  (qed name))

(define ccs-HYPS
  (list '(IS-HILBERT-SPACE v) '(SUBSET gg (CARTESIAN (VEC v) (VEC v))) '(IS-SELF-ADJOINT-GRAPH v gg)
        '(IS-FUNCTIONAL-GRAPH v gg) '(FORSOME bnx_ (AND (IN bnx_ (VEC v)) (NOT (= bnx_ (VZERO v)))))))

(sp (make-wff (forall-guarded '(v gg l_)
  (append ccs-HYPS (list '(IN l_ CC) '(NOT (= (IMAG-PART l_) 0))))
  '(IN l_ (GRAPH-RESOLVENT-SET v gg)))))
(dk-peel!)
(let* ((ex (dk-cite! 'self-adjoint-borel-calculus-exists 'v 'gg))
       (p (dk-skolem! ex #t))
       (rl '(VNB-LAMBDA bst_ RR (recip (- bst_ l_))))
       (s (list p rl))
       (ul (car (filter (lambda (q) (and (dk-head-is? q 'FORALL) (dk-contains? q 'bsl_) (dk-contains? q p))) (dk-asms))))
       (both (dk-apply! ul 'l_))
       (rs (dk-split! both))
       (r2 (cadr both)) (r1 (caddr both)))
  (dk-cite! 'spectral-hom-fun 'RR '(BOREL-SETS RR-MS) 'v p)
  (dk-cite! 'resolvent-on-line-bmeas 'l_)
  (dk-cite! 'fun-apply-type-c p '(BMEAS RR (BOREL-SETS RR-MS)) '(BOUNDED-OPS v v) rl)
  (let ((iff (dk-cite! 'ccm-graph-resolvent-iff 'v 'gg 'l_)))
    (dk-have! (caddr iff)
      (lambda ()
        (dk-conj-close!
          (lambda ()
            (if (dk-head-is? (dk-goal) 'FORSOME)
                (begin
                  (ew s)
                  (dk-conj-close!
                    (lambda ()
                      (let ((g (dk-goal)))
                        (cond ((dk-ass!) #t)
                              ((and (dk-head-is? g 'FORALL) (dk-contains? g '(NTH 1 cqmq_)))
                               (let* ((lk (dk-peel!))
                                      (q (cadr (car (filter (lambda (h) (dk-head-is? h 'IN)) lk))))
                                      (q1 (list 'NTH 1 q)) (q2 (list 'NTH 2 q)))
                                 (dk-cite! 'subset-mem-fwd 'gg '(CARTESIAN (VEC v) (VEC v)) q)
                                 (dk-split! (dk-cite! 'cartesian-nth q '(VEC v) '(VEC v)))
                                 (dk-cite! 'cartesian-pair-eq q '(VEC v) '(VEC v))
                                 (dk-have! (list 'IN (list 'LIST q1 q2) 'gg)
                                   (lambda () (subst (list '= (list 'LIST q1 q2) q)) (dk-ass!)))
                                 (dk-apply! r2 q1 q2)
                                 (ccs-close! 'r2)))
                              (#t (ccs-close! 'r1)))))))
                (ccs-close! 'cc))))))
    (ccs-iff<-! iff)
    (ccs-close! 'res-end)))
(ccs-qed! 'ccm-self-adjoint-resolvent-nonreal)

;;; the spectrum of a self-adjoint operator is real
(sp (make-wff (forall-guarded '(v gg l_)
  (append ccs-HYPS (list '(IN l_ (GRAPH-SPECTRUM v gg))))
  '(= (IMAG-PART l_) 0))))
(dk-peel!)
(dk-split! (ccs-iff->! (dk-cite! 'ccm-graph-spectrum-iff 'v 'gg 'l_)))
(use-em '(= (IMAG-PART l_) 0)
  (lambda () (dk-ass!))
  (lambda ()
    (dk-cite! 'ccm-self-adjoint-resolvent-nonreal 'v 'gg 'l_)
    (ai '(NOT (IN l_ (GRAPH-RESOLVENT-SET v gg))))))
(ccs-qed! 'ccm-self-adjoint-spectrum-real)
