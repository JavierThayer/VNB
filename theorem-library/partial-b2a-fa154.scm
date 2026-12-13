;;; partial-b2a-fa154.scm -- functional-analysis Proposition 1.54 (PARTIAL-B2a, 2026-12-12).
;;; All PROVEN modulo 0.
;;;
;;; The notes (functional-analysis, Proposition 1.54): ||T|| = sup{||T eta|| : ||eta|| <= 1} is a norm
;;; on the space of bounded operators E -> F.  For complex normed spaces E, F the space is
;;; CNVS-BOUNDED-OPS(E, F) with sum CBOP-SUM, scalar multiple CBOP-SCALE and zero CBOP-ZERO, and the
;;; norm is CNVS-OPNORM (the least bound: cnvs-opnorm-spec).  The pieces are proven in the tree
;;; (cnvs-opnorm-* , cbop-*-bounded, cbop-normed-ag-is-normed-ag); this file states the proposition:
;;;
;;;   cnvs-opnorm-is-norm -- the operations stay in CNVS-BOUNDED-OPS(E, F), and CNVS-OPNORM is
;;;     real, nonnegative, zero exactly at the zero operator, absolutely homogeneous and
;;;     subadditive; and CBOP-NORMED-AG(E, F) (sum, negation, zero, CNVS-OPNORM) is a normed
;;;     abelian group.
;;;
;;; Helper prefix: pb2o-.  LOAD WINDOW: after theorem-library/cnvs-d (cnvs-opnorm-triangle,
;;; cbop-normed-ag-is-normed-ag).  Library: analysis (as cnvs-d).

(define (pb2o-done?) (sequent-node-grounded? (proof-state-focus *ps*)))
(define (pb2o-ass!) (if (not (pb2o-done?)) (dk-ass!)))
(define (pb2o-qed! name)
  (if (not (proof-done? *ps*))
      (begin
        (display "\n*** partial-b2a-fa154: ") (display name) (display " did NOT close.  Open goals:\n")
        (for-each (lambda (l) (display "   GOAL: ") (display (expression->string (dk-goal-of l))) (newline))
                  (dk-open-leaves))))
  (qed name)
  (topic! name 'analysis))
(define (pb2o-vars pl)                  ; the variables a peel typed, in order
  (map cadr (filter (lambda (f) (and (dk-head-is? f 'IN) (symbol? (cadr f)))) pl)))

(define pb2o-B '(CNVS-BOUNDED-OPS v w))
(define (pb2o-n t) (list 'CNVS-OPNORM 'v 'w t))

(define pb2o-c1
  (list 'FORALL 'opt_ (list 'IMPLIES (list 'IN 'opt_ pb2o-B)
    (list 'AND (list 'IN (pb2o-n 'opt_) 'RR)
      (list 'AND (list '<= 0 (pb2o-n 'opt_))
        (list 'IFF (list '= (pb2o-n 'opt_) 0) '(= opt_ (CBOP-ZERO v w))))))))
(define pb2o-c2
  (list 'FORALL 'opc_ (list 'IMPLIES '(IN opc_ CC)
    (list 'FORALL 'opt_ (list 'IMPLIES (list 'IN 'opt_ pb2o-B)
      (list 'AND (list 'IN '(CBOP-SCALE v w opc_ opt_) pb2o-B)
        (list '= (pb2o-n '(CBOP-SCALE v w opc_ opt_)) (list '* '(MAGNITUDE opc_) (pb2o-n 'opt_)))))))))
(define pb2o-c3
  (list 'FORALL 'ops_ (list 'IMPLIES (list 'IN 'ops_ pb2o-B)
    (list 'FORALL 'opt_ (list 'IMPLIES (list 'IN 'opt_ pb2o-B)
      (list 'AND (list 'IN '(CBOP-SUM v w ops_ opt_) pb2o-B)
        (list '<= (pb2o-n '(CBOP-SUM v w ops_ opt_)) (list '+ (pb2o-n 'ops_) (pb2o-n 'opt_)))))))))

(sp (make-wff (list 'FORALL 'v (list 'IMPLIES '(IS-COMPLEX-NORMED-VECTOR-SPACE v)
  (list 'FORALL 'w (list 'IMPLIES '(IS-COMPLEX-NORMED-VECTOR-SPACE w)
    (list 'AND (list 'IN '(CBOP-ZERO v w) pb2o-B)
      (list 'AND pb2o-c1 (list 'AND pb2o-c2 (list 'AND pb2o-c3 '(IS-NORMED-AG (CBOP-NORMED-AG v w))))))))))))
(dk-peel!)
(dk-cite! 'cbop-zero-bounded 'v 'w)
(dk-cite! 'cbop-normed-ag-is-normed-ag 'v 'w)
(dk-have! pb2o-c1
  (lambda ()
    (let ((t (car (pb2o-vars (dk-peel!)))))
      (dk-cite! 'cnvs-opnorm-in-rr 'v 'w t)
      (dk-cite! 'cnvs-opnorm-nonneg 'v 'w t)
      (dk-cite! 'cnvs-opnorm-definite 'v 'w t)
      (dk-conj-close! (lambda () (pb2o-ass!))))))
(dk-have! pb2o-c2
  (lambda ()
    (let* ((xs (pb2o-vars (dk-peel!))) (c (car xs)) (t (cadr xs)))
      (dk-cite! 'cbop-scale-bounded 'v 'w c t)
      (dk-cite! 'cnvs-opnorm-scale 'v 'w c t)
      (dk-conj-close! (lambda () (pb2o-ass!))))))
(dk-have! pb2o-c3
  (lambda ()
    (let* ((xs (pb2o-vars (dk-peel!))) (s (car xs)) (t (cadr xs)))
      (dk-cite! 'cbop-sum-bounded 'v 'w s t)
      (dk-cite! 'cnvs-opnorm-triangle 'v 'w s t)
      (dk-conj-close! (lambda () (pb2o-ass!))))))
(dk-conj-close! (lambda () (pb2o-ass!)))
(pb2o-qed! 'cnvs-opnorm-is-norm)
