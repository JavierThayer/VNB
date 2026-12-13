;;; partial-b2a-ca112.scm -- complex-analysis Proposition 1.12 (PARTIAL-B2a, 2026-12-12).
;;; All PROVEN modulo 0.
;;;
;;; The notes (complex-analysis, s.1.4, Proposition 1.12): if z = r(cos theta + i sin theta) and
;;; w = s(cos tau + i sin tau) then z w = r s (cos(theta + tau) + i sin(theta + tau)).
;;; Proof as in the notes: multiply out and use the addition formulas (cc-cos-add, cc-sin-add);
;;; the rest is a commutative-ring identity with i^2 = -1.
;;;
;;;   cc-polar-product -- for r, s, theta, tau real (the identity needs no sign on r, s).
;;;
;;; Helper prefix: pb2c-.
;;; LOAD WINDOW: after theorem-library/cc-exp (cc-cos-add, cc-sin-add, cc-cos-converges,
;;; cc-sin-converges).  Library: complex-analysis.

(define (pb2c-qed! name)
  (if (proof-done? *ps*)
      (begin (qed name) (topic! name 'analysis))
      (begin
        (display "\n*** partial-b2a-ca112: ") (display name) (display " did NOT close.  Open goals:\n")
        (for-each (lambda (l)
                    (display "   GOAL: ") (display (expression->string (dk-goal-of l))) (newline))
                  (dk-open-leaves))
        (qed name))))

(define (pb2c-cc! t)                    ; t in RR  =>  t in CC
  (if (not (dk-asm? (list 'IN t 'CC))) (dk-cite! 'rr-subset-cc t)))
(define (pb2c-trig! t)                  ; cos t, sin t in CC
  (pb2c-cc! t)
  (if (not (dk-asm? (list 'IN (list 'CC-COS t) 'CC))) (dk-split-all! (list (dk-cite! 'cc-cos-converges t))))
  (if (not (dk-asm? (list 'IN (list 'CC-SIN t) 'CC))) (dk-split-all! (list (dk-cite! 'cc-sin-converges t)))))

(define (pb2c-polar r t)
  (list '* r (list '+ (list 'CC-COS t) (list '* '+i (list 'CC-SIN t)))))

(sp (make-wff (list 'FORALL 'pzr_ (list 'IMPLIES '(IN pzr_ RR)
  (list 'FORALL 'pzs_ (list 'IMPLIES '(IN pzs_ RR)
  (list 'FORALL 'pzth_ (list 'IMPLIES '(IN pzth_ RR)
  (list 'FORALL 'pzta_ (list 'IMPLIES '(IN pzta_ RR)
    (list '= (list '* (pb2c-polar 'pzr_ 'pzth_) (pb2c-polar 'pzs_ 'pzta_))
             (pb2c-polar '(* pzr_ pzs_) '(+ pzth_ pzta_)))))))))))))
(dk-peel!)
(fact 'cc-i-in)
(for-each pb2c-cc! '(pzr_ pzs_))
(for-each pb2c-trig! '(pzth_ pzta_))
(dk-have! '(IN (+ pzth_ pzta_) RR) (lambda () (type-term)))
(pb2c-trig! '(+ pzth_ pzta_))
(let* ((ec (dk-cite! 'cc-cos-add 'pzth_ 'pzta_))
      (es (dk-cite! 'cc-sin-add 'pzth_ 'pzta_)))
  (subst ec)
  (subst es)
  (crs))
(pb2c-qed! 'cc-polar-product)
