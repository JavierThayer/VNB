;;; law-projection.scm -- proofs of the laws that a definition contains (2026-12-16, FACTS-107).
;;;
;;; A law such as  forall a in CARR(s), 0 + a = a  of a ring s is a part of IS-RING(s): open the
;;; definition, open the named property in it, instantiate.  These commands do that and nothing
;;; else, through the ordinary tactics, so they add no rule and no debt.  Until this date such
;;; laws were installed with add-axiom! under a `definitional' mark and no proof.
;;;
;;;   (law! 'NAME STATEMENT thunk)      start, peel the guards, run the thunk, (qed 'NAME)
;;;   (law-project! HYPS ARGS)          the goal is an instance at ARGS of a universal in the context
;;;   (law-typed! HYPS OP ARGS DOMS COD)   OP(ARGS) in COD, from OP in FUN(DOMS, COD)
;;;   (law-slot! 'F 'ACC)               ACC(F(..)) == the component, F a constructed list
;;;   (law-sep! 'F)                     x in F(..) iff x in D and P(x), F(..) unfolding to {x in D : P(x)}
;;;   (law-sep-iff!)                    the same, F(..) unfolded already
;;;
;;; HYPS lists (NAME FORM): the defining iff NAME opens FORM in the context, in this order.

(define (law-open! name form) (mac-h name form) (dk-split-all!))

(define (law-instance f args)          ; F at ARGS, guards left out; #f when the numbers differ
  (cond ((and (pair? f) (eq? (car f) 'IMPLIES)) (law-instance (caddr f) args))
        ((null? args) (and (not (and (pair? f) (eq? (car f) 'FORALL))) f))
        ((and (pair? f) (eq? (car f) 'FORALL))
         (law-instance (subst-free (quantifier-var f) (car args) (quantifier-body f)) (cdr args)))
        (#t #f)))

(define (law-gives? f goal)
  (or (alpha-equiv? f goal)
      (and (pair? f) (eq? (car f) 'AND) (or (law-gives? (cadr f) goal) (law-gives? (caddr f) goal)))))

(define (law-project! hyps args)
  (for-each (lambda (h) (law-open! (car h) (cadr h))) hyps)
  (if (pair? args)
      (let* ((goal (dk-goal))
             (f (or (find-first (lambda (f) (and (pair? f) (eq? (car f) 'FORALL)
                                                 (let ((i (law-instance f args))) (and i (law-gives? i goal)))))
                                (dk-asms))
                    (error "law-project!: no universal in the context gives" (expression->string goal))))
             (r (apply dk-apply! f args)))
        (if (eq? (car r) 'AND) (dk-split-all! (list r)))))
  (ass))

(define (law-typed! hyps op args doms cod)
  (for-each (lambda (h) (law-open! (car h) (cadr h))) hyps)
  (if (null? (cdr args))
      (fact 'fun-apply-type-c op (car doms) cod (car args))
      (begin
        (subst (dk-cite! 'apply-tupling-2 op (car args) (cadr args)))
        (fact 'pair-in-cartesian (car doms) (cadr doms) (car args) (cadr args))
        (fact 'fun-apply-type-c op (cons 'CARTESIAN doms) cod (cons 'LIST args))))
  (ass))

(define (law-slot! f acc)
  (mac f) (slot acc) (nth-r)
  (if (dk--redex? (dk-goal)) (dk-lam-b!))
  (let loop ((n 0))
    (let ((g (dk-goal)))
      (if (and (< n 3) (not (alpha-equiv? (cadr g) (caddr g)))) (begin (slot acc) (loop (+ n 1))))))
  (if (eq? (car (dk-goal)) '==) (qrfl) (rfl)))

(define (law-finish!) (if (not (dk-asm? (dk-goal))) (dk-split-all!)) (dk-ass!))

(define (law-sep! f) (mac f) (law-sep-iff!))

(define (law-sep-iff!)                  ; the goal is  x in {x in D : P(x)} iff x in D and P(x)
  (let* ((g (dk-goal)) (l (cadr g)) (r (caddr g)))
    (dk-have! (list 'IMPLIES l r)
      (lambda () (di) (dk-landed* (lambda () (sep-me l))) (dk-conj-close! law-finish!)))
    (dk-have! (list 'IMPLIES r l)
      (lambda () (di) (ai r) (dk-each-leaf! (lambda () (sep-mi)) law-finish!)))
    (prop)))

(define (law! name stmt how)
  (sp (make-wff stmt))
  (dk-peel!)
  (how)
  (if (not (proof-done? *ps*)) (error "law!: not proven:" name))
  (qed name))
