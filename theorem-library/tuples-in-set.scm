;;; tuples-in-set.scm -- a tuple over any class is a tuple over SET.
;;;
;;; TUPLES(SET) is the class of all lists (every entry of a list is a set).  The CONS
;;; equations length-cons, nth-cons-1 and makeset-cons (structure-library/list-recursion)
;;; are guarded on the tail by `L in TUPLES(SET)' (2026-11-22); this lemma gives that guard
;;; from the typing a proof usually holds, `L in TUPLES(A)'.
;;;
;;; By tuples-induction at the class C := TUPLES(SET): [] is a tuple over SET
;;; (empty-in-tuples); if x in A and M is a tuple over SET then x is a set
;;; (membership-implies-sethood) and CONS(x, M) is a tuple over SET (cons-in-tuples).

(define (tis-pick-tuples-typing ll)
  (dk-pick (lambda (f)
             (and (pair? f) (eq? (car f) 'IN) (= (length f) 3)
                  (equal? (cadr f) ll)
                  (pair? (caddr f)) (eq? (car (caddr f)) 'TUPLES)))
           "L in TUPLES(A)"))

(sp (make-wff '(FORALL A (FORALL L
   (IMPLIES (IN L (TUPLES A)) (IN L (TUPLES SET)))))))
(dk-peel!)
(let* ((g   (dk-goal))                                   ; (IN L (TUPLES SET))
       (ll  (cadr g))
       (hyp (tis-pick-tuples-typing ll))
       (aa  (cadr (caddr hyp)))
       (imp (dk-fact! 'tuples-induction aa '(TUPLES SET))))
  (if (not (and (pair? imp) (eq? (car imp) 'IMPLIES)))
      (error "tuples-in-tuples-set: tuples-induction did not land its implication" imp))
  (have! (cadr imp)
    (lambda ()
      (dk-conj-close!
       (lambda ()
         (let ((g2 (dk-goal)))
           (if (eq? (car g2) 'IN)
               (begin (fact 'empty-in-tuples 'SET) (ass))        ; [] in TUPLES(SET)
               (begin                                            ; the CONS step
                 (dk-peel!)
                 (dk-split-all!)
                 (let* ((g3 (dk-goal))                           ; (IN (CONS x M) (TUPLES SET))
                        (x0 (cadr (cadr g3)))
                        (m0 (caddr (cadr g3))))
                   (fact 'membership-implies-sethood x0 aa)      ; x in SET
                   (have! (list 'AND (list 'IN x0 'SET) (list 'IN m0 '(TUPLES SET))))
                   (fact 'cons-in-tuples 'SET x0 m0)
                   (ass)))))))))
  (let ((all (dk-apply! imp)))                            ; (FORALL L ...)
    (inst*! all ll)
    (ass)))
(qed 'tuples-in-tuples-set)
