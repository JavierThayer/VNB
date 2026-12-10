;;; fxt-fun-ext.scm -- FUNCTION EXTENSIONALITY AS A THEOREM (agent FUN-EXT-THM, 2026-12-08).
;;; Destination: theorem-library/fun-ext-from-graph.scm.  Library: core.
;;;
;;; THE THEOREM.  fun-domain-extensionality-from-graph, alpha-identical to the axiom
;;; fun-domain-extensionality (library.scm), proved from the two NBG-level axioms
;;;     fun-no-junk           f in FUN(A)  =>  forall z. (z in f <=> exists x, y.
;;;                                             z = LIST(x, y) and x in A and f(x) = y)
;;;     class-extensionality  (forall x. x in A <=> x in B)  =>  A = B
;;; and logic / equality only.  The axiom fun-domain-extensionality is NOT cited, nor any
;;; theorem, nor dk-fun-ext! (which cites the axiom).
;;;
;;; PROOF.  Let f, g in FUN(A) agree on A.  For z: if z in f, fun-no-junk at f gives x, y
;;; with z = LIST(x, y), x in A, f(x) = y; then g(x) = f(x) = y, so the same witnesses
;;; satisfy the right-hand side of fun-no-junk at g, and z in g.  Symmetrically.  So f and
;;; g have the same members, and f = g by class-extensionality.
;;;
;;; Helper prefix: fxt-.  Binder of the extensionality universal: fxz_.
;;; Tactics used: di, ai, ew, subst, ass, detach! and the driver kit (dk-peel!, dk-cite!,
;;; dk-apply!, dk-skolem!, dk-have!, dk-iff!, dk-conj-close!, dk-meta-iff-r!/-l!).  No
;;; `prop', no late tactic.
;;; LOAD WINDOW: anywhere after interactive / proof-debt / driver-kit; both cited names are
;;; kernel axioms of library.scm.  Earliest theorem-library slot: right after
;;; "extend-band" in load.scm (beside theorem-library/sep-congruence), i.e. well before
;;; the axiom's first citer theorem-library/id-fun-laws.

(define (fxt-qed! name)
  (if (proof-done? *ps*)
      (begin (qed name) (topic! name 'plumbing))
      (begin
        (display "\n*** fxt-fun-ext: ") (display name) (display " did NOT close.  Open leaves:\n")
        (for-each (lambda (l)
                    (display "   GOAL: ") (display (expression->string (dk-goal-of l))) (newline)
                    (for-each (lambda (a) (display "      asm: ") (display (expression->string a)) (newline))
                              (dk-asms-of l)))
                  (dk-open-leaves))
        (error "fxt-fun-ext: unfinished" name))))

;;; One direction: with (IN v src) in context, prove the focus goal (IN v dst).
;;; HYP is the agreement universal forall x. x in A => f(x) = g(x); `subst' takes the
;;; landed equation in either orientation, so one procedure serves both directions.
(define (fxt-transfer! v src dst hyp)
  (let* ((nj-src (dk-cite! 'fun-no-junk 'A src v))       ; (IFF (IN v src) (FORSOME x (FORSOME y ...)))
         (ex     (dk-meta-iff-r! nj-src)))
    (let* ((x0  (dk-skolem! (dk-ctx-form ex))))
      (let* ((ex-y (dk-pick (lambda (fm) (and (dk-head-is? fm 'FORSOME) (memq x0 (free-vars fm))))
                            "the inner existential over y"))
             (y0   (dk-skolem! ex-y)))
        (dk-apply! hyp x0)                                 ; (= (f x0) (g x0))
        (let* ((nj-dst (dk-cite! 'fun-no-junk 'A dst v))
               (ex2    (caddr nj-dst)))
          (dk-have! ex2
            (lambda ()
              (ew x0)
              (ew y0)
              (dk-conj-close!
               (lambda ()
                 (let ((g0 (dk-goal)))
                   (if (and (dk-head-is? g0 '=) (equal? (cadr g0) (list dst x0)))
                       (begin (subst (list '= (list dst x0) (list src x0))) (ass))
                       (ass)))))))
          (dk-meta-iff-l! nj-dst)
          (ass))))))

(sp (make-wff '(FORALL A (FORALL f (FORALL g (IMPLIES (IN f (FUN A)) (IMPLIES (IN g (FUN A))
     (IMPLIES (FORALL x (IMPLIES (IN x A) (= (f x) (g x)))) (= f g)))))))))
(dk-peel!)
(define fxt-hyp
  (dk-pick (lambda (fm) (and (dk-head-is? fm 'FORALL) (dk-head-is? (caddr fm) 'IMPLIES)))
           "the agreement hypothesis"))
(dk-have! '(FORALL fxz_ (IFF (IN fxz_ f) (IN fxz_ g)))
  (lambda ()
    (di)
    (let* ((gl (dk-goal))
           (v  (cadr (cadr gl))))                          ; (IFF (IN v f) (IN v g))
      (dk-iff! (lambda (c) (and (dk-head-is? c 'IN) (eq? (caddr c) 'g)))
               (lambda () (fxt-transfer! v 'f 'g fxt-hyp))
               (lambda () (fxt-transfer! v 'g 'f fxt-hyp))))))
(dk-cite! 'class-extensionality 'f 'g)                     ; detaches to (= f g)
(if (pair? (dk-open-leaves)) (ass))
(fxt-qed! 'fun-domain-extensionality-from-graph)
(gloss! 'fun-domain-extensionality-from-graph
  "Function extensionality, proved: two members of FUN(A) that agree at every point of A
   are equal.  A function is exactly its graph (fun-no-junk), the two graphs have the same
   pairs because the values agree, and class-extensionality concludes.  The same statement
   as the axiom fun-domain-extensionality, which this proof does not use.")
