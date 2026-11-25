;;; cantor.scm -- CANTOR'S THEOREM: no set maps onto its power set.
;;;
;;;   cantor                  A in SET, f in FUN(A, POWER(A))
;;;                             =>  forsome S. S in POWER(A) and
;;;                                 forall x in A. not f(x) = S
;;;   cantor-no-surjection    A in SET, f in FUN(A, POWER(A))
;;;                             =>  not (forall S in POWER(A). forsome x. x in A and f(x) = S)
;;;   cantor-no-bijection     A in SET  =>  not forsome f. f in BIJECTION(A, POWER(A))
;;;   cantor-no-injection     A in SET  =>  not forsome g. g in INJECTION(POWER(A), A)
;;;   cantor-card             A in SET  =>  ORD-LT(CARD(A), CARD(POWER(A)))
;;;
;;; THE DIAGONAL SET is  D = { z in A : z notin f(z) }.  It is a member of
;;; POWER(A) (a separation of the set A), and f(x) = D is refuted for each x in
;;; A by the two cases of x in f(x): if x in f(x) = D then x notin f(x) by the
;;; definition of D; if x notin f(x) then x in D = f(x).
;;;
;;; THE INJECTIVE FORM is the same diagonal read through an injection
;;; g : POWER(A) -> A, with  E = { z in A : forsome T in POWER(A). g(T) = z and
;;; z notin T }  and the point d = g(E): if d in E, its witness T has g(T) = g(E),
;;; so T = E by injectivity and d notin E; if d notin E, E itself witnesses d in E.
;;; It is the form a cardinal comparison needs (no injection back, hence no
;;; bijection and no embedding of POWER(A) into a segment that A fills).
;;;
;;; Cited (the first four theorems): power-set-membership (library.scm, base
;;; axiom), the SEP rules (sep-set, sep-mi, sep-me: kernel),
;;; bijection-membership-iff and injection-membership-iff (definitional),
;;; fun-apply-type-c.  cantor-card adds the list in its own section.  No support.
;;;
;;; LOAD WINDOW: lo is theorem-library/rake-ord-pigeonhole (card-zermelo, the
;;; latest citation; rake-inverse-bij and fun-apply-type-proof are earlier).
;;; Nothing cites this file.  Suggested slot: after theorem-library/rake-fin-enum,
;;; at the end of load.scm's CARD block.  Helper prefix: cnt-.

;;; ---- helpers ----------------------------------------------------------

(define (cnt-qed! name)
  (if (proof-done? *ps*)
      (qed name)
      (begin
        (display "\n*** cantor: ") (display name)
        (display " did NOT close.  Open goals:\n")
        (for-each (lambda (l)
                    (display "   GOAL: ")
                    (display (expression->string (sequent-node-assertion l)))
                    (newline)
                    (for-each (lambda (a)
                                (display "      asm: ")
                                (display (expression->string a)) (newline))
                              (dk-asms-of l)))
                  (proof-leaves))
        (error "cantor: unfinished" name))))

;; the context's own (IN t (SEP ...)) membership whose class is SEPC
(define (cnt-sep-mem t sepc)
  (dk-pick (lambda (f) (and (pair? f) (eq? (car f) 'IN)
                            (equal? (cadr f) t) (equal? (caddr f) sepc)))
           "the SEP membership"))

;; goal (IN SEPC (POWER A)), SEPC = (SEP z_ A p) with (IN A SET) in context:
;; unfold power-set-membership; sethood by separation, inclusion by sep-me.
(define (cnt-sep-in-power! sepc)
  (mac 'power-set-membership)
  (both! (lambda () (sep-set) (ass))
         (lambda ()
           (let* ((landed (dk-peel!))
                  (mem (car (filter (lambda (f) (and (pair? f) (eq? (car f) 'IN)
                                                     (equal? (caddr f) sepc)))
                                    landed))))
             (sep-me mem)
             (ass)))))

;;; ---- cantor -----------------------------------------------------------

(define cnt-D '(SEP z_ A (NOT (IN z_ (f z_)))))

(sp (make-wff
     '(FORALL A
        (IMPLIES (IN A SET)
          (FORALL f
            (IMPLIES (IN f (FUN A (POWER A)))
              (FORSOME S
                (AND (IN S (POWER A))
                     (FORALL x (IMPLIES (IN x A) (NOT (= (f x) S))))))))))))
(dk-peel!)                                   ; A, (IN A SET), f, (IN f (FUN A (POWER A)))
(ew cnt-D)
(both!
 (lambda () (cnt-sep-in-power! cnt-D))
 (lambda ()
   (let* ((landed (dk-peel!))                ; (IN x A)
          (x (cadr (car landed)))
          (fx (list 'f x)))
     (di)                                    ; assume f(x) = D; goal FALSITY
     ;; x notin f(x): else x in f(x) = D, and D's own clause says x notin f(x)
     (have! (list 'NOT (list 'IN x fx))
       (lambda ()
         (di)                                ; assume x in f(x)
         (have! (list 'IN x cnt-D)
           (lambda () (subst (list '= cnt-D fx)) (ass)))
         (sep-me (list 'IN x cnt-D))
         (ai (list 'NOT (list 'IN x fx)))))
     ;; so x in D ...
     (have! (list 'IN x cnt-D)
       (lambda () (in-sep! (lambda () (ass)) (lambda () (ass)))))
     ;; ... = f(x)
     (have! (list 'IN x fx)
       (lambda () (subst (list '= fx cnt-D)) (ass)))
     (ai (list 'NOT (list 'IN x fx))))))
(cnt-qed! 'cantor)
(topic! 'cantor 'constructions)

;;; ---- cantor-no-surjection ---------------------------------------------
;;; The surjectivity clause is stated as BIJECTION states it, so that the
;;; corollary below reads it straight off bijection-membership-iff.

;; With (IN A SET), (IN f (FUN A (POWER A))) and the universal SURJ
;; (forall S in POWER(A). forsome x. x in A and f(x) = S) in context, close FALSITY.
(define (cnt-refute-onto! fn surj)
  (let* ((ex  (dk-fact! 'cantor 'A fn))
         (sv  (dk-skolem! ex))
         (all (dk-pick (lambda (f) (and (pair? f) (eq? (car f) 'FORALL)
                                        (dk-contains? f sv)
                                        (dk-contains? f 'NOT)))
                       "cantor's universal at the diagonal"))
         (pre (dk-skolem! (inst*! surj sv)))
         (neg (inst*! all pre)))
    (ai neg)))

(sp (make-wff
     '(FORALL A
        (IMPLIES (IN A SET)
          (FORALL f
            (IMPLIES (IN f (FUN A (POWER A)))
              (NOT (FORALL S
                     (IMPLIES (IN S (POWER A))
                       (FORSOME x (AND (IN x A) (= (f x) S))))))))))))
(dk-peel!)
(let ((surj (dk-landed-1 (lambda () (di)))))
  (cnt-refute-onto! 'f surj))
(cnt-qed! 'cantor-no-surjection)
(topic! 'cantor-no-surjection 'constructions)

;;; ---- cantor-no-bijection ----------------------------------------------

(sp (make-wff
     '(FORALL A
        (IMPLIES (IN A SET)
          (NOT (FORSOME f (IN f (BIJECTION A (POWER A)))))))))
(dk-peel!)
(let* ((ex  (dk-landed-1 (lambda () (di))))
       (fv  (dk-skolem! ex))
       (bij (dk-pick (lambda (f) (and (pair? f) (eq? (car f) 'IN) (equal? (cadr f) fv)))
                     "the bijection membership"))
       (parts (dk-split-all! (list (dk-landed-1 (lambda () (mac-h 'bijection-membership-iff bij))))))
       (surj (dk-pick (lambda (f) (and (pair? f) (eq? (car f) 'FORALL)
                                       (dk-contains? f 'FORSOME)))
                      "surjectivity")))
  (cnt-refute-onto! fv surj))
(cnt-qed! 'cantor-no-bijection)
(topic! 'cantor-no-bijection 'constructions)

;;; ---- cantor-no-injection ----------------------------------------------

(define (cnt-E g)
  `(SEP z_ A (FORSOME t_ (AND (IN t_ (POWER A))
                              (AND (= (,g t_) z_) (NOT (IN z_ t_)))))))

(sp (make-wff
     '(FORALL A
        (IMPLIES (IN A SET)
          (NOT (FORSOME g (IN g (INJECTION (POWER A) A))))))))
(dk-peel!)
(let* ((ex   (dk-landed-1 (lambda () (di))))
       (gv   (dk-skolem! ex))
       (inj  (dk-pick (lambda (f) (and (pair? f) (eq? (car f) 'IN) (equal? (cadr f) gv)))
                      "the injection membership"))
       (parts (dk-split-all! (list (dk-landed-1 (lambda () (mac-h 'injection-membership-iff inj))))))
       (inj-all (dk-pick (lambda (f) (and (pair? f) (eq? (car f) 'FORALL))) "injectivity"))
       (E    (cnt-E gv))
       (d    (list gv E)))
  (have! `(IN ,E (POWER A)) (lambda () (cnt-sep-in-power! E)))
  (dk-fact! 'fun-apply-type-c gv '(POWER A) 'A E)          ; (IN d A)
  (use-em `(IN ,d ,E)
    ;; d in E: its witness T has g(T) = d = g(E), so T = E, and d notin T = E
    (lambda ()
      (let* ((mem (cnt-sep-mem d E))
             (wit (dk-project! `(FORSOME t_ (AND (IN t_ (POWER A))
                                                 (AND (= (,gv t_) ,d) (NOT (IN ,d t_)))))
                               (lambda () (sep-me mem))))
             (tv  (dk-skolem! wit))
             (eqn (inst*! inj-all tv E)))
        (have! (list 'IN d tv) (lambda () (subst (list '= tv E)) (ass)))
        (ai (list 'NOT (list 'IN d tv)))))
    ;; d notin E: then E itself witnesses d in E
    (lambda ()
      (have! `(IN ,d ,E)
        (lambda ()
          (in-sep! (lambda () (ass))
                   (lambda ()
                     (witness! E
                       (lambda ()
                         (dk-conj-close!
                          (lambda ()
                            (if (dk-head-is? (dk-goal) '=) (rfl) (ass))))))))))
      (ai (list 'NOT `(IN ,d ,E))))))
(cnt-qed! 'cantor-no-injection)
(topic! 'cantor-no-injection 'constructions)

;;; ---- cantor-card ------------------------------------------------------
;;;
;;;   cantor-card   A in SET  =>  ORD-LT(CARD(A), CARD(POWER(A)))
;;;
;;; With al = CARD(A), pi = CARD(POWER(A)), phi : A -> S(al) and
;;; psi : POWER(A) -> S(pi) the bijections of card-zermelo: if pi <= al then
;;; S(pi) is inside S(al), and  t |-> phi^-1(psi(t))  is an injection
;;; POWER(A) -> A, which cantor-no-injection refutes.  So not pi <= al, and
;;; totality of ORD-LE gives al <= pi with al /= pi.
;;;
;;; Further cited: card-zermelo (theorem-library/rake-ord-pigeonhole),
;;; inverse-bij-in-fun / inverse-bij-right (theorem-library/rake-inverse-bij),
;;; power-set, the ordinal axioms ord-lt-iff, ord-le-trans, ord-le-antisymm,
;;; ord-le-total, ord-le-refl, ord-segment-membership (structure-library/ordinals).

(define cnt-al '(CARD A))
(define cnt-pi '(CARD (POWER A)))

(sp (make-wff '(FORALL A (IMPLIES (IN A SET) (ORD-LT (CARD A) (CARD (POWER A)))))))
(dk-peel!)
(dk-fact! 'power-set 'A)                                   ; (IN (POWER A) SET)
(dk-split! (dk-fact! 'card-zermelo 'A))
(dk-split! (dk-fact! 'card-zermelo '(POWER A)))
(define cnt-seg-al (list 'ORD-SEGMENT cnt-al))
(define cnt-seg-pi (list 'ORD-SEGMENT cnt-pi))

;; not pi <= al
(have! (list 'NOT (list 'ORD-LE cnt-pi cnt-al))
  (lambda ()
    (di)                                                   ; assume pi <= al
    (let* ((phi (dk-skolem! (dk-pick (lambda (f) (and (dk-head-is? f 'FORSOME)
                                                     (dk-contains? f cnt-seg-al)))
                                    "A ~ S(al)")))
           (psi (dk-skolem! (dk-pick (lambda (f) (and (dk-head-is? f 'FORSOME)
                                                     (dk-contains? f cnt-seg-pi)))
                                    "POWER(A) ~ S(pi)")))
           (inv (list 'INVERSE-BIJ phi 'A cnt-seg-al))
           (inv-fun (dk-fact! 'inverse-bij-in-fun 'A cnt-seg-al phi))   ; inv in FUN(S(al), A)
           (cnt-right (dk-fact! 'inverse-bij-right 'A cnt-seg-al phi))
           (phi-fun (dk-project! (list 'IN phi (list 'FUN 'A cnt-seg-al))
                                 'bijection-membership-iff
                                 (list 'IN phi (list 'BIJECTION 'A cnt-seg-al)))))
      (let* ((pparts (dk-split-all! (list (dk-landed-1 (lambda ()
                        (mac-h 'bijection-membership-iff
                               (list 'IN psi (list 'BIJECTION '(POWER A) cnt-seg-pi))))))))
             (psi-inj (dk-pick (lambda (f) (and (dk-head-is? f 'FORALL)
                                                (dk-contains? f psi)
                                                (not (dk-contains? f 'FORSOME))))
                               "psi injective"))
             ;; S(pi) is inside S(al)
             (cnt-incl
              `(FORALL t_ (IMPLIES (IN t_ ,cnt-seg-pi) (IN t_ ,cnt-seg-al)))))
        (have! cnt-incl
          (lambda ()
            (let* ((landed (dk-peel!))
                   (mem (car landed))
                   (tv (cadr mem)))
              (mac-h 'ord-segment-membership mem)            ; (ORD-LT t pi)
              (mac-h 'ord-lt-iff (dk-pick (dk-head? 'ORD-LT) "t < pi"))
              (dk-split! (dk-pick (dk-head? 'AND) "t <= pi, t /= pi"))
              (have! (list 'AND (list 'ORD-LE tv cnt-pi) (list 'ORD-LE cnt-pi cnt-al))
                (lambda () (dk-conj-close! (lambda () (ass)))))
              (dk-fact! 'ord-le-trans tv cnt-pi cnt-al)       ; t <= al
              (mac 'ord-segment-membership)
              (mac 'ord-lt-iff)
              (both! (lambda () (ass))
                     (lambda ()
                       (di)                                   ; assume t = al
                       (have! (list 'ORD-LE cnt-al cnt-pi)
                         (lambda () (subst (list '= cnt-al tv)) (ass)))
                       (have! (list 'AND (list 'ORD-LE cnt-pi cnt-al) (list 'ORD-LE cnt-al cnt-pi))
                         (lambda () (dk-conj-close! (lambda () (ass)))))
                       (dk-fact! 'ord-le-antisymm cnt-pi cnt-al)  ; pi = al
                       (have! (list '= tv cnt-pi)
                         (lambda ()
                           (subst (list '= tv cnt-al))
                           (subst (list '= cnt-al cnt-pi))
                           (rfl)))
                       (ai (list 'NOT (list '= tv cnt-pi))))))))
        ;; the injection POWER(A) -> A
        (let ((k `(VNB-LAMBDA kt_ (POWER A) (,inv (,psi kt_)))))
          (have! `(FORSOME g (IN g (INJECTION (POWER A) A)))
            (lambda ()
              (witness! k
                (lambda ()
                  (mac 'injection-membership-iff)
                  (both!
                   (lambda ()
                     (dk-lam-type!
                      (lambda ()
                        (let* ((landed (dk-peel!))
                               (tv (cadr (car (filter (lambda (f) (and (dk-head-is? f 'IN) (equal? (caddr f) '(POWER A)))) landed)))))
                          (dk-cite! 'fun-apply-type-c psi '(POWER A) cnt-seg-pi tv)
                          (inst*! cnt-incl (list psi tv))
                          (dk-cite! 'fun-apply-type-c inv cnt-seg-al 'A (list psi tv))
                          (ass)))))
                   (lambda ()
                     (let* ((landed (dk-peel!))
                            (g0 (dk-goal))
                            (sv (cadr g0)) (tv (caddr g0))
                            (heq (car (filter (lambda (f) (dk-head-is? f '=)) landed)))
                            (ps (list psi sv)) (pt (list psi tv)))
                       (dk-lam-b-h! heq)                     ; inv(psi s) = inv(psi t)
                       (for-each (lambda (x)
                                   (dk-cite! 'fun-apply-type-c psi '(POWER A) cnt-seg-pi x)
                                   (inst*! cnt-incl (list psi x))
                                   (dk-cite! 'fun-apply-type-c inv cnt-seg-al 'A (list psi x))
                                   (inst*! cnt-right (list psi x)))
                                 (list sv tv))
                       (have! (list '= ps pt)
                         (lambda ()
                           (subst (list '= ps (list phi (list inv ps))))
                           (subst (list '= pt (list phi (list inv pt))))
                           (subst (list '= (list inv ps) (list inv pt)))
                           (rfl)))
                       (inst*! psi-inj sv tv)
                       (ass))))))))
          (ai (dk-fact! 'cantor-no-injection 'A)))))))

(mac 'ord-lt-iff)
(both!
 (lambda ()
   (have! (list 'AND (list 'IN cnt-al 'ORD) (list 'IN cnt-pi 'ORD))
     (lambda () (dk-conj-close! (lambda () (ass)))))
   (let ((or-f (dk-fact! 'ord-le-total cnt-al cnt-pi)))
     (for-each (lambda (leaf)
                 (dk-focus! leaf)
                 (if (dk-asm? (list 'ORD-LE cnt-al cnt-pi))
                     (ass)
                     (ai (list 'NOT (list 'ORD-LE cnt-pi cnt-al)))))
               (dk-opened (lambda () (ai or-f))))))
 (lambda ()
   (di)                                                    ; assume al = pi
   (dk-fact! 'ord-le-refl cnt-al)
   (have! (list 'ORD-LE cnt-pi cnt-al)
     (lambda () (subst (list '= cnt-pi cnt-al)) (ass)))
   (ai (list 'NOT (list 'ORD-LE cnt-pi cnt-al)))))
(cnt-qed! 'cantor-card)
(topic! 'cantor-card 'constructions)
