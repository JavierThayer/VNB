;;; schroeder-bernstein.scm -- THE SCHROEDER-BERNSTEIN THEOREM.
;;;
;;;   schroeder-bernstein        A in SET, B in SET, f in INJECTION(A, B), g in INJECTION(B, A)
;;;                                =>  forsome h. h in BIJECTION(A, B)
;;;   card-bijection-invariant   A, B in SET, h in BIJECTION(A, B)  =>  CARD(A) = CARD(B)
;;;   schroeder-bernstein-card   A, B in SET, injections both ways  =>  CARD(A) = CARD(B)
;;;
;;; THE CONSTRUCTION (Knaster-Tarski, as an intersection; no recursion).  Write
;;; NG(x) for "x is not a g-value": not forsome y in B. g(y) = x.  Call X CLOSED
;;; when it contains every x in A with NG(x) and is closed under g o f.  Then
;;;
;;;   C  =  { c in A : c lies in every closed X in POWER(A) }
;;;
;;; is the least closed subset of A, and
;;;
;;;   h(x)  =  f(x)                                  if x in C
;;;            CHOICE { y in B : g(y) = x }          if x notin C
;;;
;;; is the bijection.  The facts used, each proved below as a `have!':
;;;
;;;   L1  x in A, NG(x)  =>  x in C                      (C contains the base)
;;;   L2  x in C  =>  g(f(x)) in C                       (C is closed)
;;;   L3  x in C  =>  x in A ;  C in SET
;;;   L4  x in C  =>  NG(x) or forsome c in C. x = g(f(c))
;;;         (minimality: the members of C of that form are a closed subset)
;;;   L5  x in A, x notin C  =>  G(x) in B and g(G(x)) = x,
;;;         G(x) = CHOICE { y in B : g(y) = x }  (by L1, x is a g-value)
;;;   L6  y in B, y notin f[C]  =>  g(y) notin C          (L4 + g injective)
;;;   V1  x in A, x in C     =>  h(x) = f(x)
;;;   V2  x in A, x notin C  =>  h(x) = G(x)
;;;
;;; h : A -> B by V1 / L5.  INJECTIVE: on C by f, off C by g (g(G(x)) = x), and
;;; across (x in C, x' notin C, f(x) = G(x')) x' = g(f(x)) is in C by L2.
;;; SURJECTIVE: y = f(c) for c in C, or else g(y) notin C (L6) and h(g(y)) =
;;; G(g(y)) = y by injectivity of g.
;;;
;;; Cited: the defining iffs (injection-membership-iff, bijection-membership-iff,
;;; definitional), power-set-membership and choice-axiom (base library), the SEP
;;; rules (kernel), fun-apply-type-c.  No support.
;;;
;;; LOAD WINDOW: lo is theorem-library/rake-ord-pigeonhole (card-body-exists, the
;;; latest citation; card-finite, rake-inverse-bij, rake-analysis2 and
;;; fun-apply-type-proof are earlier).  Nothing cites this file.  Suggested slot:
;;; after theorem-library/cantor (itself after rake-fin-enum, at the end of
;;; load.scm's CARD block).  Independent of cantor.scm.  Helper prefix: sbt-.

;;; ---- helpers ----------------------------------------------------------

(define (sbt-qed! name)
  (if (proof-done? *ps*)
      (qed name)
      (begin
        (display "\n*** schroeder-bernstein: ") (display name)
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
        (error "schroeder-bernstein: unfinished" name))))

(define (sbt-in? f cls) (and (pair? f) (eq? (car f) 'IN) (equal? (caddr f) cls)))

;; the element of the (IN v CLS) that a peel landed
(define (sbt-var-in landed cls)
  (let ((m (filter (lambda (f) (sbt-in? f cls)) landed)))
    (if (null? m) (error "sbt-var-in: no landed membership in" (expression->string cls)))
    (cadr (car m))))

(define (sbt-landed-in landed cls)
  (let ((m (filter (lambda (f) (sbt-in? f cls)) landed)))
    (if (null? m) (error "sbt-landed-in: no landed membership in" (expression->string cls)))
    (car m)))

;; goal (IN SEPC (POWER A)), SEPC = (SEP z D p), with (IN D SET) in context and
;; INCL a thunk proving (IN z A) from (IN z D) and p in context.
(define (sbt-sep-in-power! sepc incl)
  (mac 'power-set-membership)
  (both! (lambda () (sep-set) (ass))
         (lambda ()
           (let* ((landed (dk-peel!))
                  (mem (sbt-landed-in landed sepc)))
             (sep-me mem)
             (incl (cadr mem))))))

;;; ---- the terms --------------------------------------------------------

(define (sbt-ng x) `(NOT (FORSOME ng_ (AND (IN ng_ B) (= (g ng_) ,x)))))
(define (sbt-cl X)
  `(AND (FORALL cu_ (IMPLIES (IN cu_ A) (IMPLIES ,(sbt-ng 'cu_) (IN cu_ ,X))))
        (FORALL cv_ (IMPLIES (IN cv_ ,X) (IN (g (f cv_)) ,X)))))
(define sbt-C
  `(SEP cc_ A (FORALL ck_ (IMPLIES (IN ck_ (POWER A))
                            (IMPLIES ,(sbt-cl 'ck_) (IN cc_ ck_))))))
(define (sbt-G x) `(CHOICE (SEP py_ B (= (g py_) ,x))))
(define (sbt-alt x)
  `(OR ,(sbt-ng x) (FORSOME ce_ (AND (IN ce_ ,sbt-C) (= ,x (g (f ce_)))))))
(define sbt-C2 `(SEP cw_ ,sbt-C ,(sbt-alt 'cw_)))
(define sbt-h `(VNB-LAMBDA hx_ A (IF (IN hx_ ,sbt-C) (f hx_) ,(sbt-G 'hx_))))
(define (sbt-fC y) `(FORSOME ce_ (AND (IN ce_ ,sbt-C) (= (f ce_) ,y))))

(define sbt-L1 `(FORALL p (IMPLIES (IN p A) (IMPLIES ,(sbt-ng 'p) (IN p ,sbt-C)))))
(define sbt-L2 `(FORALL p (IMPLIES (IN p ,sbt-C) (IN (g (f p)) ,sbt-C))))
(define sbt-L3 `(FORALL p (IMPLIES (IN p ,sbt-C) (IN p A))))
(define sbt-L4 `(FORALL p (IMPLIES (IN p ,sbt-C) ,(sbt-alt 'p))))
(define sbt-L5 `(FORALL p (IMPLIES (IN p A) (IMPLIES (NOT (IN p ,sbt-C))
                  (AND (IN ,(sbt-G 'p) B) (= (g ,(sbt-G 'p)) p))))))
(define sbt-L6 `(FORALL q (IMPLIES (IN q B) (IMPLIES (NOT ,(sbt-fC 'q))
                  (NOT (IN (g q) ,sbt-C))))))
(define sbt-V1 `(FORALL p (IMPLIES (IN p A) (IMPLIES (IN p ,sbt-C) (= (,sbt-h p) (f p))))))
(define sbt-V2 `(FORALL p (IMPLIES (IN p A) (IMPLIES (NOT (IN p ,sbt-C))
                  (= (,sbt-h p) ,(sbt-G 'p))))))

;;; ---- the theorem ------------------------------------------------------

(sp (make-wff
     '(FORALL A (FORALL B
        (IMPLIES (IN A SET)
          (IMPLIES (IN B SET)
            (FORALL f
              (IMPLIES (IN f (INJECTION A B))
                (FORALL g
                  (IMPLIES (IN g (INJECTION B A))
                    (FORSOME h (IN h (BIJECTION A B)))))))))))))
(dk-peel!)

;; open the two injections: FUN typing + the injectivity universal each
(define (sbt-open-inj! fn dm cod)
  (let* ((parts (dk-split! (dk-landed-1
                            (lambda () (mac-h 'injection-membership-iff
                                              (list 'IN fn (list 'INJECTION dm cod))))))))
    (car (filter (lambda (x) (and (pair? x) (eq? (car x) 'FORALL))) parts))))
(define sbt-f-inj (sbt-open-inj! 'f 'A 'B))
(define sbt-g-inj (sbt-open-inj! 'g 'B 'A))

;; type f(x) in B and g(f(x)) in A for x in A in context
(define (sbt-type-f! x) (dk-cite! 'fun-apply-type-c 'f 'A 'B x))
(define (sbt-type-g! y) (dk-cite! 'fun-apply-type-c 'g 'B 'A y))

;; L1 -- every non-g-value of A is in C
(have! sbt-L1
  (lambda ()
    (let* ((landed (dk-peel!))
           (p (sbt-var-in landed 'A)))
      (in-sep! (lambda () (ass))
               (lambda ()
                 (let* ((l2 (dk-peel!))
                        (parts (dk-split-all! l2))
                        (base (car (filter (lambda (x) (and (pair? x) (eq? (car x) 'FORALL)
                                                            (dk-contains? x 'NOT)))
                                           parts))))
                   (inst*! base p)
                   (ass)))))))

;; L2 -- C is closed under g o f
(have! sbt-L2
  (lambda ()
    (let* ((landed (dk-peel!))
           (mem (sbt-landed-in landed sbt-C))
           (p (cadr mem))
           (parts (dk-landed (lambda () (sep-me mem))))
           (allp (car (filter (lambda (x) (and (pair? x) (eq? (car x) 'FORALL))) parts))))
      (sbt-type-f! p)
      (sbt-type-g! (list 'f p))
      (in-sep! (lambda () (ass))
               (lambda ()
                 (let* ((l2 (dk-peel!))
                        (ck (sbt-var-in l2 '(POWER A))))
                   (inst*! allp ck)                         ; (IN p ck)
                   (let* ((parts2 (dk-split-all! l2))
                          (step (car (filter (lambda (x) (and (pair? x) (eq? (car x) 'FORALL)
                                                              (not (dk-contains? x 'NOT))))
                                             parts2))))
                     (inst*! step p)
                     (ass))))))))

;; L3 -- C is a subset of A, and a set
(have! sbt-L3
  (lambda ()
    (let* ((landed (dk-peel!))
           (mem (sbt-landed-in landed sbt-C)))
      (sep-me mem)
      (ass))))
(have! `(IN ,sbt-C SET) (lambda () (sep-set) (ass)))

;; L4 -- minimality of C, through the closed subset C2 of the members of the
;; two forms
(have! sbt-L4
  (lambda ()
    (have! `(IN ,sbt-C2 (POWER A))
      (lambda ()
        (sbt-sep-in-power! sbt-C2
          (lambda (z) (inst*! sbt-L3 z) (ass)))))
    (have! (sbt-cl sbt-C2)
      (lambda ()
        (both!
         (lambda ()
           (let* ((landed (dk-peel!))
                  (u (sbt-var-in landed 'A)))
             (inst*! sbt-L1 u)                             ; (IN u C)
             (in-sep! (lambda () (ass))
                      (lambda () (oi-l) (ass)))))
         (lambda ()
           (let* ((landed (dk-peel!))
                  (mem (sbt-landed-in landed sbt-C2))
                  (v (cadr mem)))
             (sep-me mem)                                  ; (IN v C), alt(v)
             (inst*! sbt-L2 v)                             ; (IN (g (f v)) C)
             (in-sep! (lambda () (ass))
                      (lambda ()
                        (oi-r)
                        (witness! v
                          (lambda ()
                            (both! (lambda () (ass)) (lambda () (rfl))))))))))))
    (let* ((landed (dk-peel!))
           (mem (sbt-landed-in landed sbt-C))
           (p (cadr mem))
           (parts (dk-landed (lambda () (sep-me mem))))
           (allp (car (filter (lambda (x) (and (pair? x) (eq? (car x) 'FORALL))) parts)))
           (m2 (inst*! allp sbt-C2)))                       ; (IN p C2)
      (sep-me m2)
      (ass))))

;; L5 -- off C, x is a g-value, and G(x) is a preimage
(have! sbt-L5
  (lambda ()
    (let* ((landed (dk-peel!))
           (p (sbt-var-in landed 'A))
           (S `(SEP py_ B (= (g py_) ,p)))
           (inh `(FORSOME z_ (IN z_ ,S))))
      (have! inh
        (lambda ()
          (pbc)                                             ; assume S empty
          (let ((empty (dk-pick (lambda (x) (and (pair? x) (eq? (car x) 'NOT)
                                                 (pair? (cadr x)) (eq? (car (cadr x)) 'FORSOME)
                                                 (dk-contains? x 'z_)))
                                "S is empty")))
            (have! (sbt-ng p)
              (lambda ()
                (di)                                        ; assume a preimage y
                (let ((y (dk-skolem! (dk-pick (lambda (x) (and (pair? x) (eq? (car x) 'FORSOME)
                                                               (dk-contains? x 'ng_)))
                                              "the preimage"))))
                  (have! inh
                    (lambda ()
                      (witness! y (lambda () (in-sep! (lambda () (ass)) (lambda () (ass)))))))
                  (ai empty))))
            (inst*! sbt-L1 p)                               ; (IN p C)
            (ai (list 'NOT (list 'IN p sbt-C))))))
      (let ((mem (dk-fact! 'choice-axiom S)))
        (sep-me mem)
        (dk-conj-close! (lambda () (ass)))))))

;; L6 -- a point of B outside f[C] has its g-image outside C
(have! sbt-L6
  (lambda ()
    (let* ((landed (dk-peel!))
           (q (sbt-var-in landed 'B)))
      (di)                                                  ; assume (IN (g q) C)
      (let* ((alt (inst*! sbt-L4 (list 'g q)))
             (notfc (dk-pick (lambda (x) (and (pair? x) (eq? (car x) 'NOT)
                                              (dk-contains? x 'ce_)))
                             "q notin f[C]")))
        (for-each
         (lambda (leaf)
           (dk-focus! leaf)
           (let ((ng (any-pred (lambda (x) (alpha-equiv? x (sbt-ng (list 'g q)))) (dk-asms))))
             (if ng
                 ;; NG(g q) is refuted by q itself
                 (begin
                   (have! `(FORSOME ng_ (AND (IN ng_ B) (= (g ng_) (g ,q))))
                     (lambda ()
                       (witness! q (lambda () (both! (lambda () (ass)) (lambda () (rfl)))))))
                   (ai ng))
                 ;; g q = g(f(c)), c in C: q = f(c) by injectivity of g
                 (let* ((ex (dk-pick (lambda (x) (and (pair? x) (eq? (car x) 'FORSOME)
                                                      (dk-contains? x 'ce_)
                                                      (not (eq? x (cadr notfc)))))
                                     "the C-preimage"))
                        (c (dk-skolem! ex)))
                   (inst*! sbt-L3 c)
                   (sbt-type-f! c)
                   (inst*! sbt-g-inj q (list 'f c))         ; (= q (f c))
                   (have! (sbt-fC q)
                     (lambda ()
                       (witness! c
                         (lambda ()
                           (both! (lambda () (ass))
                                  (lambda () (subst (list '= q (list 'f c))) (rfl)))))))
                   (ai notfc)))))
         (dk-opened (lambda () (ai alt))))))))

;; V1, V2 -- the two values of h
(have! sbt-V1
  (lambda ()
    (let* ((landed (dk-peel!))
           (p (sbt-var-in landed 'A)))
      (sbt-type-f! p)
      (dk-lam-b!)
      (dk-if-branch! #t (cadr (dk-goal)) #f (lambda () (rfl))))))
(have! sbt-V2
  (lambda ()
    (let* ((landed (dk-peel!))
           (p (sbt-var-in landed 'A)))
      (dk-split! (inst*! sbt-L5 p))
      (dk-lam-b!)
      (dk-if-branch! #f (cadr (dk-goal)) #f (lambda () (rfl))))))

;;; ---- h is the bijection -----------------------------------------------

(ew sbt-h)
(mac 'bijection-membership-iff)

;; h(p) = T in context for p in A, by the case of p in C
(define (sbt-value! p)
  (if (dk-asm? (list 'IN p sbt-C))
      (begin (inst*! sbt-V1 p) (list 'f p))
      (begin (inst*! sbt-V2 p) (sbt-G p))))

(define (sbt-fun!)
  (dk-lam-type!
   (lambda ()
     (dk-peel!)
     (let* ((g0 (dk-goal))
            (ift (cadr g0))
            (p (cadr (cadr ift))))
       (dk-case-if! ift
         (lambda (true? val)
           (if true?
               (begin (sbt-type-f! p) (ass))
               (begin (dk-split! (inst*! sbt-L5 p)) (ass)))))))))

(define (sbt-inj!)
  (dk-peel!)
  (let* ((g0 (dk-goal))                                     ; (= a1 b1)
         (a1 (cadr g0)) (b1 (caddr g0))
         (ha (list sbt-h a1)) (hb (list sbt-h b1)))
    (use-em (list 'IN a1 sbt-C)
      (lambda ()
        (use-em (list 'IN b1 sbt-C)
          ;; both in C: f is injective
          (lambda ()
            (let ((ta (sbt-value! a1)) (tb (sbt-value! b1)))
              (have! (list '= ta tb)
                (lambda () (subst (list '= ta ha)) (subst (list '= tb hb)) (ass)))
              (inst*! sbt-f-inj a1 b1)
              (ass)))
          ;; a1 in C, b1 not: b1 = g(G b1) = g(f a1) is in C
          (lambda ()
            (let ((ta (sbt-value! a1)) (tb (sbt-value! b1)))
              (have! (list '= ta tb)
                (lambda () (subst (list '= ta ha)) (subst (list '= tb hb)) (ass)))
              (dk-split! (inst*! sbt-L5 b1))
              (inst*! sbt-L2 a1)
              (have! (list 'IN b1 sbt-C)
                (lambda ()
                  (subst (list '= b1 (list 'g tb)))
                  (subst (list '= tb ta))
                  (ass)))
              (ai (list 'NOT (list 'IN b1 sbt-C)))))))
      (lambda ()
        (use-em (list 'IN b1 sbt-C)
          ;; b1 in C, a1 not: symmetric
          (lambda ()
            (let ((ta (sbt-value! a1)) (tb (sbt-value! b1)))
              (have! (list '= ta tb)
                (lambda () (subst (list '= ta ha)) (subst (list '= tb hb)) (ass)))
              (dk-split! (inst*! sbt-L5 a1))
              (inst*! sbt-L2 b1)
              (have! (list 'IN a1 sbt-C)
                (lambda ()
                  (subst (list '= a1 (list 'g ta)))
                  (subst (list '= ta tb))
                  (ass)))
              (ai (list 'NOT (list 'IN a1 sbt-C)))))
          ;; neither in C: a1 = g(G a1) = g(G b1) = b1
          (lambda ()
            (let ((ta (sbt-value! a1)) (tb (sbt-value! b1)))
              (have! (list '= ta tb)
                (lambda () (subst (list '= ta ha)) (subst (list '= tb hb)) (ass)))
              (dk-split! (inst*! sbt-L5 a1))
              (dk-split! (inst*! sbt-L5 b1))
              (subst (list '= a1 (list 'g ta)))
              (subst (list '= b1 (list 'g tb)))
              (subst (list '= ta tb))
              (rfl))))))))

(define (sbt-surj!)
  (let* ((landed (dk-peel!))
         (w (sbt-var-in landed 'B)))
    (use-em (sbt-fC w)
      ;; w = f(c), c in C: h(c) = f(c) = w
      (lambda ()
        (let* ((c (dk-skolem! (dk-pick (lambda (x) (alpha-equiv? x (sbt-fC w))) "w in f[C]"))))
          (inst*! sbt-L3 c)
          (inst*! sbt-V1 c)
          (witness! c
            (lambda ()
              (both! (lambda () (ass))
                     (lambda () (subst (list '= (list sbt-h c) (list 'f c))) (ass)))))))
      ;; otherwise g(w) notin C, and h(g w) = G(g w) = w
      (lambda ()
        (let* ((gw (list 'g w))
               (G (sbt-G gw)))
          (inst*! sbt-L6 w)                                ; (NOT (IN gw C))
          (sbt-type-g! w)                                  ; (IN gw A)
          (inst*! sbt-V2 gw)                               ; h(gw) = G
          (dk-split! (inst*! sbt-L5 gw))                   ; G in B, g(G) = g(w)
          (inst*! sbt-g-inj G w)                           ; G = w
          (witness! gw
            (lambda ()
              (both! (lambda () (ass))
                     (lambda () (subst (list '= (list sbt-h gw) G)) (ass))))))))))

(both! sbt-fun!
       (lambda () (both! sbt-inj! sbt-surj!)))
(sbt-qed! 'schroeder-bernstein)
(topic! 'schroeder-bernstein 'constructions)

;;; ---- card-bijection-invariant -----------------------------------------
;;;
;;;   card-bijection-invariant   A, B in SET, h in BIJECTION(A, B)  =>  CARD(A) = CARD(B)
;;;
;;; For ANY sets, finite or not (card-bijection-eq, theorem-library/rake-algebra3,
;;; is the finite case, guarded by CARD(dm) in NN).  With al the ordinal of
;;; card-body-exists for A, the description's body holds of (B, al): the
;;; existence clause by composing h^-1 with A's bijection onto S(al), the
;;; leastness clause because a bijection B -> S(beta) composed with h would be
;;; one A -> S(beta).  card-from-body then computes both cardinals as al.
;;;
;;; Further cited: card-body-exists (theorem-library/rake-ord-pigeonhole),
;;; card-from-body (theorem-library/card-finite), inverse-bij-is-bijection
;;; (theorem-library/rake-inverse-bij), bijection-compose
;;; (theorem-library/rake-analysis2).

(define (sbt-body S al)
  (list 'AND (list 'IN al 'ORD)
    (list 'AND (list 'FORSOME 'phi (list 'IN 'phi (list 'BIJECTION S (list 'ORD-SEGMENT al))))
      (list 'FORALL 'beta
        (list 'IMPLIES (list 'ORD-LT 'beta al)
          (list 'NOT (list 'FORSOME 'psi
                       (list 'IN 'psi (list 'BIJECTION S (list 'ORD-SEGMENT 'beta))))))))))

(sp (make-wff
     '(FORALL A (FORALL B (FORALL h
        (IMPLIES (IN A SET)
          (IMPLIES (IN B SET)
            (IMPLIES (IN h (BIJECTION A B))
              (= (CARD A) (CARD B))))))))))
(dk-peel!)
(dk-fact! 'inverse-bij-is-bijection 'A 'B 'h)              ; h^-1 in BIJECTION(B, A)
(define sbt-cb-inv '(INVERSE-BIJ h A B))
(dk-fact! 'card-body-exists 'A)
(define sbt-cb-al (dk-skolem! (list 'FORSOME 'al (sbt-body 'A 'al))))
(define sbt-cb-seg (list 'ORD-SEGMENT sbt-cb-al))
(define sbt-cb-least
  (dk-pick (lambda (f) (and (dk-head-is? f 'FORALL)
                            (dk-contains? f '(BIJECTION A (ORD-SEGMENT beta)))))
           "A's leastness clause"))
(have! (sbt-body 'A sbt-cb-al) (lambda () (dk-conj-close! (lambda () (ass)))))
(have! (sbt-body 'B sbt-cb-al)
  (lambda ()
    (both!
     (lambda () (ass))
     (lambda ()
       (both!
        ;; existence: phi o h^-1 : B -> S(al)
        (lambda ()
          (let* ((phi (dk-skolem! (dk-pick (lambda (f) (and (dk-head-is? f 'FORSOME)
                                                           (dk-contains? f (list 'BIJECTION 'A sbt-cb-seg))))
                                          "A ~ S(al)"))))
            (have! (list 'AND (list 'IN sbt-cb-inv '(BIJECTION B A))
                              (list 'IN phi (list 'BIJECTION 'A sbt-cb-seg)))
              (lambda () (dk-conj-close! (lambda () (ass)))))
            (let ((comp (dk-fact! 'bijection-compose 'B 'A sbt-cb-seg sbt-cb-inv phi)))
              (witness! (cadr comp) (lambda () (ass))))))
        ;; leastness: psi : B -> S(beta) gives psi o h : A -> S(beta)
        (lambda ()
          (let* ((landed (dk-peel!))
                 (lt (car (filter (lambda (f) (dk-head-is? f 'ORD-LT)) landed)))
                 (bet (cadr lt)))
            (di)                                           ; assume such a psi
            (let* ((psi (dk-skolem! (dk-pick (lambda (f) (and (dk-head-is? f 'FORSOME)
                                                             (dk-contains? f 'B)
                                                             (dk-contains? f bet)))
                                            "B ~ S(beta)")))
                   (segb (list 'ORD-SEGMENT bet)))
              (have! (list 'AND (list 'IN 'h '(BIJECTION A B))
                                (list 'IN psi (list 'BIJECTION 'B segb)))
                (lambda () (dk-conj-close! (lambda () (ass)))))
              (let ((comp (dk-fact! 'bijection-compose 'A 'B segb 'h psi))
                    (neg (inst*! sbt-cb-least bet)))
                (have! (cadr neg)
                  (lambda () (witness! (cadr comp) (lambda () (ass)))))
                (ai neg))))))))))
(dk-fact! 'card-from-body 'A sbt-cb-al)                    ; CARD(A) = al
(dk-fact! 'card-from-body 'B sbt-cb-al)                    ; CARD(B) = al
(subst (list '= '(CARD A) sbt-cb-al))
(subst (list '= '(CARD B) sbt-cb-al))
(rfl)
(sbt-qed! 'card-bijection-invariant)
(topic! 'card-bijection-invariant 'constructions)

;;; ---- schroeder-bernstein-card -----------------------------------------

(sp (make-wff
     '(FORALL A (FORALL B
        (IMPLIES (IN A SET)
          (IMPLIES (IN B SET)
            (FORALL f
              (IMPLIES (IN f (INJECTION A B))
                (FORALL g
                  (IMPLIES (IN g (INJECTION B A))
                    (= (CARD A) (CARD B))))))))))))
(dk-peel!)
(let ((hv (dk-skolem! (dk-fact! 'schroeder-bernstein 'A 'B 'f 'g))))
  (dk-fact! 'card-bijection-invariant 'A 'B hv)
  (ass))
(sbt-qed! 'schroeder-bernstein-card)
(topic! 'schroeder-bernstein-card 'constructions)
