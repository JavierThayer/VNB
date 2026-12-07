;;; card-small.scm -- small cardinals: two or three distinct members against 2 <= / 3 <= CARD,
;;; the sets with at most one member, singletons named by any member, and the finite union
;;; of finite sets.  Generic lemmas of the core library (Sylvester-Gallai port, batch 0, gaps
;;; G2 and G3 of scratchpad/sylvester/MAP.md).  Helper prefix: csm-.
;;;
;;;   singleton-member-eq   forall s, a.  a in SET => forall b.
;;;                           s = {a} => b in s => s = {b}
;;;   card-at-most-one-nn   forall s.  s in SET => (forall a in s. forall b in s. a = b)
;;;                           => CARD(s) in NN
;;;   card-two-elements     forall s.  s in SET => CARD(s) in NN => 2 <= CARD(s)
;;;                           => exists a in s. exists b in s. a /= b
;;;   card-three-elements   the same with 3, three pairwise distinct members
;;;   card-two-le           forall s.  s in SET => CARD(s) in NN => forall a in s. forall b in s.
;;;                           a /= b => 2 <= CARD(s)
;;;   card-three-le         the same with three pairwise distinct members and 3
;;;   bu-finite             forall ii.  ii in SET => CARD(ii) in NN => forall af.
;;;                           (forall i in ii. af(i) in SET and CARD(af(i)) in NN)
;;;                           => BIG-UNION(w, ii, af(w)) in SET and its CARD in NN
;;;
;;; ({a} is PAIR(a, a).)  bu-finite concludes the sethood of the union beside its finiteness:
;;; every citer that goes on to card-subset-nn or card-union-nn needs both.
;;;
;;; THE PROOFS.
;;;   card-two/three-elements: card-finite-bij enumerates s by phi : ORD-SEGMENT(CARD s) -> s,
;;;     a bijection (bijection-membership-iff, definitional); 0, 1 (, 2) lie in the segment by
;;;     seg-mem-lt and 2 <= CARD s (3 <= CARD s) through `ineq'; the members are phi(0), phi(1)
;;;     (, phi(2)), distinct by injectivity and `arith' on the numerals.
;;;   card-two/three-le: {a} u {b} is MAKE-SET([a, b]) (makeset2-split), of cardinal 2
;;;     (card-pair); adding c, not in it, gives cardinal succ_ORD 2 = 3 (card-insert,
;;;     ord-succ-nn); the union is a subset of s, so card-subset-mono.
;;;   card-at-most-one-nn: excluded middle on "s has a member k": then s is a subset of {k}
;;;     (card-singleton), else of EMPTY-SET (card-empty); card-subset-nn either way.
;;;   singleton-member-eq: b in {a} gives b = a (pair-self-eq).
;;;   bu-finite: the proof of bu-finite-nn (meta-syntax-laws.scm) with the class property
;;;     "a set with a finite union" in place of "a finite subset of NN": finite-set-induction
;;;     at the subsets of ii whose union is a finite set; the step adds an index x and
;;;     rewrites the union over S u {x} as BU(S) u af(x) (class-extensionality), finite by
;;;     card-union-nn.
;;;
;;; Every theorem bills `modulo 0'; the oracles are `arith' (ground numerals) and `ineq'
;;; (2 <= n gives 0 < n, 1 < n).  Nothing is asserted, stamped or warranted.
;;;
;;; LOAD WINDOW: after makeset-basics (card-pair, makeset2-split), card-subset-nn,
;;; card-inequalities (card-subset-mono, card-union-nn), card-laws (card-insert,
;;; card-finite-bij), card-singleton-proof, ord-segment-arith (seg-mem-lt), fun-apply-type-proof
;;; (fun-apply-type-c) and pair-self-cartesian3 (pair-self-eq, pair-self-member), the latest.

;;; -----------------------------------------------------------------------
;;; helpers (prefix csm-)

;; With (IN z CLS) in context, CLS built from UNION and PAIR(p, p) with every such p in TARGET
;; and in SET: close the goal (IN z TARGET).
(define (csm-in-from! z cls target)
  (if (dk-head-is? cls 'UNION)
      (dk-meta-or-each! (dk-meta-union-open! `(IN ,z ,cls))
        (lambda (d) (csm-in-from! z (caddr d) target)))
      (let ((p (cadr cls)))
        (fact 'pair-self-eq p z)
        (subst `(= ,z ,p))
        (ass))))

;; The goal (SUBSET CLS TARGET), CLS as above.
(define (csm-subset! cls target)
  (mac 'subset-def)
  (dk-peel!)
  (csm-in-from! (cadr (dk-goal)) cls target))

;; X, S sets, CARD(X) in NN in context; the goal (IN (CARD S) NN).  THUNK, given z, proves
;; (IN z X) from (IN z S).
(define (csm-finite-sub! xx ss thunk)
  (let ((univ `(FORALL csz_ (IMPLIES (IN csz_ ,ss) (IN csz_ ,xx)))))
    (dk-have! univ
      (lambda ()
        (let ((mem (find-first (lambda (f) (and (dk-head-is? f 'IN) (equal? (caddr f) ss))) (dk-peel!))))
          (thunk (cadr mem)))))
    (dk-meta-and! `(IN ,xx SET) `(IN (CARD ,xx) NN))
    (dk-meta-and! `(IN ,ss SET) univ)
    (dk-cite! 'card-subset-nn xx ss)
    (ass)))

;; s in SET and CARD(s) in NN in context: enumerate s by card-finite-bij; return
;; (phi segment injectivity), with (IN phi (FUN segment s)) in context.
(define (csm-enumerate! sv)
  (dk-meta-and! `(IN ,sv SET) `(IN (CARD ,sv) NN))
  (let* ((ex   (dk-cite! 'card-finite-bij sv))
         (ph   (dk-skolem! ex))
         (seg  `(ORD-SEGMENT (CARD ,sv)))
         (bij  `(IN ,ph (BIJECTION ,seg ,sv)))
         (iff  (dk-cite! 'bijection-membership-iff seg sv ph))
         (conj (caddr iff)))
    (dk-have! conj (lambda () (dk-meta-keep-prop! iff bij)))
    (dk-split-all! (list conj))
    (let ((inj (dk-pick (lambda (f) (and (dk-head-is? f 'FORALL) (dk-contains? f ph) (not (dk-contains? f 'FORSOME))))
                        "the injectivity of the enumeration")))
      (list ph seg inj))))

;; The numeral J in NN, J < CARD(s) from the bound `(<= ,bound (CARD s))', J in the segment,
;; phi(J) in s.
(define (csm-point! ph seg sv j bound)
  (let ((n `(CARD ,sv)))
    (if (not (dk-asm? `(IN ,n RR))) (dk-cite! 'nn-in-rr n))
    (dk-have! `(IN ,j NN) (lambda () (from-context!)))
    (dk-have! `(< ,j ,n) (lambda () (dk-ineq! `(<= ,bound ,n) `(IN ,n RR))))
    (let ((iff (dk-cite! 'seg-mem-lt n j)))
      (dk-have! `(IN ,j ,seg) (lambda () (dk-meta-keep-prop! iff `(< ,j ,n)))))
    (dk-cite! 'fun-apply-type-c ph seg sv j)))

;; phi(I) /= phi(J) for distinct numerals I, J in the segment.
(define (csm-distinct! ph inj i j)
  (dk-have! `(NOT (= (,ph ,i) (,ph ,j)))
    (lambda ()
      (di)
      (dk-apply! inj i j)
      (dk-have! `(NOT (= ,i ,j)) (lambda () (arith)))
      (ai `(NOT (= ,i ,j))))))

;; The goal a tower of FORSOMEs and ANDs: instantiate the FORSOMEs at TERMS in order, close
;; every conjunct from context.
(define (csm-witness! terms)
  (ew (car terms))
  (dk-conj-close!
    (lambda ()
      (if (dk-head-is? (dk-goal) 'FORSOME)
          (csm-witness! (cdr terms))
          (ass)))))

;;; =======================================================================
;;; singleton-member-eq

(sp (make-wff '(FORALL s (FORALL a (IMPLIES (IN a SET) (FORALL b
   (IMPLIES (= s (PAIR a a)) (IMPLIES (IN b s) (= s (PAIR b b))))))))))
(let* ((landed (dk-peel!))
       (g   (dk-goal))                                 ; (= s (PAIR b b))
       (sv  (cadr g))
       (bv  (cadr (caddr g)))
       (eqn (find-first (lambda (f) (dk-head-is? f '=)) landed))
       (av  (cadr (caddr eqn))))
  (dk-rewrite-h! `(IN ,bv ,sv) sv `(PAIR ,av ,av))
  (fact 'pair-self-eq av bv)
  (subst `(= ,sv (PAIR ,av ,av)))
  (subst `(= ,bv ,av))
  (rfl))
(qed 'singleton-member-eq)

;;; =======================================================================
;;; card-at-most-one-nn

(sp (make-wff '(FORALL s (IMPLIES (IN s SET)
   (IMPLIES (FORALL a (IMPLIES (IN a s) (FORALL b (IMPLIES (IN b s) (= a b)))))
     (IN (CARD s) NN))))))
(let* ((landed (dk-peel!))
       (sv  (cadr (cadr (dk-goal))))                    ; (IN (CARD s) NN)
       (hu  (find-first (lambda (f) (dk-head-is? f 'FORALL)) landed))
       (ne  `(FORSOME csk_ (IN csk_ ,sv))))
  (use-em ne
    ;; s has a member k: s is a subset of {k}
    (lambda ()
      (let ((k (dk-skolem! ne)))
        (fact 'membership-implies-sethood k sv)
        (dk-meta-and! `(IN ,k SET) `(IN ,k SET))
        (fact 'pairing k k)
        (fact 'card-singleton k)
        (fact 'nn-zero-in)
        (fact 'nn-succ-closed 0)
        (dk-have! `(IN (CARD (PAIR ,k ,k)) NN)
          (lambda () (subst `(= (CARD (PAIR ,k ,k)) (succ 0))) (ass)))
        (csm-finite-sub! `(PAIR ,k ,k) sv
          (lambda (z)
            (dk-apply! hu z k)
            (subst `(= ,z ,k))
            (fact 'pair-self-member k)
            (ass)))))
    ;; s has no member: s is a subset of EMPTY-SET
    (lambda ()
      (fact 'empty-set-is-set)
      (fact 'card-empty)
      (fact 'nn-zero-in)
      (dk-have! '(IN (CARD EMPTY-SET) NN)
        (lambda () (subst '(= (CARD EMPTY-SET) 0)) (ass)))
      (csm-finite-sub! 'EMPTY-SET sv
        (lambda (z)
          (dk-have! ne (lambda () (ew z) (ass)))
          (ai `(NOT ,ne)))))))
(qed 'card-at-most-one-nn)

;;; =======================================================================
;;; card-two-elements

(sp (make-wff '(FORALL s (IMPLIES (IN s SET) (IMPLIES (IN (CARD s) NN) (IMPLIES (<= 2 (CARD s))
   (FORSOME a (AND (IN a s) (FORSOME b (AND (IN b s) (NOT (= a b))))))))))))
(dk-peel!)
(let* ((sv  (caddr (cadr (caddr (dk-goal)))))          ; (FORSOME a (AND (IN a s) ...))
       (en  (csm-enumerate! sv))
       (ph  (car en)) (seg (cadr en)) (inj (caddr en)))
  (csm-point! ph seg sv 0 2)
  (csm-point! ph seg sv 1 2)
  (csm-distinct! ph inj 0 1)
  (csm-witness! (list `(,ph 0) `(,ph 1))))
(qed 'card-two-elements)

;;; =======================================================================
;;; card-three-elements

(sp (make-wff '(FORALL s (IMPLIES (IN s SET) (IMPLIES (IN (CARD s) NN) (IMPLIES (<= 3 (CARD s))
   (FORSOME a (AND (IN a s) (FORSOME b (AND (IN b s) (FORSOME c (AND (IN c s)
     (AND (NOT (= a b)) (AND (NOT (= a c)) (NOT (= b c))))))))))))))))
(dk-peel!)
(let* ((sv  (caddr (cadr (caddr (dk-goal)))))
       (en  (csm-enumerate! sv))
       (ph  (car en)) (seg (cadr en)) (inj (caddr en)))
  (csm-point! ph seg sv 0 3)
  (csm-point! ph seg sv 1 3)
  (csm-point! ph seg sv 2 3)
  (csm-distinct! ph inj 0 1)
  (csm-distinct! ph inj 0 2)
  (csm-distinct! ph inj 1 2)
  (csm-witness! (list `(,ph 0) `(,ph 1) `(,ph 2))))
(qed 'card-three-elements)

;;; =======================================================================
;;; card-two-le

;; a, b distinct sets in context: land (= (CARD {a} u {b}) 2); return {a} u {b}.
(define (csm-pair-card! av bv)
  (let ((u  `(UNION (PAIR ,av ,av) (PAIR ,bv ,bv)))
        (ms `(MAKE-SET (LIST ,av ,bv))))
    (dk-cite! 'card-pair av bv)
    (dk-cite! 'makeset2-split av bv)
    (dk-have! `(= (CARD ,u) 2) (lambda () (subst `(= ,u ,ms)) (ass)))
    u))

(sp (make-wff '(FORALL s (IMPLIES (IN s SET) (IMPLIES (IN (CARD s) NN)
   (FORALL a (IMPLIES (IN a s) (FORALL b (IMPLIES (IN b s)
     (IMPLIES (NOT (= a b)) (<= 2 (CARD s))))))))))))
(let* ((landed (dk-peel!))
       (sv  (cadr (caddr (dk-goal))))                   ; (<= 2 (CARD s))
       (ins (filter (lambda (f) (and (dk-head-is? f 'IN) (equal? (caddr f) sv))) landed))
       (av  (cadr (car ins)))                           ; the typings land in binder order
       (bv  (cadr (cadr ins))))
  (fact 'membership-implies-sethood av sv)
  (fact 'membership-implies-sethood bv sv)
  (let ((u (csm-pair-card! av bv)))
    (dk-have! `(SUBSET ,u ,sv) (lambda () (csm-subset! u sv)))
    (let ((le (dk-cite! 'card-subset-mono sv u)))
      (dk-rewrite-h! le `(CARD ,u) 2)
      (ass))))
(qed 'card-two-le)

;;; =======================================================================
;;; card-three-le

(sp (make-wff '(FORALL s (IMPLIES (IN s SET) (IMPLIES (IN (CARD s) NN)
   (FORALL a (IMPLIES (IN a s) (FORALL b (IMPLIES (IN b s) (FORALL c (IMPLIES (IN c s)
     (IMPLIES (NOT (= a b)) (IMPLIES (NOT (= a c)) (IMPLIES (NOT (= b c))
       (<= 3 (CARD s))))))))))))))))
(let* ((landed (dk-peel!))
       (sv  (cadr (caddr (dk-goal))))                   ; (<= 3 (CARD s))
       (ins (filter (lambda (f) (and (dk-head-is? f 'IN) (equal? (caddr f) sv))) landed))
       (av  (cadr (car ins)))                           ; the typings land in binder order
       (bv  (cadr (cadr ins)))
       (cv  (cadr (caddr ins))))
  (fact 'membership-implies-sethood av sv)
  (fact 'membership-implies-sethood bv sv)
  (fact 'membership-implies-sethood cv sv)
  (let* ((u  (csm-pair-card! av bv))
         (u3 `(UNION ,u (PAIR ,cv ,cv))))
    ;; {a} u {b} is a set of cardinal 2 not containing c
    (dk-meta-and! `(IN ,av SET) `(IN ,av SET))
    (fact 'pairing av av)
    (dk-meta-and! `(IN ,bv SET) `(IN ,bv SET))
    (fact 'pairing bv bv)
    (dk-meta-and! `(IN (PAIR ,av ,av) SET) `(IN (PAIR ,bv ,bv) SET))
    (fact 'union-set-closure `(PAIR ,av ,av) `(PAIR ,bv ,bv))
    (dk-have! `(IN (CARD ,u) NN) (lambda () (subst `(= (CARD ,u) 2)) (from-context!)))
    (dk-have! `(NOT (IN ,cv ,u))
      (lambda ()
        (di)
        (dk-meta-or-each! (dk-meta-union-open! `(IN ,cv ,u))
          (lambda (d)
            (let ((p (cadr (caddr d))))
              (fact 'pair-self-eq p cv)
              (dk-have! `(= ,p ,cv) (lambda () (subst `(= ,cv ,p)) (rfl)))
              (ai `(NOT (= ,p ,cv))))))))
    (dk-meta-and! `(IN ,cv SET) `(NOT (IN ,cv ,u)))
    (dk-cite! 'card-insert u cv)
    (dk-have! '(IN 2 NN) (lambda () (from-context!)))
    (dk-cite! 'ord-succ-nn 2)
    (dk-have! `(= (CARD ,u3) 3)
      (lambda ()
        (subst `(= (CARD ,u3) (succ_ORD (CARD ,u))))
        (subst `(= (CARD ,u) 2))
        (subst '(= (succ_ORD 2) (succ 2)))
        (arith)))
    (dk-have! `(SUBSET ,u3 ,sv) (lambda () (csm-subset! u3 sv)))
    (let ((le (dk-cite! 'card-subset-mono sv u3)))
      (dk-rewrite-h! le `(CARD ,u3) 3)
      (ass))))
(qed 'card-three-le)

;;; =======================================================================
;;; bu-finite

;; P(EMPTY-SET), P(x) = "x in SET and CARD(x) in NN", proved on the focus goal.
(define (csm-p-empty!)
  (dk-conj-close!
    (lambda ()
      (if (equal? (dk-goal) '(IN EMPTY-SET SET))
          (begin (fact 'empty-set-is-set) (ass))
          (begin (fact 'card-empty) (subst '(= (CARD EMPTY-SET) 0)) (fact 'nn-zero-in) (ass))))))

;; P(UNION A B) on the focus goal, from P(A) and P(B) in the context.
(define (csm-p-union! a b)
  (dk-conj-close!
    (lambda ()
      (if (dk-head-is? (cadr (dk-goal)) 'CARD)
          (begin (fact 'card-union-nn a b) (ass))
          (begin (dk-meta-and! `(IN ,a SET) `(IN ,b SET)) (fact 'union-set-closure a b) (ass))))))

;; (SUBSET A B) in context: land and return the universal (FORALL v (IMPLIES (IN v A) (IN v B))).
(define (csm-subset-univ! a b)
  (fact 'subset-def a b)
  (let* ((iff (iff-for `(SUBSET ,a ,b))) (u (caddr iff)))
    (dk-have! u (lambda () (dk-meta-keep-prop! iff `(SUBSET ,a ,b))))
    u))

;; the goal (SUBSET A B): THUNK runs on the leaf (IN v B) with (IN v A) in context, v passed.
(define (csm-subset-intro! thunk)
  (mac 'subset-def)
  (dk-peel!)
  (thunk (cadr (dk-goal))))

;; the goal (IN z (UNION A B)) with (IN z A) or (IN z B) in context.
(define (csm-union-in! z a b)
  (let ((side (if (dk-asm? `(IN ,z ,a)) `(IN ,z ,a) `(IN ,z ,b))))
    (fact 'union-membership a b z)
    (dk-meta-keep-prop! (iff-for `(IN ,z (UNION ,a ,b))) side)))

(define (csm-finset x) `(AND (IN ,x SET) (IN (CARD ,x) NN)))

(sp (make-wff '(FORALL ii (IMPLIES (IN ii SET) (IMPLIES (IN (CARD ii) NN) (FORALL af
   (IMPLIES (FORALL i_ (IMPLIES (IN i_ ii) (AND (IN (af i_) SET) (IN (CARD (af i_)) NN))))
     (AND (IN (BIG-UNION csw_ ii (af csw_)) SET)
          (IN (CARD (BIG-UNION csw_ ii (af csw_))) NN)))))))))
(let* ((landed (dk-peel!))
       (hf (or (find-first (lambda (f) (dk-head-is? f 'FORALL)) landed) (error "bu-finite: no family hypothesis")))
       (bu0 (cadr (cadr (dk-goal))))
       (ds (caddr bu0)) (ff (car (cadddr bu0)))
       (bu-of (lambda (s) `(BIG-UNION csw_ ,s (,ff csw_))))
       (cls `(SEP css_ SET (IMPLIES (SUBSET css_ ,ds) ,(csm-finset (bu-of 'css_)))))
       (ind0 (lookup-theorem 'finite-set-induction))
       (ind (subst-free (quantifier-var ind0) cls (quantifier-body ind0)))
       (prem (cadr ind))
       (h-base (cadr prem))
       (h-step (caddr prem)))
  ;; base: the union over the empty index set is empty
  (dk-have! h-base
    (lambda ()
      (in-sep! (lambda () (fact 'empty-set-is-set) (ass))
               (lambda ()
                 (di)
                 (let* ((b0 (bu-of 'EMPTY-SET))
                        (eqn `(= ,b0 EMPTY-SET)))
                   (dk-have! eqn
                     (lambda ()
                       (let ((univ `(FORALL csx_ (IFF (IN csx_ ,b0) (IN csx_ EMPTY-SET)))))
                         (dk-have! univ
                           (lambda ()
                             (dk-peel!)
                             (dk-iff! (lambda (g) (equal? (caddr g) 'EMPTY-SET))
                               (lambda ()
                                 (let* ((z (cadr (dk-goal)))
                                        (landed (dk-landed (lambda () (bu-me `(IN ,z ,b0)))))
                                        (wm (find-first (lambda (f) (and (dk-head-is? f 'IN) (equal? (caddr f) 'EMPTY-SET))) landed)))
                                   (ai (dk-cite! 'empty-set-has-no-members (cadr wm)))))
                               (lambda ()
                                 (ai (dk-cite! 'empty-set-has-no-members (cadr (dk-goal))))))))
                         (fact 'class-extensionality b0 'EMPTY-SET)
                         (ass))))
                   (subst eqn)
                   (csm-p-empty!))))))
  ;; step: add one index
  (dk-have! h-step
    (lambda ()
      (dk-peel!)
      (dk-split-all!)
      (let* ((g (dk-goal)) (u (cadr g)) (s (cadr u)) (pxx (caddr u)) (x (cadr pxx))
             (ih (begin (sep-me `(IN ,s ,cls))
                        (dk-pick (lambda (f) (and (dk-head-is? f 'IMPLIES) (equal? (cadr f) `(SUBSET ,s ,ds))))
                                 "the class property of s"))))
        (in-sep!
          (lambda ()
            (dk-meta-and! `(IN ,x SET) `(IN ,x SET))
            (fact 'pairing x x)
            (dk-meta-and! `(IN ,s SET) `(IN ,pxx SET))
            (fact 'union-set-closure s pxx)
            (ass))
          (lambda ()
            (di)
            (let ((uu (csm-subset-univ! u ds)))
              (fact 'pair-self-member x)
              (dk-have! `(IN ,x ,u) (lambda () (csm-union-in! x s pxx)))
              (dk-apply! uu x)
              (dk-have! `(SUBSET ,s ,ds)
                (lambda ()
                  (csm-subset-intro!
                    (lambda (v)
                      (dk-have! `(IN ,v ,u) (lambda () (csm-union-in! v s pxx)))
                      (dk-apply! uu v)
                      (ass)))))
              (detach! ih)
              (dk-split-all!)
              (dk-apply! hf x)
              (dk-split-all!)
              (let* ((bs (bu-of s)) (fx `(,ff ,x)) (bu (bu-of u))
                     (eqn `(= ,bu (UNION ,bs ,fx))))
                (dk-have! eqn
                  (lambda ()
                    (let ((univ `(FORALL csx_ (IFF (IN csx_ ,bu) (IN csx_ (UNION ,bs ,fx))))))
                      (dk-have! univ
                        (lambda ()
                          (dk-peel!)
                          (dk-iff! (lambda (g) (equal? (caddr g) `(UNION ,bs ,fx)))
                            (lambda ()
                              (let* ((z (cadr (dk-goal)))
                                     (landed (dk-landed (lambda () (bu-me `(IN ,z ,bu)))))
                                     (wm (find-first (lambda (f) (and (dk-head-is? f 'IN) (equal? (caddr f) u))) landed))
                                     (w (cadr wm)))
                                (dk-meta-or-each! (dk-meta-union-open! wm)
                                  (lambda (d)
                                    (if (equal? (caddr d) s)
                                        (begin
                                          (dk-have! `(IN ,z ,bs)
                                            (lambda () (dk-each-leaf! (lambda () (bu-mi w)) (lambda () (ass)))))
                                          (csm-union-in! z bs fx))
                                        (begin
                                          (fact 'pair-self-eq x w)
                                          (dk-have! `(IN ,z ,fx) (lambda () (subst `(= ,x ,w)) (ass)))
                                          (csm-union-in! z bs fx)))))))
                            (lambda ()
                              (let ((z (cadr (dk-goal))))
                                (dk-meta-or-each! (dk-meta-union-open! `(IN ,z (UNION ,bs ,fx)))
                                  (lambda (d)
                                    (if (equal? (caddr d) bs)
                                        (let* ((landed (dk-landed (lambda () (bu-me d))))
                                               (wm (find-first (lambda (f) (and (dk-head-is? f 'IN) (equal? (caddr f) s))) landed))
                                               (w (cadr wm)))
                                          (dk-each-leaf! (lambda () (bu-mi w))
                                            (lambda () (if (dk-asm? (dk-goal)) (ass) (csm-union-in! w s pxx)))))
                                        (dk-each-leaf! (lambda () (bu-mi x))
                                          (lambda () (if (dk-asm? (dk-goal)) (ass) (csm-union-in! x s pxx))))))))))))
                      (fact 'class-extensionality bu `(UNION ,bs ,fx))
                      (ass))))
                (subst eqn)
                (csm-p-union! bs fx))))))))
  (dk-have! prem (lambda () (dk-conj-close! (lambda () (ass)))))
  (let ((all (dk-cite! 'finite-set-induction cls)))
    (dk-meta-and! `(IN ,ds SET) `(IN (CARD ,ds) NN))
    (dk-apply! all ds)
    (sep-me `(IN ,ds ,cls))
    (fact 'subset-refl ds)
    (detach! (dk-pick (lambda (f) (and (dk-head-is? f 'IMPLIES) (equal? (cadr f) `(SUBSET ,ds ,ds))))
                      "the class property of the index set"))
    (dk-split-all!)
    (dk-conj-close! (lambda () (ass)))))
(qed 'bu-finite)

(for-each (lambda (n) (topic! n 'combinatorial))
          '(singleton-member-eq card-at-most-one-nn card-two-elements card-three-elements
            card-two-le card-three-le bu-finite))
