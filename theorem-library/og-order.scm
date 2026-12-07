;;; og-order.scm -- ordered geometry, part 2: order and Pasch.  Sylvester-Gallai port, batch B
;;; (scratchpad/sylvester/MAP.md 2.2).  Helper prefix: ogo-.
;;;
;;; Source: ~/imps/geometry/presentation.t, theories geometry-2, geometry-4 and geometry-5:
;;; nesting, other-nesting, empty-segment-lemma, nesting-2, extending, other-extending, the
;;; non-collinear family (non-collinear-between / -right / -left, non-collinear,
;;; non-equality-1, inequality-2, non-collinear-2, non-collinear-2-other),
;;; weak-pasch-ordered-lemma, weak-pasch-ordered, weak-pasch-other.  Every statement reads
;;;
;;;     forall([g], is-ordered-geometry(g) implies phi)
;;;
;;; with every point guarded `in pts(g)'.  Antecedents are curried.
;;;
;;; THE METHOD.  As in og-foundations.scm: each proof cites the instances of the axioms and
;;; lemmas that the IMPS proof applies (og-separates-or for a-point-separates-a-line-or,
;;; og-bet-anti-cyclic, og-bet-sym, og-weak-pasch, ...) and lets `prop' (propositional logic,
;;; no trust) do the case analysis of IMPS's direct-and-antecedent-inference-strategy.  The
;;; collinearity side goals that IMPS closes with `collinear-killer' / `inequality-killer'
;;; are closed by `dk-coll!' (driver-kit.scm), whose replay is recorded citations.
;;;
;;; THE EMPTY SEGMENT LEMMA has two proofs, declared alternatives under two names:
;;;   og-empty-segment      (the primary) one citation of finite-strict-minimal, at the
;;;                         relation "y lies between p and x" as a set of pairs, transitive
;;;                         by og-nesting-other, irreflexive by og-bet-distinct-23;
;;;   og-empty-segment-ind  finite-set-induction, the step adding a point, as the IMPS proof
;;;                         inducts on the cardinality (it removes a point; adding one is the
;;;                         same argument read the other way).

;;; =======================================================================
;;; helpers (prefix ogo-)

;; The geometry g of the hypothesis IS-ORDERED-GEOMETRY(g) in context.
(define (ogo--g)
  (cadr (dk-pick (lambda (f) (dk-head-is? f 'IS-ORDERED-GEOMETRY)) "IS-ORDERED-GEOMETRY(g)")))

;; Close the focus goal by propositional logic from the formulas FS alone (each in context).
(define (ogo--prop! . fs)
  (if (apply dk-only! fs) (prop)))

;; Cite each (THM ARG ...) of CITES in order; return the instances.
(define (ogo--cites! cites)
  (dk-map-ordered (lambda (c) (apply dk-cite! c)) cites))

;; Close the focus goal by `prop' from the hypotheses HYPS and the instances of CITES.
(define (ogo--close! hyps cites)
  (apply ogo--prop! (append hyps (ogo--cites! cites))))

;; The hypotheses a peel landed, without the point typings and the structure hypothesis.
(define (ogo--hyps landed)
  (filter (lambda (f) (not (or (dk-head-is? f 'IN) (dk-head-is? f 'IS-ORDERED-GEOMETRY)))) landed))

;; Peel the statement; return (g hyps p1 p2 ...), the points in binder order.
(define (ogo--open!)
  (let* ((landed (dk-peel!))
         (gg (ogo--g))
         (ps (dk-landed-vars landed (list 'PTS gg))))
    (cons gg (cons (ogo--hyps landed) ps))))

;; The cases P and not(P) of the current goal.
(define (ogo--case! p then-body else-body)
  (let ((node (proof-state-focus *ps*)))
    (dk-have-cases! (dk-goal) p then-body else-body)
    (if (not (sequent-node-grounded? node)) (dk-ass-on! node))))

;; An IFF instance in context, its left side in context: land the right side (split when a
;; conjunction) and return it.
(define (ogo--iff-out! iff)
  (let ((rhs (caddr iff)))
    (if (not (dk-asm? rhs))
        (begin (ai iff)
               (detach! (list 'IMPLIES (cadr iff) rhs))))
    (if (dk-head-is? rhs 'AND) (dk-split! rhs))
    rhs))

;; x in line-through(g, a, b) in context: land x in pts(g) and return the disjunction
;; x = a or (x = b or coll(a, b, x)).
(define (ogo--mem-out! gg a b x)
  (caddr (ogo--iff-out! (dk-cite! 'og-line-through-mem gg a b x))))

;; Run BODY in every case of the disjunctions ORS (each in context).
(define (ogo--cases! ors body)
  (if (null? ors)
      (body)
      (dk-or-each! (car ors) (lambda (d) (ogo--cases! (cdr ors) body)))))

;; F into the context: F itself when there, else proved by the collinearity search
;; (a collinearity, an inequality derived from one, a non-collinearity by contradiction, a
;; betweenness from its mirror).  Returns F.
(define (ogo--get! f)
  (if (not (dk-asm? f)) (dk-have! f (lambda () (dk-coll!))))
  f)

;; not(p = q) into the context by contradiction: assume p = q, and the search finds the
;; contradiction on the merged points (IMPS: non-equality-1 / inequality-2 / killer).
(define (ogo--neq! p q)
  (let ((f (list 'NOT (list '= p q))))
    (if (not (dk-asm? f)) (dk-have! f (lambda () (di) (dk-coll!))))
    f))

;; The point of an existential tower forsome([f in pts(g)], A and B) in context: skolemize,
;; split, return the point.
(define (ogo--obtain! ex) (dk-skolem! ex))

;; The goal a tower of FORSOMEs and ANDs: instantiate the FORSOMEs at TERMS in order, close
;; every conjunct by CLOSER.
(define (ogo--witness! terms closer)
  (ew (car terms))
  (dk-conj-close!
    (lambda ()
      (if (dk-head-is? (dk-goal) 'FORSOME)
          (ogo--witness! (cdr terms) closer)
          (closer)))))

;; (IN (PTS g) SET), from the structure hypothesis (opened on a lane).
(define (ogo--pts-set! gg)
  (let ((f (list 'IN (list 'PTS gg) 'SET)))
    (if (not (dk-asm? f))
        (dk-have! f (lambda ()
                      (mac-h 'is-ordered-geometry (list 'IS-ORDERED-GEOMETRY gg))
                      (dk-split-all!)
                      (ass))))
    f))

;; Reduce every NTH of a literal list in the goal.
(define (ogo--nth-goal!)
  (let loop ((k 0))
    (if (and (dk-contains? (dk-goal) 'NTH) (< k 8))
        (begin (nth-r) (loop (+ k 1))))))

;;; =======================================================================
;;; NESTING AND EXTENDING (IMPS geometry-4)

;; IMPS nesting.  a /= c (else bet(b, a, d) against anti-cyclic at bet(a, b, d)); then the
;; point separates the line twice -- c on the line through b, d (from a, by bet(b, c, d))
;; and b on the line through a, d (from c) -- and anti-cyclic kills the wrong halves.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([a in pts(g), b in pts(g), c in pts(g), d in pts(g)],
      is-between(g, a, b, d) implies is-between(g, b, c, d) implies is-between(g, a, c, d)))"))
(let* ((o (ogo--open!)) (gg (car o)) (a (caddr o)) (b (cadddr o)) (c (list-ref o 4)) (d (list-ref o 5))
       (babd `(IS-BETWEEN ,gg ,a ,b ,d))
       (bbcd `(IS-BETWEEN ,gg ,b ,c ,d)))
  (dk-have! `(NOT (= ,a ,c))
    (lambda ()
      (di)
      (let ((bbad (dk-rewrite-h! bbcd c a)))
        (ogo--close! (list babd bbad) `((og-bet-anti-cyclic ,gg ,a ,b ,d))))))
  (ogo--get! `(IS-COLLINEAR ,gg ,b ,d ,a))
  (ogo--get! `(IS-COLLINEAR ,gg ,a ,d ,c))
  (ogo--get! `(NOT (= ,c ,b)))
  (let* ((s1 (dk-cite! 'og-separates-or gg b d c a))     ; bet(b, c, a) or bet(a, c, d)
         (s2 (dk-cite! 'og-separates-or gg a d b c)))    ; bet(a, b, c) or bet(c, b, d)
    (ogo--close! (list s1 s2 babd bbcd)
                 `((og-bet-anti-cyclic ,gg ,b ,c ,a) (og-bet-sym ,gg ,a ,b ,c)
                   (og-bet-anti-cyclic ,gg ,b ,c ,d)))))
(qed 'og-nesting)

;; IMPS other-nesting: nesting read from the other end.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([a in pts(g), b in pts(g), c in pts(g), d in pts(g)],
      is-between(g, d, b, a) implies is-between(g, d, a, c) implies is-between(g, d, b, c)))"))
(let* ((o (ogo--open!)) (gg (car o)) (hs (cadr o))
       (a (caddr o)) (b (cadddr o)) (c (list-ref o 4)) (d (list-ref o 5)))
  (ogo--close! hs `((og-bet-sym ,gg ,d ,b ,a) (og-bet-sym ,gg ,d ,a ,c) (og-nesting ,gg ,c ,a ,b ,d)
                    (og-bet-sym ,gg ,d ,b ,c))))
(qed 'og-nesting-other)

;;; =======================================================================
;;; THE EMPTY SEGMENT LEMMA (IMPS empty-segment-lemma): a finite nonempty set of points has
;;; a member x such that no member lies between p and x.

;; The relation "y lies between p and x" as a set of pairs [y, x] of points.
(define (ogo--bet-rel gg p)
  (list 'SEP 'ogw_ (list 'CARTESIAN (list 'PTS gg) (list 'PTS gg))
        (list 'IS-BETWEEN gg p '(NTH 1 ogw_) '(NTH 2 ogw_))))

;; (IN (LIST u v) R) in context, R = (ogo--bet-rel g p): land u, v in pts(g) and
;; is-between(g, p, u, v); return the last.
(define (ogo--rel-out! gg m)
  (let* ((pb (dk-sep-parts! m))
         (bt (dk-nth-h! pb))
         (lst (cadr m))
         (pp (list 'PTS gg))
         (cp (dk-cite! 'pair-in-cartesian-parts pp pp (cadr lst) (caddr lst))))
    (if (dk-head-is? cp 'AND) (dk-split! cp))
    bt))

;; The goal (IN (LIST u v) R), u, v typed and is-between(g, p, u, v) in context.
(define (ogo--rel-in!)
  (let* ((g0 (dk-goal)) (lst (cadr g0)) (u (cadr lst)) (v (caddr lst))
         (pp (caddr (caddr (caddr g0)))))          ; (SEP w (CARTESIAN P P) ..): P
    (in-sep! (lambda () (dk-cite! 'pair-in-cartesian pp pp u v) (ass))
             (lambda () (ogo--nth-goal!) (ass)))))

;; The PRIMARY proof: finite-strict-minimal at that relation.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([p in pts(g), s], s subset pts(g) implies card(s) in nn implies forsome([w], w in s)
      implies forsome([x in s], forall([y in s], not(is-between(g, p, y, x))))))"))
(let* ((landed (dk-peel!))
       (gg (ogo--g))
       (pp (list 'PTS gg))
       (p (dk-landed-var landed pp))
       (s (cadr (dk-pick (lambda (f) (and (dk-head-is? f 'SUBSET) (equal? (caddr f) pp))) "s subset pts(g)")))
       (r (ogo--bet-rel gg p))
       (tr `(FORALL ogx_ (FORALL ogy_ (FORALL ogz_ (IMPLIES (IN (LIST ogx_ ogy_) ,r)
              (IMPLIES (IN (LIST ogy_ ogz_) ,r) (IN (LIST ogx_ ogz_) ,r)))))))
       (ir `(FORALL ogx_ (NOT (IN (LIST ogx_ ogx_) ,r)))))
  (ogo--pts-set! gg)
  (dk-cite! 'subclass-of-set-is-set s pp)
  ;; transitive: bet(p, x, y), bet(p, y, z) give bet(p, x, z) (og-nesting-other)
  (dk-have! tr
    (lambda ()
      (let* ((ms (dk-peel!))
             (g1 (dk-goal)) (x (cadr (cadr g1))) (z (caddr (cadr g1)))
             (m1 (find-first (lambda (f) (and (dk-head-is? f 'IN) (dk-head-is? (cadr f) 'LIST)
                                              (equal? (cadr (cadr f)) x))) ms))
             (y (caddr (cadr m1)))
             (m2 (list 'IN (list 'LIST y z) r)))
        (ogo--rel-out! gg m1)
        (ogo--rel-out! gg m2)
        (dk-cite! 'og-nesting-other gg y x z p)
        (ogo--rel-in!))))
  ;; irreflexive: bet(p, x, x) is against og-bet-distinct-23
  (dk-have! ir
    (lambda ()
      (dk-peel!)
      (let ((x (cadr (cadr (cadr (dk-goal))))))
        (di)
        (ogo--rel-out! gg (list 'IN (list 'LIST x x) r))
        (let ((ne (dk-cite! 'og-bet-distinct-23 gg p x x)))
          (dk-have! (list '= x x) (lambda () (rfl)))
          (ai ne)))))
  (let* ((ex (dk-cite! 'finite-strict-minimal r s))
         (m (dk-skolem! ex))
         (mins (dk-pick (lambda (f) (and (dk-head-is? f 'FORALL) (dk-contains? f m) (dk-contains? f r)))
                        "m minimal in s")))
    (dk-cite! 'subset-mem-fwd s pp m)
    (ogo--witness! (list m)
      (lambda ()
        (if (dk-asm? (dk-goal))
            (ass)
            (let* ((ys (dk-peel!))
                   (y (car (dk-landed-vars ys s))))
              (di)                                         ; bet(p, y, m); goal FALSITY
              (dk-cite! 'subset-mem-fwd s pp y)
              (let ((nm (dk-apply! mins y)))
                (dk-have! (cadr nm) (lambda () (ogo--rel-in!)))
                (ai nm))))))))
(qed 'og-empty-segment)

;; The SECOND proof, faithful to the IMPS induction: finite-set-induction at the class of the
;; sets t such that, when t is a nonempty set of points, some x in t has no member of t
;; between p and x.  The step adds a point x to s: if s is empty, x; else s has such an m0,
;; and either bet(p, x, m0) -- then x serves (a z of s between p and x would lie between p
;; and m0, og-nesting-other) -- or m0 still serves.

;; With (IN z (UNION S (PAIR x x))) and (IN x SET) in context: ON-S with (IN z S), ON-EQ
;; with (= z x).
(define (ogo--union-cases! z ss x on-s on-eq)
  (let* ((mem `(IN ,z (UNION ,ss (PAIR ,x ,x))))
         (o `(OR (IN ,z ,ss) (IN ,z (PAIR ,x ,x)))))
    (dk-have! o (lambda () (fact 'union-membership ss `(PAIR ,x ,x) z) (ogo--prop! (iff-for mem) mem)))
    (dk-each-leaf! (lambda () (ai o))
      (lambda ()
        (if (dk-asm? `(IN ,z ,ss))
            (on-s)
            (begin (fact 'pair-self-eq x z) (on-eq)))))))

;; The goal (IN v (UNION S (PAIR x x))) from (IN v S), or v = x with (IN x SET).
(define (ogo--union-in! v ss x)
  (let ((g `(IN ,v (UNION ,ss (PAIR ,x ,x)))))
    (fact 'union-membership ss `(PAIR ,x ,x) v)
    (if (dk-asm? `(IN ,v ,ss))
        (ogo--prop! (iff-for g) `(IN ,v ,ss))
        (begin (fact 'pair-self-member x)
               (ogo--prop! (iff-for g) `(IN ,x (PAIR ,x ,x)))))))

;; The class property at T.
(define (ogo--seg-prop gg p t)
  `(IMPLIES (SUBSET ,t (PTS ,gg))
     (IMPLIES (FORSOME ogw_ (IN ogw_ ,t))
       (FORSOME ogm_ (AND (IN ogm_ ,t)
         (FORALL ogy_ (IMPLIES (IN ogy_ ,t) (NOT (IS-BETWEEN ,gg ,p ogy_ ogm_)))))))))

;; The goal (FORALL y (IMPLIES (IN y UN) (NOT (IS-BETWEEN g p y m)))), UN = s1 u {x}:
;; peel, assume the betweenness, and run ON-S (y in s1) or ON-EQ (y = x) for FALSITY, each
;; given y.
(define (ogo--no-between! un s1 x on-s on-eq)
  (let* ((ys (dk-peel!))
         (y (car (dk-landed-vars ys un))))
    (di)
    (ogo--union-cases! y s1 x (lambda () (on-s y)) (lambda () (on-eq y)))))

(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([p in pts(g), s], s subset pts(g) implies card(s) in nn implies forsome([w], w in s)
      implies forsome([x in s], forall([y in s], not(is-between(g, p, y, x))))))"))
(let* ((landed (dk-peel!))
       (gg (ogo--g))
       (pp (list 'PTS gg))
       (p (dk-landed-var landed pp))
       (s (cadr (dk-pick (lambda (f) (and (dk-head-is? f 'SUBSET) (equal? (caddr f) pp))) "s subset pts(g)")))
       (cc `(COMP ogt_ ,(ogo--seg-prop gg p 'ogt_)))
       (ind0 (lookup-theorem 'finite-set-induction))
       (ind (subst-free (quantifier-var ind0) cc (quantifier-body ind0)))
       (prem (cadr ind))
       (h-base (cadr prem))
       (h-step (caddr prem)))
  ;; base: the empty set has no member
  (dk-have! h-base
    (lambda ()
      (dk-each-leaf! (lambda () (comp-mi))
        (lambda ()
          (if (dk-head-is? (dk-goal) 'IN)
              (begin (fact 'empty-set-is-set) (ass))
              (begin
                (di) (di)
                (let* ((ex (dk-pick (lambda (f) (and (dk-head-is? f 'FORSOME) (dk-contains? f 'EMPTY-SET)))
                                    "the member"))
                       (w (dk-skolem! ex)))
                  (fact 'empty-set-has-no-members w)
                  (ai `(NOT (IN ,w EMPTY-SET))))))))))
  ;; step: s1 finite in the class, x a new point
  (dk-have! h-step
    (lambda ()
      (dk-peel!)
      (dk-split-all!)
      (let* ((g1 (dk-goal))                                  ; (IN (UNION s1 (PAIR x x)) C)
             (un (cadr g1)) (s1 (cadr un)) (x (cadr (caddr un))))
        (comp-me `(IN ,s1 ,cc))
        (dk-each-leaf! (lambda () (comp-mi))
          (lambda ()
            (if (dk-head-is? (dk-goal) 'IN)
                ;; s1 u {x} is a set
                (begin
                  (dk-have-and! `(IN ,x SET) `(IN ,x SET))
                  (fact 'pairing x x)
                  (dk-have-and! `(IN ,s1 SET) `(IN (PAIR ,x ,x) SET))
                  (fact 'union-set-closure s1 `(PAIR ,x ,x))
                  (ass))
                ;; the property at s1 u {x}
                (begin
                  (di)                                       ; s1 u {x} subset pts(g)
                  (di)                                       ; it has a member
                  (let ((nonempty `(FORSOME ogw_ (IN ogw_ ,s1))))
                    ;; x in pts(g) and s1 subset pts(g)
                    (dk-have! `(IN ,x ,un) (lambda () (ogo--union-in! x s1 x)))
                    (dk-cite! 'subset-mem-fwd un pp x)
                    (dk-have! `(SUBSET ,s1 ,pp)
                      (lambda ()
                        (mac 'subset-def)
                        (let* ((zs (dk-peel!)) (z (car (dk-landed-vars zs s1))))
                          (dk-have! `(IN ,z ,un) (lambda () (ogo--union-in! z s1 x)))
                          (dk-cite! 'subset-mem-fwd un pp z)
                          (ass))))
                    (use-em nonempty
                      ;; s1 nonempty: its point m0
                      (lambda ()
                        (let* ((pS (dk-pick (lambda (f) (and (dk-head-is? f 'IMPLIES) (dk-head-is? (cadr f) 'SUBSET)
                                                             (equal? (cadr (cadr f)) s1)))
                                            "the property at s1"))
                               (ex (dk-apply! pS))
                               (m0 (dk-skolem! ex))
                               (mins (dk-pick (lambda (f) (and (dk-head-is? f 'FORALL) (dk-contains? f m0)
                                                               (dk-contains? f 'IS-BETWEEN)))
                                              "m0 minimal in s1")))
                          (dk-cite! 'subset-mem-fwd s1 pp m0)
                          (use-em `(IS-BETWEEN ,gg ,p ,x ,m0)
                            ;; bet(p, x, m0): x serves
                            (lambda ()
                              (ogo--witness! (list x)
                                (lambda ()
                                  (if (dk-head-is? (dk-goal) 'IN)
                                      (ass)
                                      (ogo--no-between! un s1 x
                                        (lambda (y)
                                          (dk-cite! 'subset-mem-fwd s1 pp y)
                                          (dk-cite! 'og-nesting-other gg x y m0 p)
                                          (ai (dk-apply! mins y)))
                                        (lambda (y)
                                          (let ((bxx (dk-rewrite-h! `(IS-BETWEEN ,gg ,p ,y ,x) y x)))
                                            (dk-have! `(= ,x ,x) (lambda () (rfl)))
                                            (ogo--close! (list bxx `(= ,x ,x))
                                                         `((og-bet-distinct-23 ,gg ,p ,x ,x))))))))))
                            ;; not bet(p, x, m0): m0 serves
                            (lambda ()
                              (ogo--witness! (list m0)
                                (lambda ()
                                  (if (dk-head-is? (dk-goal) 'IN)
                                      (ogo--union-in! m0 s1 x)
                                      (ogo--no-between! un s1 x
                                        (lambda (y) (ai (dk-apply! mins y)))
                                        (lambda (y)
                                          (let ((bxm (dk-rewrite-h! `(IS-BETWEEN ,gg ,p ,y ,m0) y x)))
                                            (ai `(NOT ,bxm))))))))))))
                      ;; s1 empty: x serves
                      (lambda ()
                        (ogo--witness! (list x)
                          (lambda ()
                            (if (dk-head-is? (dk-goal) 'IN)
                                (ass)
                                (ogo--no-between! un s1 x
                                  (lambda (y)
                                    (dk-have! nonempty (lambda () (ew y) (ass)))
                                    (ai `(NOT ,nonempty)))
                                  (lambda (y)
                                    (let ((bxx (dk-rewrite-h! `(IS-BETWEEN ,gg ,p ,y ,x) y x)))
                                      (dk-have! `(= ,x ,x) (lambda () (rfl)))
                                      (ogo--close! (list bxx `(= ,x ,x))
                                                   `((og-bet-distinct-23 ,gg ,p ,x ,x)))))))))))))))))))
  (dk-have! prem (lambda () (dk-conj-close! (lambda () (ass)))))
  (ogo--pts-set! gg)
  (dk-cite! 'subclass-of-set-is-set s pp)
  (dk-have-and! `(IN ,s SET) `(IN (CARD ,s) NN))
  (let* ((all (dk-cite! 'finite-set-induction cc))
         (ins (dk-apply! all s)))
    (comp-me ins)
    (dk-apply! (dk-pick (lambda (f) (and (dk-head-is? f 'IMPLIES) (dk-head-is? (cadr f) 'SUBSET)
                                         (equal? (cadr (cadr f)) s)))
                        "the property at s"))
    (ass)))
(qed 'og-empty-segment-ind)

;;; =======================================================================

;; IMPS nesting-2: c separates the line through a, d (b on it, by switching through a, c),
;; and bet(b, c, a) is against anti-cyclic at bet(a, b, c).
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([a in pts(g), b in pts(g), c in pts(g), d in pts(g)],
      not(b = d) implies is-between(g, a, b, c) implies is-between(g, a, c, d)
        implies is-between(g, b, c, d)))"))
(let* ((o (ogo--open!)) (gg (car o)) (hs (cadr o))
       (a (caddr o)) (b (cadddr o)) (c (list-ref o 4)) (d (list-ref o 5)))
  (ogo--get! `(IS-COLLINEAR ,gg ,d ,a ,b))
  (ogo--get! `(NOT (= ,b ,c)))
  (ogo--close! (append hs `((IS-COLLINEAR ,gg ,d ,a ,b) (NOT (= ,b ,c))))
               `((og-bet-sym ,gg ,a ,c ,d) (og-separates-or ,gg ,d ,a ,c ,b)
                    (og-bet-sym ,gg ,d ,c ,b) (og-bet-anti-cyclic ,gg ,b ,c ,a) (og-bet-sym ,gg ,a ,b ,c))))
(qed 'og-nesting-2)

;; IMPS extending: c separates the line through b, d (a on it, by switching through b, c).
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([a in pts(g), b in pts(g), c in pts(g), d in pts(g)],
      not(a = d) implies is-between(g, a, b, c) implies is-between(g, b, c, d)
        implies is-between(g, a, c, d)))"))
(let* ((o (ogo--open!)) (gg (car o)) (hs (cadr o))
       (a (caddr o)) (b (cadddr o)) (c (list-ref o 4)) (d (list-ref o 5)))
  (ogo--get! `(NOT (= ,a ,c)))
  (ogo--get! `(IS-COLLINEAR ,gg ,b ,d ,a))
  (ogo--close! hs `((og-separates-or ,gg ,b ,d ,c ,a) (og-bet-anti-cyclic ,gg ,b ,c ,a)
                    (og-bet-sym ,gg ,a ,b ,c))))
(qed 'og-extending)

;; IMPS other-extending: extending read from the other end.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([a in pts(g), b in pts(g), c in pts(g), d in pts(g)],
      not(a = d) implies is-between(g, a, b, c) implies is-between(g, b, c, d)
        implies is-between(g, a, b, d)))"))
(let* ((o (ogo--open!)) (gg (car o)) (hs (cadr o))
       (a (caddr o)) (b (cadddr o)) (c (list-ref o 4)) (d (list-ref o 5)))
  (ogo--close! hs `((neq-sym ,a ,d) (og-bet-sym ,gg ,a ,b ,c) (og-bet-sym ,gg ,b ,c ,d)
                    (og-extending ,gg ,d ,c ,b ,a) (og-bet-sym ,gg ,a ,b ,d))))
(qed 'og-extending-other)

;;; =======================================================================
;;; THE NON-COLLINEARITY FAMILY (IMPS geometry-2: "simple lemmas that are useful in working
;;; with Pasch").  x, y, z are three pairwise distinct non-collinear points throughout.

;; IMPS non-collinear-between / -right / -left: contrapose and collinear-killer.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([x in pts(g), y in pts(g), z in pts(g), p in pts(g)],
      not(x = y) implies not(x = z) implies not(y = z) implies not(is-collinear(g, x, y, z))
        implies is-between(g, x, p, y) implies not(is-collinear(g, p, y, z))))"))
(ogo--open!)
(dk-coll!)
(qed 'og-noncoll-between)

(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([x in pts(g), y in pts(g), z in pts(g), p in pts(g)],
      not(x = y) implies not(x = z) implies not(y = z) implies not(is-collinear(g, x, y, z))
        implies is-between(g, x, y, p) implies not(is-collinear(g, p, y, z))))"))
(ogo--open!)
(dk-coll!)
(qed 'og-noncoll-right)

(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([x in pts(g), y in pts(g), z in pts(g), p in pts(g)],
      not(x = y) implies not(x = z) implies not(y = z) implies not(is-collinear(g, x, y, z))
        implies is-between(g, y, x, p) implies not(is-collinear(g, p, y, z))))"))
(ogo--open!)
(dk-coll!)
(qed 'og-noncoll-left)

;; IMPS non-collinear: coll(x, y, p) unfolded into its three betweenness cases, one of the
;; three lemmas above per case.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([x in pts(g), y in pts(g), z in pts(g), p in pts(g)],
      not(x = y) implies not(x = z) implies not(y = z) implies not(is-collinear(g, x, y, z))
        implies is-collinear(g, x, y, p) implies not(is-collinear(g, p, y, z))))"))
(let* ((o (ogo--open!)) (gg (car o)) (hs (cadr o))
       (x (caddr o)) (y (cadddr o)) (z (list-ref o 4)) (p (list-ref o 5)))
  (ogo--close! (filter (lambda (f) (dk-head-is? f 'IS-COLLINEAR)) hs)
               `((og-coll-def ,gg ,x ,y ,p) (og-noncoll-right ,gg ,x ,y ,z ,p)
                 (og-noncoll-left ,gg ,x ,y ,z ,p) (og-noncoll-between ,gg ,x ,y ,z ,p))))
(qed 'og-noncoll)

;; IMPS non-equality-1: p = z would put z on the line through x, y.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([x in pts(g), y in pts(g), z in pts(g), p in pts(g)],
      not(x = y) implies not(x = z) implies not(y = z) implies not(is-collinear(g, x, y, z))
        implies is-collinear(g, x, y, p) implies not(p = z)))"))
(let* ((o (ogo--open!)) (gg (car o))
       (x (caddr o)) (y (cadddr o)) (z (list-ref o 4)) (p (list-ref o 5)))
  (di)                                                       ; p = z; goal FALSITY
  (dk-rewrite-h! `(IS-COLLINEAR ,gg ,x ,y ,p) p z)
  (ai `(NOT (IS-COLLINEAR ,gg ,x ,y ,z))))
(qed 'og-noncoll-neq)

;; IMPS inequality-2: p = q would lie on both lines through x, so x, y, z collinear
;; (switching-all-cases there; the search here).
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([x in pts(g), y in pts(g), z in pts(g), p in pts(g), q in pts(g)],
      not(x = y) implies not(x = z) implies not(y = z) implies not(is-collinear(g, x, y, z))
        implies is-collinear(g, x, y, p) implies is-collinear(g, x, z, q) implies not(p = q)))"))
(ogo--open!)
(di)                                                         ; p = q; goal FALSITY
(dk-coll!)
(qed 'og-noncoll-neq-2)

;; IMPS non-collinear-2: first p /= q (inequality-2), q /= y and p /= z (non-equality-1),
;; then coll(p, q, x) would give coll(p, q, y) and coll(p, q, z) and x, y, z collinear
;; (triple switching; the search here).
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([x in pts(g), y in pts(g), z in pts(g), p in pts(g), q in pts(g)],
      not(x = y) implies not(x = z) implies not(y = z) implies not(is-collinear(g, x, y, z))
        implies is-collinear(g, x, y, p) implies is-collinear(g, x, z, q)
        implies not(is-collinear(g, p, q, x))))"))
(let* ((o (ogo--open!)) (gg (car o))
       (x (caddr o)) (y (cadddr o)) (z (list-ref o 4)) (p (list-ref o 5)) (q (list-ref o 6)))
  (dk-cite! 'og-noncoll-neq-2 gg x y z p q)
  (ogo--get! `(NOT (= ,z ,y)))
  (ogo--get! `(NOT (IS-COLLINEAR ,gg ,x ,z ,y)))
  (dk-cite! 'og-noncoll-neq gg x z y q)
  (dk-cite! 'og-noncoll-neq gg x y z p)
  (dk-coll!))
(qed 'og-noncoll-2)

;; IMPS non-collinear-2-other: not coll(q, x, y) by non-collinear (through z), then
;; not coll(p, y, q) by non-collinear again (through x).
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([x in pts(g), y in pts(g), z in pts(g), p in pts(g), q in pts(g)],
      not(x = y) implies not(x = z) implies not(y = z) implies not(is-collinear(g, x, y, z))
        implies is-collinear(g, x, y, p) implies is-collinear(g, x, z, q)
        implies not(is-collinear(g, p, q, y))))"))
(let* ((o (ogo--open!)) (gg (car o))
       (x (caddr o)) (y (cadddr o)) (z (list-ref o 4)) (p (list-ref o 5)) (q (list-ref o 6)))
  (ogo--get! `(NOT (= ,z ,x)))
  (ogo--get! `(NOT (= ,z ,y)))
  (ogo--get! `(NOT (IS-COLLINEAR ,gg ,z ,x ,y)))
  (ogo--get! `(IS-COLLINEAR ,gg ,z ,x ,q))
  (dk-cite! 'og-noncoll gg z x y q)                          ; not coll(q, x, y)
  (ogo--get! `(NOT (= ,x ,q)))
  (ogo--neq! y q)
  (ogo--get! `(NOT (IS-COLLINEAR ,gg ,x ,y ,q)))
  (dk-cite! 'og-noncoll gg x y q p)                          ; not coll(p, y, q)
  (dk-coll!))
(qed 'og-noncoll-2-other)

;;; =======================================================================
;;; PASCH (IMPS geometry-5).  The axiom og-weak-pasch gives a point f on the line through
;;; d, e between a and b; the three theorems below say where f lies on that line.

;; IMPS weak-pasch-ordered-lemma: f does not lie between d and e.  Else weak Pasch in the
;; triangle d, c, e (with a beyond e and f between d and e) gives x on the line through
;; a, f between d and c; x is on the line through b, c and on the line through b, a, so
;; x = b (IMPS: intersection-of-les-with-common-first-point; the search here, by cases on
;; x = b), and bet(d, b, c) is against anti-cyclic at bet(b, c, d).
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([a in pts(g), b in pts(g), c in pts(g), d in pts(g), e in pts(g), f in pts(g)],
      is-between(g, a, f, b) implies is-between(g, a, e, c) implies is-between(g, b, c, d)
        implies not(is-collinear(g, a, b, c)) implies not(is-between(g, d, f, e))))"))
(let* ((o (ogo--open!)) (gg (car o))
       (a (caddr o)) (b (cadddr o)) (c (list-ref o 4)) (d (list-ref o 5)) (e (list-ref o 6))
       (f (list-ref o 7)))
  (di)                                                       ; bet(d, f, e); goal FALSITY
  ;; not coll(d, e, c): non-collinear-2 at x := c, y := b, z := a, p := d, q := e
  (for-each ogo--get! `((NOT (= ,c ,b)) (NOT (= ,c ,a)) (NOT (= ,b ,a))
                        (NOT (IS-COLLINEAR ,gg ,c ,b ,a)) (IS-COLLINEAR ,gg ,c ,b ,d)
                        (IS-COLLINEAR ,gg ,c ,a ,e)))
  (dk-cite! 'og-noncoll-2 gg c b a d e)
  ;; weak Pasch in d, c, e: x on the line through a, f, between d and c
  (for-each ogo--get! `((NOT (IS-COLLINEAR ,gg ,d ,c ,e)) (NOT (= ,d ,c)) (IS-BETWEEN ,gg ,c ,e ,a)))
  (let* ((x (ogo--obtain! (dk-cite! 'og-weak-pasch gg d c e a f)))
         (bdxc `(IS-BETWEEN ,gg ,d ,x ,c)))
    (ogo--case! `(= ,x ,b)
      (lambda ()
        (let ((bdbc (dk-rewrite-h! bdxc x b)))
          (ogo--close! (list bdbc `(IS-BETWEEN ,gg ,b ,c ,d))
                       `((og-bet-sym ,gg ,d ,b ,c) (og-bet-anti-cyclic ,gg ,b ,c ,d)))))
      (lambda ()
        (ogo--cases! (list (ogo--mem-out! gg a f x)) dk-coll!)))))
(qed 'og-weak-pasch-lemma)

;; IMPS weak-pasch-ordered: the point f of weak Pasch lies on the far side of e from d.  The
;; cases of f in line-through(d, e): f = d or f = e make a, b, c collinear; coll(d, e, f)
;; splits into bet(d, e, f) (the claim), bet(d, f, e) (against the lemma) and bet(e, d, f),
;; where weak Pasch in e, a, f gives x on the line through b, d between e and a, x must be c,
;; and bet(e, c, a) is against anti-cyclic at bet(a, e, c).
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([a in pts(g), b in pts(g), c in pts(g), d in pts(g), e in pts(g), f in pts(g)],
      not(is-collinear(g, a, b, c)) implies is-between(g, b, c, d) implies is-between(g, a, e, c)
        implies f in line-through(g, d, e) implies is-between(g, a, f, b)
        implies is-between(g, d, e, f)))"))
(let* ((o (ogo--open!)) (gg (car o))
       (a (caddr o)) (b (cadddr o)) (c (list-ref o 4)) (d (list-ref o 5)) (e (list-ref o 6))
       (f (list-ref o 7))
       (mem (ogo--mem-out! gg d e f)))
  (dk-or-each! mem
    (lambda (cs)
      (if (not (dk-head-is? cs 'IS-COLLINEAR))
          (dk-coll!)                                         ; f = d or f = e: a contradiction
          (let ((bets (ogo--iff-out! (dk-cite! 'og-coll-def gg d e f))))
            (dk-cite! 'og-weak-pasch-lemma gg a b c d e f)   ; not bet(d, f, e)
            (dk-or-each! bets
              (lambda (bt)
                (cond
                 ((equal? bt (dk-goal)) (ass))
                 ((equal? bt `(IS-BETWEEN ,gg ,d ,f ,e)) (ai `(NOT ,bt)))
                 (#t                                         ; bet(e, d, f)
                  ;; not coll(f, e, a): non-collinear-2 at x := a, y := b, z := c, p := f, q := e
                  (for-each ogo--get! `((NOT (= ,a ,b)) (NOT (= ,a ,c)) (NOT (= ,b ,c))
                                        (IS-COLLINEAR ,gg ,a ,b ,f) (IS-COLLINEAR ,gg ,a ,c ,e)))
                  (dk-cite! 'og-noncoll-2 gg a b c f e)
                  (for-each ogo--get! `((NOT (IS-COLLINEAR ,gg ,e ,a ,f)) (NOT (= ,e ,a))))
                  (let* ((x (ogo--obtain! (dk-cite! 'og-weak-pasch gg e a f b d)))
                         (bexa `(IS-BETWEEN ,gg ,e ,x ,a)))
                    (ogo--case! `(= ,x ,c)
                      (lambda ()
                        (let ((beca (dk-rewrite-h! bexa x c)))
                          (ogo--close! (list beca `(IS-BETWEEN ,gg ,a ,e ,c))
                                       `((og-bet-sym ,gg ,a ,e ,c) (og-bet-anti-cyclic ,gg ,c ,e ,a)))))
                      (lambda ()
                        (ogo--cases! (list (ogo--mem-out! gg b d x)) dk-coll!)))))))))))))
(qed 'og-weak-pasch-ordered)

;; IMPS weak-pasch-other: the second form of Pasch -- a line through d and a point f
;; between a and b meets the side a c.  IMPS's construction, step for step: h beyond b from
;; f; r on the line through h, c between d and f (weak Pasch), bet(h, c, r) (ordered);
;; bet(a, f, h) (other-extending); l on the line through h, r between d and a (weak Pasch),
;; bet(h, r, l) (ordered), bet(c, r, l) (nesting-2); e on the line through d, r between c
;; and a (weak Pasch); e is the point, on the line through d, f.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([a in pts(g), b in pts(g), c in pts(g), d in pts(g), f in pts(g)],
      not(is-collinear(g, a, b, c)) implies not(a = c) implies is-between(g, b, c, d)
        implies is-between(g, a, f, b)
        implies forsome([e in pts(g)], is-collinear(g, d, e, f) and is-between(g, a, e, c))))"))
(let* ((o (ogo--open!)) (gg (car o))
       (a (caddr o)) (b (cadddr o)) (c (list-ref o 4)) (d (list-ref o 5)) (f (list-ref o 6)))
  (ogo--neq! d f)
  (ogo--neq! d a)
  (ogo--get! `(NOT (IS-COLLINEAR ,gg ,d ,c ,a)))
  (ogo--get! `(NOT (= ,b ,f)))
  (let* ((h (ogo--obtain! (dk-cite! 'og-exists-left gg b f))))        ; bet(h, b, f)
    (ogo--get! `(NOT (IS-COLLINEAR ,gg ,f ,d ,b)))
    (for-each ogo--get! `((NOT (IS-COLLINEAR ,gg ,d ,f ,b)) (IS-BETWEEN ,gg ,f ,b ,h)
                          (IS-BETWEEN ,gg ,d ,c ,b)))
    (let* ((r (ogo--obtain! (dk-cite! 'og-weak-pasch gg d f b h c))))  ; r in le(h, c), bet(d, r, f)
      (dk-cite! 'og-weak-pasch-ordered gg d f b h c r)                ; bet(h, c, r)
      (dk-have! `(NOT (= ,a ,h))
        (lambda ()
          (di)
          (let ((babf (dk-rewrite-h! `(IS-BETWEEN ,gg ,h ,b ,f) h a)))
            (ogo--close! (list babf `(IS-BETWEEN ,gg ,a ,f ,b))
                         `((og-bet-sym ,gg ,a ,b ,f) (og-bet-sym ,gg ,a ,f ,b)
                           (og-bet-anti-cyclic ,gg ,f ,b ,a))))))
      (dk-cite! 'og-extending-other gg a f b h)                       ; bet(a, f, h)
      (ogo--get! `(NOT (IS-COLLINEAR ,gg ,f ,d ,a)))
      (ogo--get! `(NOT (IS-COLLINEAR ,gg ,d ,a ,f)))
      (let* ((l (ogo--obtain! (dk-cite! 'og-weak-pasch gg d a f h r)))) ; l in le(h, r), bet(d, l, a)
        (dk-cite! 'og-weak-pasch-ordered gg d a f h r l)              ; bet(h, r, l)
        (ogo--neq! c l)
        (dk-cite! 'og-nesting-2 gg h c r l)                           ; bet(c, r, l)
        (for-each ogo--get! `((NOT (IS-COLLINEAR ,gg ,c ,a ,l)) (NOT (= ,c ,a))
                              (IS-BETWEEN ,gg ,a ,l ,d)))
        (let* ((e (ogo--obtain! (dk-cite! 'og-weak-pasch gg c a l d r)))) ; e in le(d, r), bet(c, e, a)
          (ogo--neq! e f)
          (ogo--witness! (list e)
            (lambda ()
              (cond
               ((dk-asm? (dk-goal)) (ass))
               ((dk-head-is? (dk-goal) 'IS-COLLINEAR)
                (ogo--cases! (list (ogo--mem-out! gg d r e)) dk-coll!))
               (#t (dk-coll!))))))))))
(qed 'og-weak-pasch-other)
