;;; og-foundations.scm -- ordered geometry, part 1: the eleven axioms as theorems and the
;;; collinearity calculus.  Sylvester-Gallai port, batch A (scratchpad/sylvester/MAP.md 2.1).
;;; Helper prefix: ogf-.
;;;
;;; Source: ~/imps/geometry/presentation.t, theories geometry-1 and geometry-2 (the axioms,
;;; distinctness-2-3, between-implies-collinear-contra, collinear-all-cases, the permuters,
;;; the flippers, collinear-implies-distinct(-lemma), other-switching, switching-all-cases,
;;; triple-switching).  Every statement reads
;;;
;;;     forall([g], is-ordered-geometry(g) implies phi)
;;;
;;; with every point guarded `in pts(g)'.  Antecedents are curried.
;;;
;;; THE AXIOMS ARE PROJECTIONS.  IS-ORDERED-GEOMETRY(g) folds in
;;; is-ordered-betweenness(BTW g, PTS g) (structure-library/ordered-geometry.scm), the
;;; conjunction of the eleven laws; og-at-least-two-points .. og-weak-pasch unfold it and
;;; project one conjunct each.  Nothing is asserted.
;;;
;;; THE CALCULUS.  og-coll-def is the IMPS definition of `coll' read back through the two
;;; surface words: coll(a, b, c) iff bet(a, b, c) or bet(b, a, c) or bet(a, c, b).  After it
;;; every proof of this file works with the atoms is-between / is-collinear: it cites the
;;; instances of og-coll-def, og-bet-sym, the distinctness laws and `neq-sym' that the IMPS
;;; proof's `simplify' and macetes use, and lets `prop' (propositional logic, no trust)
;;; do the case analysis that IMPS's direct-and-antecedent-inference-strategy does.  The
;;; context is narrowed to the cited instances first (`dk-only!'): `prop' has an atom cap.

;;; =======================================================================
;;; helpers (prefix ogf-)

;; The geometry g of the hypothesis IS-ORDERED-GEOMETRY(g) in context.
(define (ogf--g)
  (cadr (dk-pick (lambda (f) (dk-head-is? f 'IS-ORDERED-GEOMETRY)) "IS-ORDERED-GEOMETRY(g)")))

;; With IS-ORDERED-GEOMETRY(g) in context, land the eleven laws on loose data at
;; bt := BTW(g), pp := PTS(g).  Consumes the structure hypothesis: run it in a lane, or
;; when nothing else needs it.
(define (ogf--laws!)
  (mac-h 'is-ordered-geometry
         (dk-pick (lambda (f) (dk-head-is? f 'IS-ORDERED-GEOMETRY)) "IS-ORDERED-GEOMETRY(g)"))
  (dk-split-all!)
  (mac-h 'is-ordered-betweenness
         (dk-pick (lambda (f) (dk-head-is? f 'IS-ORDERED-BETWEENNESS)) "is-ordered-betweenness"))
  (dk-split-all!))

;; One axiom as a theorem: unfold the structure hypothesis to the eleven laws, unfold the
;; surface words of the goal, and find the law among them (up to alpha).
(define (ogf--project! stmt name)
  (dk-sp-qed! (make-wff stmt)
    (lambda ()
      (di) (di)
      (ogf--laws!)
      (if (dk-contains? (dk-goal) 'IS-BETWEEN) (mac 'is-between))
      (if (dk-contains? (dk-goal) 'IS-COLLINEAR) (mac 'is-collinear))
      (ass))
    name))

;; Close the focus goal by propositional logic from the formulas FS alone (each in context).
(define (ogf--prop! . fs)
  (if (apply dk-only! fs) (prop)))

;; Prove CLAIM on a lane from the formulas FS by propositional logic; return CLAIM.
(define (ogf--by-prop! claim . fs)
  (dk-have! claim (lambda () (apply ogf--prop! fs)))
  claim)

;;; =======================================================================
;;; The eleven axioms (IMPS geometry-1, -2, -4, -5), projected.

(ogf--project! "forall([g], is-ordered-geometry(g) implies
    forsome([a in pts(g), b in pts(g)], not(a = b)))"
  'og-at-least-two-points)

(ogf--project! "forall([g], is-ordered-geometry(g) implies
    forall([x in pts(g), y in pts(g), z in pts(g)], is-between(g, x, y, z) implies not(x = y)))"
  'og-bet-distinct-12)

(ogf--project! "forall([g], is-ordered-geometry(g) implies
    forall([x in pts(g), y in pts(g), z in pts(g)], is-between(g, x, y, z) implies not(x = z)))"
  'og-bet-distinct-13)

(ogf--project! "forall([g], is-ordered-geometry(g) implies
    forall([x in pts(g), y in pts(g), z in pts(g)], is-between(g, x, y, z) iff is-between(g, z, y, x)))"
  'og-bet-sym)

(ogf--project! "forall([g], is-ordered-geometry(g) implies
    forall([x in pts(g), y in pts(g), z in pts(g)],
      is-between(g, x, y, z) implies not(is-between(g, y, x, z))))"
  'og-bet-anti-cyclic)

(ogf--project! "forall([g], is-ordered-geometry(g) implies
    forall([x in pts(g), y in pts(g)],
      not(x = y) implies forsome([b in pts(g)], is-between(g, b, x, y))))"
  'og-exists-left)

(ogf--project! "forall([g], is-ordered-geometry(g) implies
    forall([x in pts(g), y in pts(g)],
      not(x = y) implies forsome([a in pts(g)], is-between(g, x, a, y))))"
  'og-exists-middle)

(ogf--project! "forall([g], is-ordered-geometry(g) implies
    forall([x in pts(g), y in pts(g), a in pts(g), b in pts(g)],
      not(a = b) implies is-collinear(g, x, y, a) implies is-collinear(g, x, y, b)
        implies is-collinear(g, a, b, x)))"
  'og-switching)

(ogf--project! "forall([g], is-ordered-geometry(g) implies
    forall([a in pts(g), b in pts(g), m in pts(g), p in pts(g)],
      is-between(g, a, m, b) implies is-collinear(g, a, b, p) implies not(p = m)
        implies (is-between(g, a, m, p) or is-between(g, p, m, b))))"
  'og-separates-or)

(ogf--project! "forall([g], is-ordered-geometry(g) implies
    forall([a in pts(g), b in pts(g), m in pts(g), p in pts(g)],
      is-between(g, a, m, b) implies is-collinear(g, a, b, p) implies is-between(g, a, m, p)
        implies not(is-between(g, p, m, b))))"
  'og-separates-not-both)

;;; =======================================================================
;;; The line through two points: its unfold and its membership condition.  A11 (weak
;;; Pasch) concludes membership in a line through two points, so these come first.

;; The functoid's unfold equation as a theorem, so `mac-h' can name it (CLAUDE.md, "Where a
;; definition lives").
(sp (make-wff '(FORALL g (FORALL a (FORALL b
   (== (LINE-THROUGH g a b)
       (SEP ltx_ (PTS g) (OR (= ltx_ a) (OR (= ltx_ b) (IS-COLLINEAR g a b ltx_))))))))))
(di)
(mac 'line-through)
(qrfl)
(qed 'og-line-through-unfold)

;; IMPS le(a, b) = indic{p : p = a or p = b or coll(a, b, p)}, read as a membership iff.
;; The points a, b are unguarded: LINE-THROUGH is total (MAP.md 1.3).
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([a, b, x], x in line-through(g, a, b) iff
      (x in pts(g) and (x = a or (x = b or is-collinear(g, a, b, x))))))"))
(dk-peel!)
(mac 'line-through)
(dk-iff! (lambda (gl) (dk-head-is? gl 'AND))
  (lambda ()
    (dk-sep-parts! (dk-pick (lambda (f) (and (dk-head-is? f 'IN) (dk-head-is? (caddr f) 'SEP)))
                            "the membership in the separation")))  ; closes the conjunction
  (lambda ()
    (dk-split-all!)
    (in-sep! (lambda () (ass)) (lambda () (ass)))))
(qed 'og-line-through-mem)

;; A law in surface words, CLAIM (a closed universal over the points of the eigenvariable
;; g), landed on a lane from the eleven laws: the projection device of ogf--project!.
(define (ogf--law! claim)
  (dk-have! claim
    (lambda ()
      (ogf--laws!)
      (if (dk-contains? (dk-goal) 'IS-BETWEEN) (mac 'is-between))
      (if (dk-contains? (dk-goal) 'IS-COLLINEAR) (mac 'is-collinear))
      (ass)))
  claim)

;; A11.  IMPS: weak-pasch, with f in le(d, e).  The law gives f equal to d or to e or
;; collinear with them, which is og-line-through-mem's membership condition.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([a in pts(g), b in pts(g), c in pts(g), d in pts(g), e in pts(g)],
      not(is-collinear(g, a, b, c)) implies not(a = b) implies is-between(g, b, c, d)
        implies is-between(g, a, e, c)
        implies forsome([f in pts(g)], f in line-through(g, d, e) and is-between(g, a, f, b))))"))
(let* ((landed (dk-peel!))
       (gg  (ogf--g))
       (pts (lambda (k) (dk-landed-var landed (list 'PTS gg) k)))
       (a (pts 1)) (b (pts 2)) (c (pts 3)) (d (pts 4)) (e (pts 5))
       (law (ogf--law!
              `(FORALL a1_ (IMPLIES (IN a1_ (PTS ,gg)) (FORALL b1_ (IMPLIES (IN b1_ (PTS ,gg))
                (FORALL c1_ (IMPLIES (IN c1_ (PTS ,gg)) (FORALL d1_ (IMPLIES (IN d1_ (PTS ,gg))
                  (FORALL e1_ (IMPLIES (IN e1_ (PTS ,gg))
                    (IMPLIES (NOT (IS-COLLINEAR ,gg a1_ b1_ c1_))
                      (IMPLIES (NOT (= a1_ b1_))
                        (IMPLIES (IS-BETWEEN ,gg b1_ c1_ d1_)
                          (IMPLIES (IS-BETWEEN ,gg a1_ e1_ c1_)
                            (FORSOME f1_ (AND (IN f1_ (PTS ,gg))
                              (AND (OR (= f1_ d1_) (OR (= f1_ e1_) (IS-COLLINEAR ,gg d1_ e1_ f1_)))
                                   (IS-BETWEEN ,gg a1_ f1_ b1_))))))))))))))))))))
       (ex  (dk-apply! law a b c d e))
       (f   (dk-skolem! ex))
       (mem (dk-cite! 'og-line-through-mem gg d e f)))
  (ew f)
  (dk-conj-close!
    (lambda ()
      (if (dk-head-is? (dk-goal) 'IN)
          (if (dk-asm? (dk-goal))
              (ass)
              (ogf--prop! mem (list 'IN f (list 'PTS gg))
                          (list 'OR (list '= f d) (list 'OR (list '= f e) (list 'IS-COLLINEAR gg d e f)))))
          (ass)))))
(qed 'og-weak-pasch)

;;; =======================================================================
;;; The collinearity calculus (IMPS geometry-1, geometry-2).

;; Cite each (THM ARG ...) of CITES in order; return the instances.
(define (ogf--cites! cites)
  (dk-map-ordered (lambda (c) (apply dk-cite! c)) cites))

;; Close the focus goal by `prop' from the hypotheses HYPS and the instances of CITES.
(define (ogf--close! hyps cites)
  (apply ogf--prop! (append hyps (ogf--cites! cites))))

;; The hypotheses a peel landed, without the point typings and the structure hypothesis.
(define (ogf--hyps landed)
  (filter (lambda (f) (not (or (dk-head-is? f 'IN) (dk-head-is? f 'IS-ORDERED-GEOMETRY)))) landed))

;; Peel the statement; return (g hyps p1 p2 ...), the points in binder order.
(define (ogf--open!)
  (let* ((landed (dk-peel!))
         (gg (ogf--g))
         (ps (dk-landed-vars landed (list 'PTS gg))))
    (cons gg (cons (ogf--hyps landed) ps))))

;; IMPS def-constant coll: coll(x, y, z) = bet(x, y, z) or bet(y, x, z) or bet(x, z, y).
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([a in pts(g), b in pts(g), c in pts(g)],
      is-collinear(g, a, b, c) iff
        (is-between(g, a, b, c) or (is-between(g, b, a, c) or is-between(g, a, c, b)))))"))
(dk-peel!)
(mac 'is-collinear)
(mac 'bt-coll)
(mac 'is-between)
(prop)
(qed 'og-coll-def)

;; IMPS distinctness-2-3: by symmetry, then distinctness-1-2 at (c, b, a).
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([a in pts(g), b in pts(g), c in pts(g)], is-between(g, a, b, c) implies not(b = c)))"))
(let* ((o (ogf--open!)) (gg (car o)) (hs (cadr o)) (a (caddr o)) (b (cadddr o)) (c (list-ref o 4)))
  (ogf--close! hs `((og-bet-sym ,gg ,a ,b ,c) (og-bet-distinct-12 ,gg ,c ,b ,a) (neq-sym ,c ,b))))
(qed 'og-bet-distinct-23)

;; IMPS between-implies-collinear-contra, in positive form.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([a in pts(g), b in pts(g), c in pts(g)], is-between(g, a, b, c) implies is-collinear(g, a, b, c)))"))
(let* ((o (ogf--open!)) (gg (car o)) (hs (cadr o)) (a (caddr o)) (b (cadddr o)) (c (list-ref o 4)))
  (ogf--close! hs `((og-coll-def ,gg ,a ,b ,c))))
(qed 'og-bet-coll)

;; IMPS collinear-all-cases: the three betweenness triples of the definition and their
;; three mirror images.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([a in pts(g), b in pts(g), c in pts(g)],
      is-collinear(g, a, b, c) iff
        (is-between(g, a, b, c) or (is-between(g, c, b, a) or (is-between(g, b, a, c)
          or (is-between(g, c, a, b) or (is-between(g, a, c, b) or is-between(g, b, c, a))))))))"))
(let* ((o (ogf--open!)) (gg (car o)) (hs (cadr o)) (a (caddr o)) (b (cadddr o)) (c (list-ref o 4)))
  (ogf--close! hs `((og-coll-def ,gg ,a ,b ,c) (og-bet-sym ,gg ,a ,b ,c) (og-bet-sym ,gg ,b ,a ,c)
                    (og-bet-sym ,gg ,a ,c ,b))))
(qed 'og-coll-all-cases)

;; IMPS collinear-flipper-1-2, -2-3, -1-3: both sides unfolded by og-coll-def, the
;; betweenness triples matched up to symmetry.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([a in pts(g), b in pts(g), c in pts(g)], is-collinear(g, a, b, c) iff is-collinear(g, b, a, c)))"))
(let* ((o (ogf--open!)) (gg (car o)) (hs (cadr o)) (a (caddr o)) (b (cadddr o)) (c (list-ref o 4)))
  (ogf--close! hs `((og-coll-def ,gg ,a ,b ,c) (og-coll-def ,gg ,b ,a ,c) (og-bet-sym ,gg ,a ,c ,b))))
(qed 'og-coll-swap-12)

(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([a in pts(g), b in pts(g), c in pts(g)], is-collinear(g, a, b, c) iff is-collinear(g, a, c, b)))"))
(let* ((o (ogf--open!)) (gg (car o)) (hs (cadr o)) (a (caddr o)) (b (cadddr o)) (c (list-ref o 4)))
  (ogf--close! hs `((og-coll-def ,gg ,a ,b ,c) (og-coll-def ,gg ,a ,c ,b) (og-bet-sym ,gg ,b ,a ,c))))
(qed 'og-coll-swap-23)

(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([a in pts(g), b in pts(g), c in pts(g)], is-collinear(g, a, b, c) iff is-collinear(g, c, b, a)))"))
(let* ((o (ogf--open!)) (gg (car o)) (hs (cadr o)) (a (caddr o)) (b (cadddr o)) (c (list-ref o 4)))
  (ogf--close! hs `((og-coll-def ,gg ,a ,b ,c) (og-coll-def ,gg ,c ,b ,a) (og-bet-sym ,gg ,a ,b ,c)
                    (og-bet-sym ,gg ,b ,a ,c) (og-bet-sym ,gg ,a ,c ,b))))
(qed 'og-coll-swap-13)

;; IMPS coll-disjunctive-permuter and coll-conjunctive-permuter: the six orders, by the
;; flippers.
(define (ogf--perm-cites gg a b c)
  `((og-coll-swap-23 ,gg ,a ,b ,c) (og-coll-swap-12 ,gg ,a ,b ,c) (og-coll-swap-12 ,gg ,a ,c ,b)
    (og-coll-swap-13 ,gg ,a ,b ,c) (og-coll-swap-23 ,gg ,b ,a ,c)))

(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([a in pts(g), b in pts(g), c in pts(g)],
      is-collinear(g, a, b, c) iff
        (is-collinear(g, a, b, c) or (is-collinear(g, a, c, b) or (is-collinear(g, b, a, c)
          or (is-collinear(g, b, c, a) or (is-collinear(g, c, a, b) or is-collinear(g, c, b, a))))))))"))
(let* ((o (ogf--open!)) (gg (car o)) (hs (cadr o)) (a (caddr o)) (b (cadddr o)) (c (list-ref o 4)))
  (ogf--close! hs (ogf--perm-cites gg a b c)))
(qed 'og-coll-perm-or)

(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([a in pts(g), b in pts(g), c in pts(g)],
      is-collinear(g, a, b, c) iff
        (is-collinear(g, a, b, c) and (is-collinear(g, a, c, b) and (is-collinear(g, b, a, c)
          and (is-collinear(g, b, c, a) and (is-collinear(g, c, a, b) and is-collinear(g, c, b, a))))))))"))
(let* ((o (ogf--open!)) (gg (car o)) (hs (cadr o)) (a (caddr o)) (b (cadddr o)) (c (list-ref o 4)))
  (ogf--close! hs (ogf--perm-cites gg a b c)))
(qed 'og-coll-perm-and)

;; IMPS collinear-implies-distinct-lemma: one case per betweenness triple of the definition.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([a in pts(g), b in pts(g), c in pts(g)], is-collinear(g, a, b, c) implies not(a = b)))"))
(let* ((o (ogf--open!)) (gg (car o)) (hs (cadr o)) (a (caddr o)) (b (cadddr o)) (c (list-ref o 4)))
  (ogf--close! hs `((og-coll-def ,gg ,a ,b ,c) (og-bet-distinct-12 ,gg ,a ,b ,c)
                    (og-bet-distinct-12 ,gg ,b ,a ,c) (neq-sym ,b ,a) (og-bet-distinct-13 ,gg ,a ,c ,b))))
(qed 'og-coll-distinct-12)

;; IMPS collinear-implies-distinct: the lemma at three orders of the points.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([a in pts(g), b in pts(g), c in pts(g)],
      is-collinear(g, a, b, c) implies (not(a = b) and (not(b = c) and not(a = c)))))"))
(let* ((o (ogf--open!)) (gg (car o)) (hs (cadr o)) (a (caddr o)) (b (cadddr o)) (c (list-ref o 4)))
  (ogf--close! hs `((og-coll-perm-and ,gg ,a ,b ,c) (og-coll-distinct-12 ,gg ,a ,b ,c)
                    (og-coll-distinct-12 ,gg ,b ,c ,a) (og-coll-distinct-12 ,gg ,a ,c ,b))))
(qed 'og-coll-distinct)

;; IMPS other-switching: the switching axiom with x and y exchanged.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([x in pts(g), y in pts(g), a in pts(g), b in pts(g)],
      not(a = b) implies is-collinear(g, x, y, a) implies is-collinear(g, x, y, b)
        implies is-collinear(g, a, b, y)))"))
(let* ((o (ogf--open!)) (gg (car o)) (hs (cadr o))
       (x (caddr o)) (y (cadddr o)) (a (list-ref o 4)) (b (list-ref o 5)))
  (ogf--close! hs `((og-coll-swap-12 ,gg ,x ,y ,a) (og-coll-swap-12 ,gg ,x ,y ,b)
                    (og-switching ,gg ,y ,x ,a ,b))))
(qed 'og-switching-other)

;; IMPS switching-all-cases: one switching per case of the disjunction.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([a in pts(g), b in pts(g), c in pts(g)],
      forsome([x in pts(g)],
        (not(b = c) and (is-collinear(g, a, x, b) and is-collinear(g, a, x, c)))
        or ((not(c = a) and (is-collinear(g, b, x, c) and is-collinear(g, b, x, a)))
        or (not(a = b) and (is-collinear(g, c, x, a) and is-collinear(g, c, x, b)))))
      implies is-collinear(g, a, b, c)))"))
(let* ((o (ogf--open!)) (gg (car o)) (hs (cadr o)) (a (caddr o)) (b (cadddr o)) (c (list-ref o 4))
       (ex (car hs))
       (x  (dk-skolem! ex))
       (cases (dk-pick (lambda (f) (dk-head-is? f 'OR)) "the three cases")))
  (dk-or-each! cases
    (lambda (d)
      (let ((ne (cadr d)))
        (cond ((equal? ne `(NOT (= ,b ,c)))
               (ogf--close! (list d) `((og-switching ,gg ,a ,x ,b ,c) (og-coll-swap-13 ,gg ,b ,c ,a)
                                       (og-coll-swap-23 ,gg ,a ,b ,c))))
              ((equal? ne `(NOT (= ,c ,a)))
               (ogf--close! (list d) `((og-switching ,gg ,b ,x ,c ,a) (og-coll-swap-12 ,gg ,c ,a ,b)
                                       (og-coll-swap-23 ,gg ,a ,b ,c))))
              (#t
               (ogf--close! (list d) `((og-switching ,gg ,c ,x ,a ,b)))))))))
(qed 'og-switching-all-cases)

;; IMPS triple-switching: switching three times, through coll(b, x, a) and coll(b, x, c).
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([a in pts(g), b in pts(g), c in pts(g), x in pts(g), y in pts(g)],
      not(a = b) implies not(a = c) implies not(b = c) implies is-collinear(g, x, y, a)
        implies is-collinear(g, x, y, b) implies is-collinear(g, x, y, c)
        implies is-collinear(g, a, b, c)))"))
(let* ((o (ogf--open!)) (gg (car o)) (hs (cadr o))
       (a (caddr o)) (b (cadddr o)) (c (list-ref o 4)) (x (list-ref o 5)) (y (list-ref o 6))
       (bxa `(IS-COLLINEAR ,gg ,b ,x ,a))
       (bxc `(IS-COLLINEAR ,gg ,b ,x ,c)))
  (dk-have! bxa
    (lambda () (ogf--close! hs `((og-switching ,gg ,x ,y ,b ,a) (neq-sym ,a ,b)
                                 (og-coll-swap-23 ,gg ,b ,a ,x)))))
  (dk-have! bxc
    (lambda () (ogf--close! hs `((og-switching ,gg ,x ,y ,b ,c) (og-coll-swap-23 ,gg ,b ,c ,x)))))
  (ogf--close! (append hs (list bxa bxc))
               `((og-switching ,gg ,b ,x ,a ,c) (og-coll-swap-23 ,gg ,a ,b ,c))))
(qed 'og-triple-switching)

;;; =======================================================================
;;; Lines.  THE PRIMARY VERSION: is-line(g, l) -- l is the line through two distinct
;;; points (the IMPS sort `lines').  From here the collinearity case analyses that IMPS
;;; closes with `collinear-killer' are closed by `dk-coll!' (driver-kit.scm): a membership
;;; x in line-through(g, a, b) is opened into x = a, x = b, coll(a, b, x), and each case
;;; goes to the search.

;; The cases P and not(P) of the current goal (`dk-have-cases!' on the goal itself).
(define (ogf--case! p then-body else-body)
  (let ((node (proof-state-focus *ps*)))
    (dk-have-cases! (dk-goal) p then-body else-body)
    (if (not (sequent-node-grounded? node)) (dk-ass-on! node))))

;; The goal (SUBSET A B): unfold, peel, return the element w with w in A in context.
(define (ogf--subset-intro!)
  (let ((a (cadr (dk-goal))))
    (mac 'subset-def)
    (car (dk-landed-vars (dk-peel!) a))))

;; An IFF instance in context, its left side in context: land the right side (split when a
;; conjunction) and return it.
(define (ogf--iff-out! iff)
  (let ((rhs (caddr iff)))
    (if (not (dk-asm? rhs))
        (begin (ai iff)
               (detach! (list 'IMPLIES (cadr iff) rhs))))
    (if (dk-head-is? rhs 'AND) (dk-split! rhs))
    rhs))

;; x in line-through(g, a, b) in context: land x in pts(g) and return the disjunction
;; x = a or (x = b or coll(a, b, x)).
(define (ogf--mem-out! gg a b x)
  (caddr (ogf--iff-out! (dk-cite! 'og-line-through-mem gg a b x))))

;; The goal x in line-through(g, a, b), x typed: by `prop' from og-line-through-mem and the
;; facts FS (one of them a disjunct of the membership condition).
(define (ogf--mem-close! gg a b x . fs)
  (let ((iff (dk-cite! 'og-line-through-mem gg a b x)))
    (apply ogf--prop! iff (list 'IN x (list 'PTS gg)) fs)))

;; The goal w in line-through(g, p, q), w typed: the cases w = p, w = q and the rest, where
;; COLL! proves coll(p, q, w).
(define (ogf--in-line! gg p q w coll!)
  (let ((goal (dk-goal)))
    (ogf--case! (list '= w p)
      (lambda () (ogf--mem-close! gg p q w (list '= w p)))
      (lambda ()
        (ogf--case! (list '= w q)
          (lambda () (ogf--mem-close! gg p q w (list '= w q)))
          (lambda ()
            (let ((c (list 'IS-COLLINEAR gg p q w)))
              (dk-have! c coll!)
              (ogf--mem-close! gg p q w c))))))))

;; Run BODY in every case of the disjunctions ORS (each in context).
(define (ogf--cases! ors body)
  (if (null? ors)
      (body)
      (dk-or-each! (car ors) (lambda (d) (ogf--cases! (cdr ors) body)))))

;; w in line-through(g, p, q) in context, the goal w in line-through(g, r, s): the cases of
;; the membership and of the disjunctions ORS, then ogf--in-line!.
(define (ogf--line-sub! gg p q r s w coll! . ors)
  (let ((o (ogf--mem-out! gg p q w)))
    (ogf--cases! (cons o ors) (lambda () (ogf--in-line! gg r s w coll!)))))

;; not(p = q) into the context from either order.
(define (ogf--neq! p q)
  (if (not (dk-asm? (list 'NOT (list '= p q))))
      (dk-cite! 'neq-sym q p)))

;; The goal a tower of FORSOMEs and ANDs: instantiate the FORSOMEs at TERMS in order, close
;; every conjunct by CLOSER.
(define (ogf--witness! terms closer)
  (ew (car terms))
  (dk-conj-close!
    (lambda ()
      (if (dk-head-is? (dk-goal) 'FORSOME)
          (ogf--witness! (cdr terms) closer)
          (closer)))))

;; is-line(g, l) in context (consumed): land a, b in pts(g), not(a = b), l = line-through(g,
;; a, b); return (a b).
(define (ogf--line-open! gg l)
  (let* ((ex (dk-landed-1 (lambda () (mac-h 'is-line (list 'IS-LINE gg l)))))
         (a  (dk-skolem! ex))
         (ex2 (dk-pick (lambda (f) (and (dk-head-is? f 'FORSOME) (dk-contains? f a))) "the second point"))
         (b  (dk-skolem! ex2)))
    (list a b)))

;; (IN (PTS g) SET), from the structure hypothesis.
(define (ogf--pts-set! gg)
  (let ((f (list 'IN (list 'PTS gg) 'SET)))
    (if (not (dk-asm? f))
        (dk-have! f (lambda ()
                      (mac-h 'is-ordered-geometry (list 'IS-ORDERED-GEOMETRY gg))
                      (dk-split-all!)
                      (ass))))
    f))

;; (IN p SET) for a point p typed in pts(g).
(define (ogf--set! gg p)
  (dk-cite! 'membership-implies-sethood p (list 'PTS gg)))

;; The goal s in power(pts(g)); SUB!, given z with z in s in context, proves z in pts(g).
(define (ogf--in-power! gg s sub!)
  (let ((univ (list 'FORALL 'ogz_ (list 'IMPLIES (list 'IN 'ogz_ s) (list 'IN 'ogz_ (list 'PTS gg))))))
    (ogf--pts-set! gg)
    (dk-have! univ (lambda () (let ((landed (dk-peel!))) (sub! (cadr (car landed))))))
    (dk-have! (list 'SUBSET s (list 'PTS gg)) (lambda () (mac 'subset-def) (ass)))
    (dk-cite! 'subclass-of-set-is-set s (list 'PTS gg))
    (dk-cite! 'power-mem-intro (list 'PTS gg) s)))

;; The goal coll(p, q, r), from is-collinear-set(g, s) in context, p, q, r members of s and
;; pairwise distinct (in some order) in context.  Opens the collinear set on a lane.
(define (ogf--cset-coll! gg s p q r)
  (ogf--neq! p q) (ogf--neq! p r) (ogf--neq! q r)
  (dk-have! (list 'IS-COLLINEAR gg p q r)
    (lambda ()
      (let ((u (dk-landed-1 (lambda () (mac-h 'is-collinear-set (list 'IS-COLLINEAR-SET gg s))))))
        (dk-apply! u p q r)
        (ass)))))

;; With p, r points: the goal w in pair(p, r), by `prop' from pairing-membership and FS.
(define (ogf--pair-in! gg p r w . fs)
  (ogf--set! gg p) (ogf--set! gg r)
  (dk-have-and! (list 'IN p 'SET) (list 'IN r 'SET))
  (let ((iff (dk-cite! 'pairing-membership p r w)))
    (apply ogf--prop! iff fs)))

;; w in pair(p, r) in context: return the disjunction w = p or w = r.
(define (ogf--pair-out! gg p r w)
  (ogf--set! gg p) (ogf--set! gg r)
  (dk-have-and! (list 'IN p 'SET) (list 'IN r 'SET))
  (ogf--iff-out! (dk-cite! 'pairing-membership p r w)))

;; The equations w = p of the context: land w in pts(g) from p in pts(g), for each W of WS.
(define (ogf--type-by-eq! gg ws)
  (for-each
   (lambda (w)
     (if (not (dk-asm? (list 'IN w (list 'PTS gg))))
         (let ((e (dk-pick (lambda (f) (and (dk-head-is? f '=) (equal? (cadr f) w)
                                            (dk-asm? (list 'IN (caddr f) (list 'PTS gg)))))
                           "an equation w = p with p typed")))
           (dk-rewrite-h! (list 'IN (caddr e) (list 'PTS gg)) (caddr e) w))))
   ws))

;; IMPS le-is-symmetric (an IMPS `==', here an unguarded `=': line-through is total).
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([a in pts(g), b in pts(g)], line-through(g, a, b) = line-through(g, b, a)))"))
(let* ((o (ogf--open!)) (gg (car o)) (a (caddr o)) (b (cadddr o))
       (lab (list 'LINE-THROUGH gg a b)) (lba (list 'LINE-THROUGH gg b a))
       (by (lambda (w from)
             (ogf--close! (list (list 'IN w from))
                          `((og-line-through-mem ,gg ,a ,b ,w) (og-line-through-mem ,gg ,b ,a ,w)
                            (og-coll-swap-12 ,gg ,a ,b ,w))))))
  (dk-class-ext! lab lba (lambda (w) (by w lab)) (lambda (w) (by w lba)))
  (ass))
(qed 'og-line-through-sym)

;; IMPS le-contains-left-point (and the macete le-contains-point): no definedness
;; antecedent, line-through being total.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([a in pts(g), b in pts(g)], a in line-through(g, a, b)))"))
(let* ((o (ogf--open!)) (gg (car o)) (a (caddr o)) (b (cadddr o)))
  (dk-have! (list '= a a) (lambda () (rfl)))
  (ogf--mem-close! gg a b a (list '= a a)))
(qed 'og-line-through-left)

(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([a in pts(g), b in pts(g)], b in line-through(g, a, b)))"))
(let* ((o (ogf--open!)) (gg (car o)) (a (caddr o)) (b (cadddr o)))
  (dk-have! (list '= b b) (lambda () (rfl)))
  (ogf--mem-close! gg a b b (list '= b b)))
(qed 'og-line-through-right)

;; IMPS le-is-collinear: three distinct members of le(a, b), each equal to a, to b or
;; collinear with them -- 27 cases, each one switching argument (IMPS: big-d and eleven
;; macete blocks).  Unguarded by a /= b: line-through(g, a, a) = {a} holds no three
;; distinct points.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([a in pts(g), b in pts(g)], is-collinear-set(g, line-through(g, a, b))))"))
(let* ((o (ogf--open!)) (gg (car o)) (a (caddr o)) (b (cadddr o)))
  (mac 'is-collinear-set)
  (let* ((landed (dk-peel!))
         (ps (dk-landed-vars landed (list 'LINE-THROUGH gg a b)))
         (ors (dk-map-ordered (lambda (p) (ogf--mem-out! gg a b p)) ps)))
    (ogf--cases! ors dk-coll!)))
(qed 'og-line-through-collinear)

;; IMPS le-equality-condition (collinear-killer "y" and "z" there).
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([x in pts(g), y in pts(g), z in pts(g)],
      is-collinear(g, x, y, z) implies line-through(g, x, y) = line-through(g, x, z)))"))
(let* ((o (ogf--open!)) (gg (car o)) (x (caddr o)) (y (cadddr o)) (z (list-ref o 4)))
  (dk-class-ext! (list 'LINE-THROUGH gg x y) (list 'LINE-THROUGH gg x z)
    (lambda (w) (ogf--line-sub! gg x y x z w dk-coll!))
    (lambda (w) (ogf--line-sub! gg x z x y w dk-coll!)))
  (ass))
(qed 'og-line-through-eq)

;; IMPS le-is-coll%closed, with coll%closed inlined: a line through two points is closed
;; under collinearity.  (IMPS proves it from lines-are-le and le-is-a-line; here the cases
;; of the two memberships go to the search directly.)
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([a in pts(g), b in pts(g), x in pts(g), y in pts(g), z in pts(g)],
      x in line-through(g, a, b) implies y in line-through(g, a, b) implies not(x = y)
        implies is-collinear(g, x, y, z) implies z in line-through(g, a, b)))"))
(let* ((o (ogf--open!)) (gg (car o)) (a (caddr o)) (b (cadddr o)) (x (list-ref o 4)) (y (list-ref o 5))
       (z (list-ref o 6))
       (ox (ogf--mem-out! gg a b x))
       (oy (ogf--mem-out! gg a b y)))
  (ogf--cases! (list ox oy) (lambda () (ogf--in-line! gg a b z dk-coll!))))
(qed 'og-line-through-closed)

;; Two distinct points of a line through two points determine it (the primary form of IMPS
;; lines-are-le).
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([a in pts(g), b in pts(g), c in pts(g), d in pts(g)],
      not(c = d) implies a in line-through(g, c, d) implies b in line-through(g, c, d)
        implies not(a = b) implies line-through(g, a, b) = line-through(g, c, d)))"))
(let* ((o (ogf--open!)) (gg (car o)) (a (caddr o)) (b (cadddr o)) (c (list-ref o 4)) (d (list-ref o 5))
       (oa (ogf--mem-out! gg c d a))
       (ob (ogf--mem-out! gg c d b)))
  (dk-class-ext! (list 'LINE-THROUGH gg a b) (list 'LINE-THROUGH gg c d)
    (lambda (w) (ogf--line-sub! gg a b c d w dk-coll! oa ob))
    (lambda (w) (ogf--line-sub! gg c d a b w dk-coll! oa ob)))
  (ass))
(qed 'og-line-through-two-points)

;; The line through two distinct points is a line.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([a in pts(g), b in pts(g)], not(a = b) implies is-line(g, line-through(g, a, b))))"))
(let* ((o (ogf--open!)) (a (caddr o)) (b (cadddr o)))
  (mac 'is-line)
  (ogf--witness! (list a b) (lambda () (if (dk-asm? (dk-goal)) (ass) (rfl)))))
(qed 'og-line-through-is-line)

(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([l], is-line(g, l) implies l subset pts(g)))"))
(dk-peel!)
(let* ((gg (ogf--g)) (l (caddr (dk-pick (lambda (f) (dk-head-is? f 'IS-LINE)) "is-line(g, l)")))
       (ab (ogf--line-open! gg l)) (a (car ab)) (b (cadr ab))
       (w (ogf--subset-intro!)))
  (dk-rewrite-h! (list 'IN w l) l (list 'LINE-THROUGH gg a b))
  (ogf--mem-out! gg a b w)
  (ass))
(qed 'og-line-subset-pts)

;; IMPS lines-contain-two-points, primary form: the two points the line is drawn through.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([l], is-line(g, l) implies forsome([a in l, b in l], not(a = b))))"))
(dk-peel!)
(let* ((gg (ogf--g)) (l (caddr (dk-pick (lambda (f) (dk-head-is? f 'IS-LINE)) "is-line(g, l)")))
       (ab (ogf--line-open! gg l)) (a (car ab)) (b (cadr ab))
       (lab (list 'LINE-THROUGH gg a b)))
  (dk-cite! 'og-line-through-left gg a b)
  (dk-cite! 'og-line-through-right gg a b)
  (dk-rewrite-h! (list 'IN a lab) lab l)
  (dk-rewrite-h! (list 'IN b lab) lab l)
  (ogf--witness! (list a b) (lambda () (ass))))
(qed 'og-line-two-points)

;; IMPS lines-are-le, primary form: a line is the line through any two of its points.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([l, a in pts(g), b in pts(g)],
      is-line(g, l) implies a in l implies b in l implies not(a = b)
        implies l = line-through(g, a, b)))"))
(let* ((o (ogf--open!)) (gg (car o)) (a (caddr o)) (b (cadddr o))
       (l (caddr (dk-pick (lambda (f) (dk-head-is? f 'IS-LINE)) "is-line(g, l)")))
       (cd (ogf--line-open! gg l)) (c (car cd)) (d (cadr cd))
       (lab (list 'LINE-THROUGH gg a b)) (lcd (list 'LINE-THROUGH gg c d)))
  (dk-rewrite-h! (list 'IN a l) l lcd)
  (dk-rewrite-h! (list 'IN b l) l lcd)
  (dk-cite! 'og-line-through-two-points gg a b c d)
  (subst (list '= l lcd))
  (dk-cite! 'eq-sym lab lcd)
  (ass))
(qed 'og-line-is-line-through)

;; IMPS two-points-determine-a-line.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([l, m, a in pts(g), b in pts(g)],
      is-line(g, l) implies is-line(g, m) implies not(a = b) implies a in l implies b in l
        implies a in m implies b in m implies l = m))"))
(let* ((o (ogf--open!)) (gg (car o)) (a (caddr o)) (b (cadddr o))
       (gl (dk-goal)) (l (cadr gl)) (m (caddr gl))
       (lab (list 'LINE-THROUGH gg a b)))
  (dk-cite! 'og-line-is-line-through gg l a b)
  (dk-cite! 'og-line-is-line-through gg m a b)
  (subst (list '= l lab))
  (subst (list '= m lab))
  (rfl))
(qed 'og-two-points-determine-a-line)

;; IMPS intersection-of-two-lines, with the common point named: two distinct lines through
;; x meet in {x} alone.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([l, m, x in pts(g)],
      is-line(g, l) implies is-line(g, m) implies not(l = m) implies x in l implies x in m
        implies intersection(l, m) = pair(x, x)))"))
(let* ((o (ogf--open!)) (gg (car o)) (x (caddr o))
       (gl (dk-goal)) (lhs (cadr gl)) (l (cadr lhs)) (m (caddr lhs)) (rhs (caddr gl)))
  (ogf--set! gg x)
  (dk-cite! 'og-line-subset-pts gg l)
  (dk-cite! 'og-line-subset-pts gg m)
  (dk-class-ext! lhs rhs
    (lambda (w)
      (ogf--iff-out! (dk-cite! 'intersection-membership l m w))
      (dk-cite! 'subset-mem-fwd l (list 'PTS gg) w)
      (ogf--case! (list '= w x)
        (lambda ()
          (subst (list '= w x))
          (dk-cite! 'pair-self-member x)
          (ass))
        (lambda ()
          (ogf--neq! x w)
          (dk-cite! 'og-two-points-determine-a-line gg l m x w)
          (ai (list 'NOT (list '= l m))))))
    (lambda (w)
      (dk-cite! 'pair-self-eq x w)
      (subst (list '= w x))
      (ogf--prop! (dk-cite! 'intersection-membership l m x) (list 'IN x l) (list 'IN x m))))
  (ass))
(qed 'og-lines-meet-once)

;; IMPS intersection-of-two-les.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([a in pts(g), b in pts(g), c in pts(g), d in pts(g), x in pts(g)],
      not(a = b) implies not(c = d) implies not(line-through(g, a, b) = line-through(g, c, d))
        implies x in line-through(g, a, b) implies x in line-through(g, c, d)
        implies intersection(line-through(g, a, b), line-through(g, c, d)) = pair(x, x)))"))
(let* ((o (ogf--open!)) (gg (car o)) (a (caddr o)) (b (cadddr o)) (c (list-ref o 4)) (d (list-ref o 5))
       (x (list-ref o 6)))
  (dk-cite! 'og-line-through-is-line gg a b)
  (dk-cite! 'og-line-through-is-line gg c d)
  (dk-cite! 'og-lines-meet-once gg (list 'LINE-THROUGH gg a b) (list 'LINE-THROUGH gg c d) x)
  (ass))
(qed 'og-line-throughs-meet-once)

;; IMPS intersection-of-les-with-common-first-point: the two lines differ, since c on the
;; line through b and a would make a, b, c collinear.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([a in pts(g), b in pts(g), c in pts(g)],
      not(a = b) implies not(a = c) implies not(b = c) implies not(is-collinear(g, a, b, c))
        implies intersection(line-through(g, b, a), line-through(g, b, c)) = pair(b, b)))"))
(let* ((o (ogf--open!)) (gg (car o)) (a (caddr o)) (b (cadddr o)) (c (list-ref o 4))
       (lba (list 'LINE-THROUGH gg b a)) (lbc (list 'LINE-THROUGH gg b c)))
  (dk-cite! 'og-line-through-left gg b a)
  (dk-cite! 'og-line-through-left gg b c)
  (ogf--neq! b a)
  (dk-have! (list 'NOT (list '= lba lbc))
    (lambda ()
      (di)
      (dk-cite! 'og-line-through-right gg b c)
      (dk-rewrite-h! (list 'IN c lbc) lbc lba)
      (ogf--cases! (list (ogf--mem-out! gg b a c)) dk-coll!)))
  (dk-cite! 'og-line-throughs-meet-once gg b a b c b)
  (ass))
(qed 'og-line-through-common-point)

;;; =======================================================================
;;; Lines.  THE SECOND VERSION: is-maximal-collinear-set(g, l) -- IMPS `line', a collinear
;;; set contained in no larger collinear set -- and the equivalence of the two.  These
;;; need only og-line-through-collinear, og-pair-collinear-set, og-other-point and the
;;; axioms A1, A2, A8 (MAP.md 2.1).

;; IMPS other-point-lemma.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([a in pts(g)], forsome([b in pts(g)], not(a = b))))"))
(let* ((o (ogf--open!)) (gg (car o)) (a (caddr o))
       (ex (dk-cite! 'og-at-least-two-points gg))
       (p (dk-skolem! ex))
       (q (dk-skolem! (dk-pick (lambda (f) (and (dk-head-is? f 'FORSOME) (dk-contains? f p))) "the second point"))))
  (ogf--case! (list '= a p)
    (lambda () (ogf--witness! (list q) (lambda () (if (dk-asm? (dk-goal)) (ass) (dk-coll!)))))
    (lambda () (ogf--witness! (list p) (lambda () (ass))))))
(qed 'og-other-point)

;; IMPS pairs-are-collinear: {a, b} holds no three distinct points.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([a in pts(g), b in pts(g)], is-collinear-set(g, pair(a, b))))"))
(let* ((o (ogf--open!)) (gg (car o)) (a (caddr o)) (b (cadddr o)))
  (mac 'is-collinear-set)
  (let* ((landed (dk-peel!))
         (ps (dk-landed-vars landed (list 'PAIR a b)))
         (ors (dk-map-ordered (lambda (p) (ogf--pair-out! gg a b p)) ps)))
    (ogf--cases! ors (lambda () (ogf--type-by-eq! gg ps) (dk-coll!)))))
(qed 'og-pair-collinear-set)

;; IMPS le-is-a-line: the line through two distinct points is a maximal collinear set.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([a in pts(g), b in pts(g)],
      not(a = b) implies is-maximal-collinear-set(g, line-through(g, a, b))))"))
(let* ((o (ogf--open!)) (gg (car o)) (a (caddr o)) (b (cadddr o))
       (lab (list 'LINE-THROUGH gg a b)))
  (mac 'is-maximal-collinear-set)
  (dk-conj-close!
    (lambda ()
      (let ((gl (dk-goal)))
        (cond
         ((dk-head-is? gl 'SUBSET)
          (let ((w (ogf--subset-intro!))) (ogf--mem-out! gg a b w) (ass)))
         ((dk-head-is? gl 'IS-COLLINEAR-SET)
          (dk-cite! 'og-line-through-collinear gg a b)
          (ass))
         (#t
          (let* ((landed (dk-peel!))
                 (s (caddr (dk-goal))))
            (dk-class-ext! lab s
              (lambda (w) (dk-cite! 'subset-mem-fwd lab s w) (ass))
              (lambda (w)
                (ogf--iff-out! (dk-cite! 'power-set-membership (list 'PTS gg) s))
                (dk-apply! (dk-pick (lambda (f) (and (dk-head-is? f 'FORALL) (dk-contains? f s)
                                                     (dk-contains? f (list 'PTS gg))))
                                    "s is a subset of pts(g)")
                           w)
                (dk-cite! 'og-line-through-left gg a b)
                (dk-cite! 'og-line-through-right gg a b)
                (dk-cite! 'subset-mem-fwd lab s a)
                (dk-cite! 'subset-mem-fwd lab s b)
                (ogf--in-line! gg a b w (lambda () (ogf--cset-coll! gg s a b w)))))
            (ass))))))))
(qed 'og-line-through-maximal)

;; IMPS lines-contain-two-points.  A maximal collinear set with at most one point is
;; contained in a pair {p, r} of distinct points, collinear, hence equal to it -- and then
;; it has two points after all.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([l], is-maximal-collinear-set(g, l) implies forsome([a in l, b in l], not(a = b))))"))
(dk-peel!)
(let* ((gg (ogf--g))
       (h (dk-pick (lambda (f) (dk-head-is? f 'IS-MAXIMAL-COLLINEAR-SET)) "the maximal collinear set"))
       (l (caddr h))
       (goal (dk-goal))
       (one (list 'FORSOME 'ogp_ (list 'IN 'ogp_ l))))
  (mac-h 'is-maximal-collinear-set h)
  (dk-split-all!)
  (let* ((maxf (dk-pick (lambda (f) (and (dk-head-is? f 'FORALL) (dk-contains? f 'IS-COLLINEAR-SET)))
                        "the maximality of l"))
         ;; pr = pair(p, r), p /= r: l is contained in it (WITHIN! proves w in pr from w in
         ;; l), so l = pr by maximality; return that equation.
         (onto-pair!
          (lambda (p r within!)
            (let ((pr (list 'PAIR p r)))
              (dk-cite! 'og-pair-collinear-set gg p r)
              (ogf--in-power! gg pr
                (lambda (z)
                  (ogf--cases! (list (ogf--pair-out! gg p r z))
                               (lambda () (ogf--type-by-eq! gg (list z)) (ass)))))
              (dk-have! (list 'SUBSET l pr)
                (lambda () (let ((w (ogf--subset-intro!))) (within! w))))
              (dk-apply! maxf pr)))))
    (ogf--case! one
      (lambda ()
        (let* ((p (dk-skolem! (dk-ctx-form one)))
               (two (list 'FORSOME 'ogq_ (list 'AND (list 'IN 'ogq_ l) (list 'NOT (list '= p 'ogq_))))))
          (dk-cite! 'subset-mem-fwd l (list 'PTS gg) p)
          (ogf--case! two
            (lambda ()
              (let ((q (dk-skolem! (dk-ctx-form two))))
                (ogf--witness! (list p q) (lambda () (ass)))))
            (lambda ()
              ;; every point of l is p; take r /= p
              (let* ((r (dk-skolem! (dk-cite! 'og-other-point gg p)))
                     (pr (list 'PAIR p r)))
                (onto-pair! p r
                  (lambda (w)
                    (ogf--case! (list '= w p)
                      (lambda () (ogf--pair-in! gg p r w (list '= w p)))
                      (lambda ()
                        (ogf--neq! p w)
                        (dk-have! two (lambda () (ogf--witness! (list w) (lambda () (ass)))))
                        (ai (dk-ctx-form (list 'NOT two)))))))
                (dk-have! (list '= r r) (lambda () (rfl)))
                (dk-have! (list 'IN r pr) (lambda () (ogf--pair-in! gg p r r (list '= r r))))
                (dk-rewrite-h! (list 'IN r pr) pr l)
                (dk-have! two (lambda () (ogf--witness! (list r) (lambda () (ass)))))
                (ai (dk-ctx-form (list 'NOT two))))))))
      (lambda ()
        ;; l has no point; take two distinct points p, q
        (let* ((ex (dk-cite! 'og-at-least-two-points gg))
               (p (dk-skolem! ex))
               (q (dk-skolem! (dk-pick (lambda (f) (and (dk-head-is? f 'FORSOME) (dk-contains? f p)))
                                       "the second point")))
               (pq (list 'PAIR p q)))
          (onto-pair! p q
            (lambda (w)
              (dk-have! one (lambda () (ogf--witness! (list w) (lambda () (ass)))))
              (ai (dk-ctx-form (list 'NOT one)))))
          (dk-have! (list '= p p) (lambda () (rfl)))
          (dk-have! (list 'IN p pq) (lambda () (ogf--pair-in! gg p q p (list '= p p))))
          (dk-rewrite-h! (list 'IN p pq) pq l)
          (dk-have! one (lambda () (ogf--witness! (list p) (lambda () (ass)))))
          (ai (dk-ctx-form (list 'NOT one)))))))
  )
(qed 'og-maximal-collinear-two-points)

;; IMPS lines-are-le: a maximal collinear set is the line through any two of its points.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([l, a in pts(g), b in pts(g)],
      is-maximal-collinear-set(g, l) implies a in l implies b in l implies not(a = b)
        implies l = line-through(g, a, b)))"))
(let* ((o (ogf--open!)) (gg (car o)) (a (caddr o)) (b (cadddr o))
       (h (dk-pick (lambda (f) (dk-head-is? f 'IS-MAXIMAL-COLLINEAR-SET)) "the maximal collinear set"))
       (l (caddr h))
       (lab (list 'LINE-THROUGH gg a b)))
  (mac-h 'is-maximal-collinear-set h)
  (dk-split-all!)
  (let ((maxf (dk-pick (lambda (f) (and (dk-head-is? f 'FORALL) (dk-contains? f 'IS-COLLINEAR-SET)))
                       "the maximality of l")))
    (dk-cite! 'og-line-through-collinear gg a b)
    (ogf--in-power! gg lab (lambda (z) (ogf--mem-out! gg a b z) (ass)))
    (dk-have! (list 'SUBSET l lab)
      (lambda ()
        (let ((w (ogf--subset-intro!)))
          (dk-cite! 'subset-mem-fwd l (list 'PTS gg) w)
          (ogf--in-line! gg a b w (lambda () (ogf--cset-coll! gg l a b w))))))
    (dk-apply! maxf lab)
    (ass)))
(qed 'og-maximal-collinear-is-line-through)

;; The two versions of "line" agree.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([l], is-line(g, l) iff is-maximal-collinear-set(g, l)))"))
(dk-peel!)
(let* ((gg (ogf--g)) (l (caddr (cadr (dk-goal)))))
  (dk-iff! (lambda (gl) (dk-head-is? gl 'IS-MAXIMAL-COLLINEAR-SET))
    (lambda ()
      (let* ((ab (ogf--line-open! gg l)) (a (car ab)) (b (cadr ab))
             (lab (list 'LINE-THROUGH gg a b)))
        (dk-cite! 'og-line-through-maximal gg a b)
        (dk-rewrite-h! (list 'IS-MAXIMAL-COLLINEAR-SET gg lab) lab l)
        (ass)))
    (lambda ()
      (let* ((h (list 'IS-MAXIMAL-COLLINEAR-SET gg l))
             (a (dk-skolem! (dk-cite! 'og-maximal-collinear-two-points gg l)))
             (b (dk-skolem! (dk-pick (lambda (f) (and (dk-head-is? f 'FORSOME) (dk-contains? f a)))
                                     "the second point"))))
        (dk-have! (list 'SUBSET l (list 'PTS gg))
          (lambda () (mac-h 'is-maximal-collinear-set h) (dk-split-all!) (ass)))
        (dk-cite! 'subset-mem-fwd l (list 'PTS gg) a)
        (dk-cite! 'subset-mem-fwd l (list 'PTS gg) b)
        (dk-cite! 'og-maximal-collinear-is-line-through gg l a b)
        (mac 'is-line)
        (ogf--witness! (list a b) (lambda () (ass)))))))
(qed 'og-line-iff-maximal-collinear)
