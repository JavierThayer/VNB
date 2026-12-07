;;; og-connecting.scm -- ordered geometry, part 3: connecting lines of a finite set and their
;;; finiteness on a line.  Sylvester-Gallai port, batch C, first part (scratchpad/sylvester/
;;; MAP.md 2.3: the rows that do not need the order theory of batch B).  Helper prefix: ogc-.
;;;
;;; Source: ~/imps/geometry/cardinality.t (connecting%lines, on%connecting%line,
;;; connecting%lines%through, on%connecting%line%through, les-are-connecting-lines, the two
;;; characterizations and the two finiteness theorems) and ~/imps/geometry/sylvester.t
;;; (connecting-line-sufficient-condition, sylvester-lemma-2).  Every statement reads
;;;
;;;     forall([g], is-ordered-geometry(g) implies phi)
;;;
;;; with every point guarded `in pts(g)'; a finite set s of points carries the antecedent
;;; pair `s subset pts(g) implies card(s) in nn implies' (IMPS f_indic_q{s}).
;;;
;;; THE CHARACTERIZATIONS.  IMPS states on%connecting%line(s) inters l as the image of
;;; connecting%lines(s) under trace%on%line(l), an iota.  Here (MAP.md 2.3) og-ocl-iff and
;;; og-oclt-iff say instead which lines through points of s a point lies on, and the
;;; finiteness on a line goes through FINITE UNIONS (bu-finite, card-small.scm), not through
;;; the trace and the power set:
;;;
;;;   on-connecting-line(g, s) inters l  is contained in  U_{a in s} U_{b in s} (LE(a,b) inters l)
;;;
;;; and each LE(a, b) inters l has at most one point when LE(a, b) /= l
;;; (og-line-through-meet-line-finite), which holds for a /= b because LE(a, b) is a
;;; connecting line and l is not; at a = b, LE(a, a) is {a}.  The inner union is
;;; og-line-through-fan-finite.  The same fan at a := p gives the through-p version, since a
;;; line through p is not l when p is not on l.
;;;
;;; THE FINITE UNIONS.  bu-finite takes the family as a function variable `af'; it is
;;; instantiated at a VNB-LAMBDA over the index set, its hypothesis is proved after beta
;;; (`dk-lam-b!' with the index typed), and the union written with a plain body is shown to be
;;; a subset of the union over the lambda (bu-me, then bu-mi at the same index and beta),
;;; finite by card-subset-nn (ogc--bu-term-finite!).

;;; =======================================================================
;;; helpers (prefix ogc-).  The first block repeats helpers of og-foundations.scm (prefix
;;; ogf-): each theorem file has its own environment.

;; The geometry g of the hypothesis IS-ORDERED-GEOMETRY(g) in context.
(define (ogc--g)
  (cadr (dk-pick (lambda (f) (dk-head-is? f 'IS-ORDERED-GEOMETRY)) "IS-ORDERED-GEOMETRY(g)")))

;; Close the focus goal by propositional logic from the formulas FS alone (each in context).
(define (ogc--prop! . fs)
  (if (apply dk-only! fs) (prop)))

;; Prove CLAIM on a lane from the formulas FS by propositional logic; return CLAIM.
(define (ogc--by-prop! claim . fs)
  (dk-have! claim (lambda () (apply ogc--prop! fs)))
  claim)

;; Peel the statement; return (g landed p1 p2 ...), the points typed in pts(g) in binder order.
(define (ogc--open!)
  (let* ((landed (dk-peel!))
         (gg (ogc--g))
         (ps (dk-landed-vars landed (list 'PTS gg))))
    (cons gg (cons landed ps))))

;; The finite set s of the antecedent (SUBSET s (PTS g)) among LANDED.
(define (ogc--s landed gg)
  (let ((f (find-first (lambda (f) (and (dk-head-is? f 'SUBSET) (equal? (caddr f) (list 'PTS gg))))
                       landed)))
    (if (not f) (error "ogc--s: no s subset pts(g) landed"))
    (cadr f)))

;; An IFF instance in context, its left side in context: land the right side (split when a
;; conjunction) and return it.
(define (ogc--iff-out! iff)
  (let ((rhs (caddr iff)))
    (if (not (dk-asm? rhs))
        (begin (ai iff)
               (detach! (list 'IMPLIES (cadr iff) rhs))))
    (if (dk-head-is? rhs 'AND) (dk-split! rhs))
    rhs))

;; x in line-through(g, a, b) in context: land x in pts(g) and return the disjunction
;; x = a or (x = b or coll(a, b, x)).
(define (ogc--mem-out! gg a b x)
  (caddr (ogc--iff-out! (dk-cite! 'og-line-through-mem gg a b x))))

;; The goal (or the claim) x in line-through(g, a, b), x typed, from the facts FS.
(define (ogc--mem-in! gg a b x . fs)
  (let ((iff (dk-cite! 'og-line-through-mem gg a b x))
        (c (list 'IN x (list 'LINE-THROUGH gg a b))))
    (dk-have! c (lambda () (apply ogc--prop! iff (list 'IN x (list 'PTS gg)) fs)))
    c))

;; The cases P and not(P) of the current goal.
(define (ogc--case! p then-body else-body)
  (let ((node (proof-state-focus *ps*)))
    (dk-have-cases! (dk-goal) p then-body else-body)
    (if (not (sequent-node-grounded? node)) (dk-ass-on! node))))

;; The goal a tower of FORSOMEs and ANDs: instantiate the FORSOMEs at TERMS in order, close
;; every conjunct from context.
(define (ogc--witness! terms)
  (ew (car terms))
  (dk-conj-close!
    (lambda ()
      (if (dk-head-is? (dk-goal) 'FORSOME)
          (ogc--witness! (cdr terms))
          (ass)))))

;; (IN (PTS g) SET), from the structure hypothesis.
(define (ogc--pts-set! gg)
  (let ((f (list 'IN (list 'PTS gg) 'SET)))
    (if (not (dk-asm? f))
        (dk-have! f (lambda ()
                      (mac-h 'is-ordered-geometry (list 'IS-ORDERED-GEOMETRY gg))
                      (dk-split-all!)
                      (ass))))
    f))

;; The goal s in power(pts(g)); SUB!, given z with z in s in context, proves z in pts(g).
(define (ogc--in-power! gg s sub!)
  (let ((univ (list 'FORALL 'ogcz_ (list 'IMPLIES (list 'IN 'ogcz_ s) (list 'IN 'ogcz_ (list 'PTS gg))))))
    (ogc--pts-set! gg)
    (dk-have! univ (lambda () (let ((landed (dk-peel!))) (sub! (cadr (car landed))))))
    (dk-have! (list 'SUBSET s (list 'PTS gg)) (lambda () (mac 'subset-def) (ass)))
    (dk-cite! 'subclass-of-set-is-set s (list 'PTS gg))
    (dk-cite! 'power-mem-intro (list 'PTS gg) s)))

;; z in s, s subset pts(g) in context: land z in pts(g).
(define (ogc--pt! gg s z)
  (if (not (dk-asm? (list 'IN z (list 'PTS gg))))
      (dk-cite! 'subset-mem-fwd s (list 'PTS gg) z)))

;; s subset pts(g) in context: land s in SET (from pts(g) in SET).  (card-nn-is-set, which
;; dk-finite-sub! cites, loads far below this file: top-product.scm.)
(define (ogc--s-set! gg s)
  (ogc--pts-set! gg)
  (if (not (dk-asm? (list 'IN s 'SET)))
      (dk-cite! 'subclass-of-set-is-set s (list 'PTS gg))))

;; s in SET in context: land intersection(s, m) in SET.
(define (ogc--inter-set! s m)
  (dk-have! (list 'OR (list 'IN s 'SET) (list 'IN m 'SET)) (lambda () (ogc--prop! (list 'IN s 'SET))))
  (dk-cite! 'intersection-set-closure s m))

;; z in a and z in b in context: land z in intersection(a, b).
(define (ogc--inter-in! a b z)
  (let ((iff (dk-cite! 'intersection-membership a b z)))
    (ogc--by-prop! (list 'IN z (list 'INTERSECTION a b)) iff (list 'IN z a) (list 'IN z b))))

;; z in intersection(a, b) in context: land z in a and z in b.
(define (ogc--inter-out! a b z)
  (ogc--iff-out! (dk-cite! 'intersection-membership a b z)))

;; Skolemize the FORSOME EX (in context), then the FORSOME it lands; return (a b).
(define (ogc--two! ex)
  (let* ((a (dk-skolem! ex))
         (b (dk-skolem! (dk-pick (lambda (f) (and (dk-head-is? f 'FORSOME) (dk-contains? f a)))
                                 "the second witness"))))
    (list a b)))

;; T in SET from (SUBSET T X), X in SET; and CARD(T) in NN from CARD(X) in NN: the universal
;; forall z. z in T => z in X is proved on a lane by SUB!, given z.  Lands both and returns
;; the second.
(define (ogc--finite-sub! xx tt sub!)
  (let ((univ (list 'FORALL 'ogcy_ (list 'IMPLIES (list 'IN 'ogcy_ tt) (list 'IN 'ogcy_ xx)))))
    (dk-have! univ (lambda () (let ((landed (dk-peel!))) (sub! (cadr (car landed))))))
    (dk-have! (list 'SUBSET tt xx) (lambda () (mac 'subset-def) (ass)))
    (dk-cite! 'subclass-of-set-is-set tt xx)
    (dk-have-and! (list 'IN xx 'SET) (list 'IN (list 'CARD xx) 'NN))
    (dk-have-and! (list 'IN tt 'SET) univ)
    (dk-cite! 'card-subset-nn xx tt)))

;; THE FINITE UNION OF A FAMILY GIVEN BY A TERM.  BU = (BIG-UNION v D body), with D in SET and
;; CARD(D) in NN in context.  ELEM!, given an index i with (IN i D) in context, lands
;; (AND (IN body[i] SET) (IN (CARD body[i]) NN)) and returns it.  Lands (IN BU SET) and
;; (IN (CARD BU) NN): bu-finite at af := (VNB-LAMBDA ogcv_ D body[ogcv_]), its family
;; hypothesis proved by beta, BU a subset of the union over af.  Beta owes body[i] in SET
;; (a value of a VNB-LAMBDA is a set), so ELEM! runs before each beta.
(define (ogc--bu-term-finite! bu elem!)
  (let* ((v (cadr bu)) (dd (caddr bu)) (body (cadddr bu))
         (af (list 'VNB-LAMBDA 'ogcv_ dd (subst-free v 'ogcv_ body)))
         (fam `(FORALL ogci_ (IMPLIES (IN ogci_ ,dd)
                 (AND (IN (,af ogci_) SET) (IN (CARD (,af ogci_)) NN))))))
    (dk-have! fam
      (lambda ()
        (let* ((landed (dk-peel!))
               (i (car (dk-landed-vars landed dd))))
          (dk-split! (elem! i))
          (if (not (dk-lam-b!)) (dk-conj-close! (lambda () (ass)))))))
    (let* ((concl (dk-cite! 'bu-finite dd af))
           (bua (cadr (cadr concl))))                    ; (AND (IN bua SET) (IN (CARD bua) NN))
      (dk-split! concl)
      (ogc--finite-sub! bua bu
        (lambda (z)
          (let* ((landed (dk-landed (lambda () (bu-me (list 'IN z bu)))))
                 (wm (find-first (lambda (f) (and (dk-head-is? f 'IN) (equal? (caddr f) dd))) landed))
                 (w (if wm (cadr wm) (error "ogc--bu-term-finite!: no index landed"))))
            (dk-split! (elem! w))
            (dk-each-leaf! (lambda () (bu-mi w))
              (lambda ()
                (if (dk-asm? (dk-goal))
                    (ass)
                    (if (not (dk-lam-b!)) (ass)))))))))))

;;; =======================================================================
;;; Membership in the four sets (MAP.md 2.3, first row).

;; The membership iff of a SEP-bodied functoid NAME: unfold it in the goal, then each
;; direction by the separation rules.
(define (ogc--sep-mem! name)
  (dk-peel!)
  (mac name)
  (dk-iff! (lambda (gl) (not (dk-head-is? gl 'IN)))
    (lambda ()
      (let ((h (dk-pick (lambda (f) (and (dk-head-is? f 'IN) (dk-head-is? (caddr f) 'SEP)))
                        "the membership in the separation")))
        (sep-me h)
        (dk-split-all!)
        (dk-conj-close! (lambda () (ass)))))
    (lambda ()
      (dk-split-all!)
      (in-sep! (lambda () (ass))
               (lambda () (dk-conj-close! (lambda () (ass))))))))

(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([s, m], m in connecting-lines(g, s) iff
      (m in power(pts(g)) and (is-line(g, m)
        and (card(intersection(s, m)) in nn and 2 <= card(intersection(s, m)))))))"))
(ogc--sep-mem! 'connecting-lines)
(qed 'og-connecting-lines-mem)

(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([s, x], x in on-connecting-line(g, s) iff
      (x in pts(g) and forsome([m in connecting-lines(g, s)], x in m))))"))
(ogc--sep-mem! 'on-connecting-line)
(qed 'og-on-connecting-line-mem)

(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([s, p, m], m in connecting-lines-through(g, s, p) iff
      (m in connecting-lines(g, s) and p in m)))"))
(ogc--sep-mem! 'connecting-lines-through)
(qed 'og-connecting-lines-through-mem)

(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([s, p, x], x in on-connecting-line-through(g, s, p) iff
      (x in pts(g) and forsome([m in connecting-lines-through(g, s, p)], x in m))))"))
(ogc--sep-mem! 'on-connecting-line-through)
(qed 'og-on-connecting-line-through-mem)

;;; =======================================================================
;;; Lines through two points of s are connecting lines; points on them are on a connecting
;;; line.

;; IMPS les-are-connecting-lines.  LE(x, y) meets s in x and y: 2 <= card by card-two-le,
;; the intersection finite as a part of s.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([s, x in pts(g), y in pts(g)],
      s subset pts(g) implies card(s) in nn implies x in s implies y in s implies not(x = y)
        implies line-through(g, x, y) in connecting-lines(g, s)))"))
(let* ((o (ogc--open!)) (gg (car o)) (s (ogc--s (cadr o) gg)) (x (caddr o)) (y (cadddr o))
       (lxy (list 'LINE-THROUGH gg x y))
       (t (list 'INTERSECTION s lxy)))
  (dk-cite! 'og-line-through-left gg x y)
  (dk-cite! 'og-line-through-right gg x y)
  (let ((iff (dk-cite! 'og-connecting-lines-mem gg s lxy)))
    (ogc--in-power! gg lxy (lambda (z) (ogc--mem-out! gg x y z) (ass)))
    (dk-cite! 'og-line-through-is-line gg x y)
    (ogc--s-set! gg s)
    (ogc--finite-sub! s t (lambda (z) (ogc--inter-out! s lxy z) (ass)))
    (ogc--inter-in! s lxy x)
    (ogc--inter-in! s lxy y)
    (dk-cite! 'card-two-le t x y)
    (ogc--prop! iff (list 'IN lxy (list 'POWER (list 'PTS gg))) (list 'IS-LINE gg lxy)
                (list 'IN (list 'CARD t) 'NN) (list '<= 2 (list 'CARD t)))))
(qed 'og-line-through-connecting)

;; IMPS connecting-line-sufficient-condition, with the guard not(a = b) (MAP.md 1.3: IMPS's
;; x in le(a, b) silently said a /= b).
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([s, a in pts(g), b in pts(g), x],
      s subset pts(g) implies card(s) in nn implies a in s implies b in s implies not(a = b)
        implies x in line-through(g, a, b) implies x in on-connecting-line(g, s)))"))
(let* ((o (ogc--open!)) (gg (car o)) (s (ogc--s (cadr o) gg)) (a (caddr o)) (b (cadddr o))
       (x (cadr (dk-goal)))
       (lab (list 'LINE-THROUGH gg a b)))
  (dk-cite! 'og-line-through-connecting gg s a b)
  (ogc--mem-out! gg a b x)
  (let* ((iff (dk-cite! 'og-on-connecting-line-mem gg s x))
         (ex (caddr (caddr iff))))
    (dk-have! ex (lambda () (ogc--witness! (list lab))))
    (ogc--prop! iff (list 'IN x (list 'PTS gg)) ex)))
(qed 'og-ocl-sufficient)

;;; =======================================================================
;;; The characterization of on-connecting-line.

;; IMPS on%connecting%line-characterization, without the trace: a point is on a connecting
;; line of s iff it is on the line through two distinct points of s.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([s, x], s subset pts(g) implies card(s) in nn implies
      (x in on-connecting-line(g, s) iff
        forsome([a in s, b in s], not(a = b) and x in line-through(g, a, b)))))"))
(let* ((landed (dk-peel!)) (gg (ogc--g)) (s (ogc--s landed gg))
       (x (cadr (cadr (dk-goal)))))
  (dk-iff! (lambda (gl) (dk-head-is? gl 'FORSOME))
    (lambda ()
      (let* ((rhs (ogc--iff-out! (dk-cite! 'og-on-connecting-line-mem gg s x)))
             (m (dk-skolem! (caddr rhs)))
             (t (list 'INTERSECTION s m)))
        (ogc--iff-out! (dk-cite! 'og-connecting-lines-mem gg s m))
        (ogc--s-set! gg s)
        (ogc--inter-set! s m)
        (let* ((ab (ogc--two! (dk-cite! 'card-two-elements t))) (a (car ab)) (b (cadr ab)))
          (ogc--inter-out! s m a)
          (ogc--inter-out! s m b)
          (ogc--pt! gg s a)
          (ogc--pt! gg s b)
          (dk-cite! 'og-line-is-line-through gg m a b)
          (dk-rewrite-h! (list 'IN x m) m (list 'LINE-THROUGH gg a b))
          (ogc--witness! (list a b)))))
    (lambda ()
      (let* ((ab (ogc--two! (dk-pick (lambda (f) (dk-head-is? f 'FORSOME)) "the two points")))
             (a (car ab)) (b (cadr ab)))
        (ogc--pt! gg s a)
        (ogc--pt! gg s b)
        (dk-cite! 'og-ocl-sufficient gg s a b x)
        (ass)))))
(qed 'og-ocl-iff)

;;; =======================================================================
;;; Finiteness on a line.

;; A line through two points meets another line l in at most one point, unless it is l:
;; finite.  At a = b the line through a and a is {a} (coll(a, a, u) is false), so the
;; hypothesis is asked only for a /= b.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([l, a in pts(g), b in pts(g)],
      is-line(g, l) implies (not(a = b) implies not(line-through(g, a, b) = l))
        implies (intersection(line-through(g, a, b), l) in set
                 and card(intersection(line-through(g, a, b), l)) in nn)))"))
(let* ((o (ogc--open!)) (gg (car o)) (a (caddr o)) (b (cadddr o))
       (l (caddr (dk-pick (lambda (f) (dk-head-is? f 'IS-LINE)) "is-line(g, l)")))
       (imp (dk-pick (lambda (f) (dk-head-is? f 'IMPLIES)) "the hypothesis on a /= b"))
       (lab (list 'LINE-THROUGH gg a b))
       (t (list 'INTERSECTION lab l))
       (univ `(FORALL ogcu_ (IMPLIES (IN ogcu_ ,t) (FORALL ogcw_ (IMPLIES (IN ogcw_ ,t) (= ogcu_ ogcw_)))))))
  (ogc--pts-set! gg)
  (dk-cite! 'og-line-subset-pts gg l)
  (dk-cite! 'subclass-of-set-is-set l (list 'PTS gg))
  (dk-have! (list 'OR (list 'IN lab 'SET) (list 'IN l 'SET)) (lambda () (ogc--prop! (list 'IN l 'SET))))
  (dk-cite! 'intersection-set-closure lab l)
  (dk-have! univ
    (lambda ()
      (let* ((landed (dk-peel!))
             (uv (dk-landed-vars landed t)) (u (car uv)) (v (cadr uv)))
        (ogc--inter-out! lab l u)
        (ogc--inter-out! lab l v)
        (let* ((du (ogc--mem-out! gg a b u))
               (dv (ogc--mem-out! gg a b v)))
          (ogc--case! (list '= a b)
            (lambda ()
              ;; the line through a and a: u = a and v = a
              (dk-have! (list '= a a) (lambda () (rfl)))
              (for-each
               (lambda (w d)
                 (let* ((d2 (dk-rewrite-h! d b a))
                        (nc (dk-cite! 'og-coll-distinct-12 gg a a w)))
                   (ogc--by-prop! (list '= w a) d2 nc (list '= a a))))
               (list u v) (list du dv))
              (subst (list '= u a))
              (subst (list '= v a))
              (rfl))
            (lambda ()
              (detach! imp)
              (dk-cite! 'og-line-through-is-line gg a b)
              (let ((eqn (dk-cite! 'og-lines-meet-once gg lab l u)))
                (dk-rewrite-h! (list 'IN v t) t (caddr eqn))
                (dk-cite! 'membership-implies-sethood u (list 'PTS gg))
                (dk-cite! 'pair-self-eq u v)
                (subst (list '= v u))
                (rfl))))))))
  (dk-cite! 'card-at-most-one-nn t)
  (dk-conj-close! (lambda () (ass))))
(qed 'og-line-through-meet-line-finite)

;; The fan of lines from a through the points of a finite s meets a line l in finitely many
;; points, when none of those lines is l.
(sp (make-wff '(FORALL g (IMPLIES (IS-ORDERED-GEOMETRY g)
   (FORALL s (FORALL l (FORALL a (IMPLIES (IN a (PTS g))
     (IMPLIES (SUBSET s (PTS g)) (IMPLIES (IN (CARD s) NN) (IMPLIES (IS-LINE g l)
       (IMPLIES (FORALL b (IMPLIES (IN b s) (IMPLIES (NOT (= a b)) (NOT (= (LINE-THROUGH g a b) l)))))
         (AND (IN (BIG-UNION ogw_ s (INTERSECTION (LINE-THROUGH g a ogw_) l)) SET)
              (IN (CARD (BIG-UNION ogw_ s (INTERSECTION (LINE-THROUGH g a ogw_) l))) NN))))))))))))))
(let* ((o (ogc--open!)) (gg (car o)) (s (ogc--s (cadr o) gg)) (a (caddr o))
       (bu (cadr (cadr (dk-goal))))
       (l (caddr (dk-pick (lambda (f) (dk-head-is? f 'IS-LINE)) "is-line(g, l)")))
       (hb (dk-pick (lambda (f) (dk-head-is? f 'FORALL)) "the hypothesis on the lines")))
  (ogc--s-set! gg s)
  (ogc--bu-term-finite! bu
    (lambda (i)
      (ogc--pt! gg s i)
      (dk-have! `(IMPLIES (NOT (= ,a ,i)) (NOT (= (LINE-THROUGH ,gg ,a ,i) ,l)))
        (lambda () (di) (dk-apply! hb i) (ass)))
      (dk-cite! 'og-line-through-meet-line-finite gg l a i)))
  (dk-conj-close! (lambda () (ass))))
(qed 'og-line-through-fan-finite)

;; IMPS finitely-many-on%connecting%line: a line that is not a connecting line of a finite s
;; meets the points on connecting lines of s in a finite set.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([s, l],
      s subset pts(g) implies card(s) in nn implies is-line(g, l)
        implies not(l in connecting-lines(g, s))
        implies card(intersection(on-connecting-line(g, s), l)) in nn))"))
(let* ((landed (dk-peel!)) (gg (ogc--g)) (s (ogc--s landed gg))
       (t (cadr (cadr (dk-goal))))
       (ocl (cadr t)) (l (caddr t))
       (big `(BIG-UNION ogu_ ,s (BIG-UNION ogw_ ,s (INTERSECTION (LINE-THROUGH ,gg ogu_ ogw_) ,l))))
       (ncl (list 'NOT (list 'IN l (list 'CONNECTING-LINES gg s)))))
  (ogc--s-set! gg s)
  (ogc--bu-term-finite! big
    (lambda (i)
      (ogc--pt! gg s i)
      (dk-have! `(FORALL ogcb_ (IMPLIES (IN ogcb_ ,s)
                   (IMPLIES (NOT (= ,i ogcb_)) (NOT (= (LINE-THROUGH ,gg ,i ogcb_) ,l)))))
        (lambda ()
          (let* ((ls (dk-peel!)) (b (car (dk-landed-vars ls s))) (lib (list 'LINE-THROUGH gg i b)))
            (ogc--pt! gg s b)
            (dk-cite! 'og-line-through-connecting gg s i b)
            (di)
            (dk-rewrite-h! (list 'IN lib (list 'CONNECTING-LINES gg s)) lib l)
            (ai ncl))))
      (dk-cite! 'og-line-through-fan-finite gg s l i)))
  (ogc--finite-sub! big t
    (lambda (z)
      (ogc--inter-out! ocl l z)
      (let* ((ab (ogc--two! (ogc--iff-out! (dk-cite! 'og-ocl-iff gg s z)))) (a (car ab)) (b (cadr ab)))
        (dk-each-leaf! (lambda () (bu-mi a))
          (lambda ()
            (if (dk-asm? (dk-goal))
                (ass)
                (dk-each-leaf! (lambda () (bu-mi b))
                  (lambda ()
                    (if (dk-asm? (dk-goal))
                        (ass)
                        (ogc--inter-in! (list 'LINE-THROUGH gg a b) l z))))))))))
  (ass))
(qed 'og-ocl-meet-line-finite)

;;; =======================================================================
;;; Connecting lines through a point.

;; m in connecting-lines(g, s), p in m, x in m, x in pts(g) in context: land
;; x in on-connecting-line-through(g, s, p).
(define (ogc--in-oclt! gg s p x m)
  (let* ((clt (list 'CONNECTING-LINES-THROUGH gg s p))
         (i1 (dk-cite! 'og-connecting-lines-through-mem gg s p m))
         (mc (ogc--by-prop! (list 'IN m clt) i1 (list 'IN m (list 'CONNECTING-LINES gg s)) (list 'IN p m)))
         (i2 (dk-cite! 'og-on-connecting-line-through-mem gg s p x))
         (ex (caddr (caddr i2))))
    (dk-have! ex (lambda () (ogc--witness! (list m))))
    (ogc--by-prop! (list 'IN x (list 'ON-CONNECTING-LINE-THROUGH gg s p)) i2 (list 'IN x (list 'PTS gg)) ex)))

;; IMPS on%connecting%line%through-characterization, without the trace: a point is on a
;; connecting line of s through p iff it is on the line through p and a point a /= p of s,
;; that line being a connecting line.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([s, p in pts(g), x], s subset pts(g) implies card(s) in nn implies
      (x in on-connecting-line-through(g, s, p) iff
        forsome([a in s], not(a = p)
          and (line-through(g, p, a) in connecting-lines(g, s) and x in line-through(g, p, a))))))"))
(let* ((o (ogc--open!)) (gg (car o)) (s (ogc--s (cadr o) gg)) (p (caddr o))
       (x (cadr (cadr (dk-goal)))))
  (dk-iff! (lambda (gl) (dk-head-is? gl 'FORSOME))
    (lambda ()
      (let* ((rhs (ogc--iff-out! (dk-cite! 'og-on-connecting-line-through-mem gg s p x)))
             (m (dk-skolem! (caddr rhs)))
             (cl (list 'CONNECTING-LINES gg s))
             (t (list 'INTERSECTION s m)))
        (ogc--iff-out! (dk-cite! 'og-connecting-lines-through-mem gg s p m))
        (ogc--iff-out! (dk-cite! 'og-connecting-lines-mem gg s m))
        (ogc--s-set! gg s)
        (ogc--inter-set! s m)
        (let* ((ab (ogc--two! (dk-cite! 'card-two-elements t))) (a (car ab)) (b (cadr ab))
               ;; the point c of s on m other than p, once not(c = p) is in context
               (finish!
                (lambda (c)
                  (ogc--inter-out! s m c)
                  (ogc--pt! gg s c)
                  (dk-cite! 'neq-sym c p)
                  (let ((lpc (list 'LINE-THROUGH gg p c)))
                    (dk-cite! 'og-line-is-line-through gg m p c)
                    (dk-rewrite-h! (list 'IN m cl) m lpc)
                    (dk-rewrite-h! (list 'IN x m) m lpc)
                    (ogc--witness! (list c))))))
          (ogc--case! (list '= a p)
            (lambda ()
              (dk-have! (list 'NOT (list '= b p))
                (lambda ()
                  (di)
                  (dk-have! (list '= a b) (lambda () (subst (list '= a p)) (subst (list '= b p)) (rfl)))
                  (ai (list 'NOT (list '= a b)))))
              (finish! b))
            (lambda () (finish! a))))))
    (lambda ()
      (let* ((a (dk-skolem! (dk-pick (lambda (f) (dk-head-is? f 'FORSOME)) "the point a")))
             (lpa (list 'LINE-THROUGH gg p a)))
        (ogc--pt! gg s a)
        (dk-cite! 'og-line-through-left gg p a)
        (ogc--mem-out! gg p a x)
        (ogc--in-oclt! gg s p x lpa)))))
(qed 'og-oclt-iff)

;; IMPS finitely-many-on%connecting%line%through: a line not through p meets the points on
;; connecting lines of s through p in a finite set -- the fan from p.
(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([s, l, p in pts(g)],
      s subset pts(g) implies card(s) in nn implies is-line(g, l) implies not(p in l)
        implies card(intersection(on-connecting-line-through(g, s, p), l)) in nn))"))
(let* ((o (ogc--open!)) (gg (car o)) (s (ogc--s (cadr o) gg)) (p (caddr o))
       (t (cadr (cadr (dk-goal))))
       (oclt (cadr t)) (l (caddr t))
       (fan `(BIG-UNION ogw_ ,s (INTERSECTION (LINE-THROUGH ,gg ,p ogw_) ,l))))
  (ogc--s-set! gg s)
  (dk-have! `(FORALL ogcb_ (IMPLIES (IN ogcb_ ,s)
               (IMPLIES (NOT (= ,p ogcb_)) (NOT (= (LINE-THROUGH ,gg ,p ogcb_) ,l)))))
    (lambda ()
      (let* ((ls (dk-peel!)) (b (car (dk-landed-vars ls s))) (lpb (list 'LINE-THROUGH gg p b)))
        (ogc--pt! gg s b)
        (dk-cite! 'og-line-through-left gg p b)
        (di)
        (dk-rewrite-h! (list 'IN p lpb) lpb l)
        (ai (list 'NOT (list 'IN p l))))))
  (dk-split! (dk-cite! 'og-line-through-fan-finite gg s l p))
  (ogc--finite-sub! fan t
    (lambda (z)
      (ogc--inter-out! oclt l z)
      (let ((a (dk-skolem! (ogc--iff-out! (dk-cite! 'og-oclt-iff gg s p z)))))
        (dk-each-leaf! (lambda () (bu-mi a))
          (lambda ()
            (if (dk-asm? (dk-goal))
                (ass)
                (ogc--inter-in! (list 'LINE-THROUGH gg p a) l z)))))))
  (ass))
(qed 'og-oclt-meet-line-finite)

;;; =======================================================================
;;; IMPS sylvester-lemma-2: if c is collinear with two points a, b of s and is on no
;;; connecting line of s through the point p of s, then the four points are distinct and c is
;;; not in s.  The line through a and b is a connecting line containing c, so it misses p;
;;; and c in s would put c on the connecting line through p and c.

(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([s, a in pts(g), b in pts(g), c in pts(g), p in pts(g)],
      s subset pts(g) implies card(s) in nn implies is-collinear(g, a, b, c)
        implies a in s implies b in s implies p in s
        implies not(c in on-connecting-line-through(g, s, p))
        implies (not(a = b) and (not(a = p) and (not(a = c) and (not(b = p)
                  and (not(b = c) and (not(p = c) and not(c in s)))))))))"))
(let* ((o (ogc--open!)) (gg (car o)) (s (ogc--s (cadr o) gg))
       (a (list-ref o 2)) (b (list-ref o 3)) (c (list-ref o 4)) (p (list-ref o 5))
       (lab (list 'LINE-THROUGH gg a b))
       (noclt (list 'NOT (list 'IN c (list 'ON-CONNECTING-LINE-THROUGH gg s p))))
       (np (list 'NOT (list 'IN p lab))))
  (dk-split! (dk-cite! 'og-coll-distinct gg a b c))
  (dk-cite! 'og-line-through-connecting gg s a b)
  (dk-cite! 'og-line-through-left gg a b)
  (dk-cite! 'og-line-through-right gg a b)
  (ogc--mem-in! gg a b c (list 'IS-COLLINEAR gg a b c))
  ;; p is not on the line through a and b
  (dk-have! np
    (lambda ()
      (di)
      (ogc--in-oclt! gg s p c lab)
      (ai noclt)))
  ;; hence p differs from a, b and c
  (for-each
   (lambda (q)
     (dk-have! (list 'NOT (list '= q p))
       (lambda ()
         (di)
         (dk-have! (list 'IN p lab) (lambda () (subst (list '= p q)) (ass)))
         (ai np))))
   (list a b))
  (dk-have! (list 'NOT (list '= p c))
    (lambda ()
      (di)
      (dk-have! (list 'IN p lab) (lambda () (subst (list '= p c)) (ass)))
      (ai np)))
  ;; c is not in s
  (dk-have! (list 'NOT (list 'IN c s))
    (lambda ()
      (di)
      (let ((lpc (list 'LINE-THROUGH gg p c)))
        (dk-cite! 'og-line-through-connecting gg s p c)
        (dk-cite! 'og-line-through-left gg p c)
        (dk-cite! 'og-line-through-right gg p c)
        (ogc--in-oclt! gg s p c lpc)
        (ai noclt))))
  (dk-conj-close! (lambda () (ass))))
(qed 'og-sylvester-2)

