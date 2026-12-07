;;; og-sylvester.scm -- ordered geometry, part 4: lines escape finite sets, the four lemmas and
;;; the Sylvester-Gallai theorem.  Sylvester-Gallai port, batch C, second part
;;; (scratchpad/sylvester/MAP.md 2.3).  Helper prefix: ogs-.
;;;
;;; Source: the IMPS formalization, ~/imps/geometry/cardinality.t (lines-are-infinite) and
;;; ~/imps/geometry/sylvester.t (sylvester-lemma-1, -3, -4 and sylvester; sylvester-lemma-2 is
;;; og-sylvester-2, og-connecting.scm).  Every statement reads
;;;
;;;     forall([g], is-ordered-geometry(g) implies phi)
;;;
;;; with the point variables guarded `in pts(g)'; a finite set s of points carries the
;;; antecedent pair `s subset pts(g) implies card(s) in nn implies' (IMPS f_indic_q{s}).
;;;
;;; THE ARGUMENT (as in the IMPS proofs).
;;;   og-line-escapes-finite   a line is not covered by a finite set: on l = LE(a, b) take, by
;;;                            the empty segment lemma, a point x of (s inters l) \ {a} with no
;;;                            such point between a and x; a point strictly between a and x is
;;;                            on l and, being outside that set, outside s.
;;;   og-sylvester-1           s not collinear: three points x, y, z of s, not collinear.  The
;;;                            line LE(x, y) avoids z, so it meets the points on connecting
;;;                            lines through z in a finite set; a point c of LE(x, y) outside
;;;                            that set is the point asked for (c is neither x nor y, since
;;;                            those are on connecting lines through z).
;;;   og-sylvester-3           THE EXTREMAL CHOICE.  With a, b, c, p of lemma 1, the line
;;;                            LE(p, c) is not a connecting line, so its points on connecting
;;;                            lines form a finite set; minus p it still holds c, and the empty
;;;                            segment lemma gives a point x of it with no such point between p
;;;                            and x.  x replaces c.
;;;   og-sylvester-4-ray       (extra row) the order step of lemma 4.
;;;   og-sylvester-4           three points of s on a line l through x (x not in s) give the
;;;                            betweenness pattern x1, x2, x3.
;;;   og-sylvester-gallai      c (lemma 3) is on a connecting line m.  If m does not meet s in
;;;                            exactly two points, lemma 4 gives x1, x2, x3 on m; x1 is not on
;;;                            LE(p, c), and if LE(x1, p) does not meet s in exactly two
;;;                            points, a third point z of s on it and weak Pasch (or its other
;;;                            form) give a point on a connecting line strictly between p and c,
;;;                            against lemma 3.
;;;   og-sylvester-gallai-maximal  the same for the second notion of a line.
;;;
;;; FINITENESS.  A subset of a finite set is finite by card-subset-nn, with the sethood from
;;; s subset pts(g) (ogs--finite-sub!, as og-connecting.scm's ogc--finite-sub!).  Not
;;; dk-finite-sub!: it cites card-nn-is-set, which loads far below this file.

;;; =======================================================================
;;; helpers (prefix ogs-).  The first block repeats helpers of og-connecting.scm (prefix ogc-)
;;; and og-order.scm (prefix ogo-): each theorem file has its own environment.

;; The geometry g of the hypothesis IS-ORDERED-GEOMETRY(g) in context.
(define (ogs--g)
  (cadr (dk-pick (lambda (f) (dk-head-is? f 'IS-ORDERED-GEOMETRY)) "IS-ORDERED-GEOMETRY(g)")))

;; Close the focus goal by propositional logic from the formulas FS alone (each in context).
(define (ogs--prop! . fs)
  (if (apply dk-only! fs) (prop)))

;; Prove CLAIM on a lane from the formulas FS by propositional logic; return CLAIM.
(define (ogs--by-prop! claim . fs)
  (dk-have! claim (lambda () (apply ogs--prop! fs)))
  claim)

;; Cite each (THM ARG ...) of CITES in order; return the instances.
(define (ogs--cites! cites)
  (dk-map-ordered (lambda (c) (apply dk-cite! c)) cites))

;; Close the focus goal by `prop' from the hypotheses HYPS and the instances of CITES.
(define (ogs--close! hyps cites)
  (apply ogs--prop! (append hyps (ogs--cites! cites))))

;; Peel the statement; return (g landed p1 p2 ...), the points typed in pts(g) in binder order.
(define (ogs--open!)
  (let* ((landed (dk-peel!))
         (gg (ogs--g))
         (ps (dk-landed-vars landed (list 'PTS gg))))
    (cons gg (cons landed ps))))

;; The finite set s of the antecedent (SUBSET s (PTS g)) among LANDED.
(define (ogs--s landed gg)
  (let ((f (find-first (lambda (f) (and (dk-head-is? f 'SUBSET) (equal? (caddr f) (list 'PTS gg))))
                       landed)))
    (if (not f) (error "ogs--s: no s subset pts(g) landed"))
    (cadr f)))

;; An IFF instance in context, its left side in context: land the right side (split when a
;; conjunction) and return it.
(define (ogs--iff-out! iff)
  (let ((rhs (caddr iff)))
    (if (not (dk-asm? rhs))
        (begin (ai iff)
               (detach! (list 'IMPLIES (cadr iff) rhs))))
    (if (dk-head-is? rhs 'AND) (dk-split! rhs))
    rhs))

;; x in line-through(g, a, b) in context: land x in pts(g) and return the disjunction
;; x = a or (x = b or coll(a, b, x)).
(define (ogs--mem-out! gg a b x)
  (caddr (ogs--iff-out! (dk-cite! 'og-line-through-mem gg a b x))))

;; The claim x in line-through(g, a, b), x typed, from the facts FS.
(define (ogs--mem-in! gg a b x . fs)
  (let ((iff (dk-cite! 'og-line-through-mem gg a b x))
        (c (list 'IN x (list 'LINE-THROUGH gg a b))))
    (dk-have! c (lambda () (apply ogs--prop! iff (list 'IN x (list 'PTS gg)) fs)))
    c))

;; The cases P and not(P) of the current goal.
(define (ogs--case! p then-body else-body)
  (let ((node (proof-state-focus *ps*)))
    (dk-have-cases! (dk-goal) p then-body else-body)
    (if (not (sequent-node-grounded? node)) (dk-ass-on! node))))

;; The goal a tower of FORSOMEs and ANDs: instantiate the FORSOMEs at TERMS in order, close
;; every conjunct from context (a conjunct that is itself an existential in context included).
(define (ogs--witness! terms)
  (ew (car terms))
  (dk-conj-close!
    (lambda ()
      (cond ((dk-asm? (dk-goal)) (ass))
            ((dk-head-is? (dk-goal) 'FORSOME) (ogs--witness! (cdr terms)))
            (#t (ass))))))

;; F into the context: F itself when there, else proved by the collinearity search (a
;; collinearity, an inequality derived from one, a non-collinearity by contradiction, a
;; betweenness from its mirror).  Returns F.
(define (ogs--get! f)
  (if (not (dk-asm? f)) (dk-have! f (lambda () (dk-coll!))))
  f)

;; not(p = q) into the context by contradiction: assume p = q, and the collinearity search
;; finds the contradiction on the merged points (IMPS: inequality-killer).
(define (ogs--neq! p q)
  (let ((f (list 'NOT (list '= p q))))
    (if (not (dk-asm? f)) (dk-have! f (lambda () (di) (dk-coll!))))
    f))

;; not(p = q) into the context from not(q = p) (neq-sym) when that is there, else as ogs--neq!.
(define (ogs--neq-get! p q)
  (let ((f (list 'NOT (list '= p q))))
    (cond ((dk-asm? f) f)
          ((dk-asm? (list 'NOT (list '= q p))) (dk-cite! 'neq-sym q p) f)
          (#t (ogs--neq! p q)))))

;; (IN (PTS g) SET), from the structure hypothesis.
(define (ogs--pts-set! gg)
  (let ((f (list 'IN (list 'PTS gg) 'SET)))
    (if (not (dk-asm? f))
        (dk-have! f (lambda ()
                      (mac-h 'is-ordered-geometry (list 'IS-ORDERED-GEOMETRY gg))
                      (dk-split-all!)
                      (ass))))
    f))

;; z in s, s subset pts(g) in context: land z in pts(g).
(define (ogs--pt! gg s z)
  (if (not (dk-asm? (list 'IN z (list 'PTS gg))))
      (dk-cite! 'subset-mem-fwd s (list 'PTS gg) z)))

;; s subset pts(g) in context: land s in SET (from pts(g) in SET).
(define (ogs--s-set! gg s)
  (ogs--pts-set! gg)
  (if (not (dk-asm? (list 'IN s 'SET)))
      (dk-cite! 'subclass-of-set-is-set s (list 'PTS gg))))

;; KNOWN, one of (IN a SET), (IN b SET), in context: land intersection(a, b) in SET.
(define (ogs--inter-set! a b known)
  (dk-have! (list 'OR (list 'IN a 'SET) (list 'IN b 'SET)) (lambda () (ogs--prop! known)))
  (dk-cite! 'intersection-set-closure a b))

;; z in a and z in b in context: land z in intersection(a, b).
(define (ogs--inter-in! a b z)
  (let ((iff (dk-cite! 'intersection-membership a b z)))
    (ogs--by-prop! (list 'IN z (list 'INTERSECTION a b)) iff (list 'IN z a) (list 'IN z b))))

;; z in intersection(a, b) in context: land z in a and z in b.
(define (ogs--inter-out! a b z)
  (ogs--iff-out! (dk-cite! 'intersection-membership a b z)))

;; Skolemize the existential tower EX (in context) N times, each time the FORSOME the last
;; step landed; return the eigenvariables in order.
(define (ogs--skolems! ex n)
  (let loop ((ex ex) (n n) (acc '()))
    (if (= n 0)
        (reverse acc)
        (let* ((v #f)
               (landed (dk-landed (lambda () (set! v (dk-skolem! ex)))))
               (nxt (find-first (lambda (f) (dk-head-is? f 'FORSOME)) landed)))
          (if (and (> n 1) (not nxt)) (error "ogs--skolems!: no further existential landed"))
          (loop nxt (- n 1) (cons v acc))))))

;; The claim (SUBSET TT XX): SUB!, given z with z in TT in context, proves z in XX.  Returns
;; the universal forall z. z in TT => z in XX, also landed.
(define (ogs--subset! xx tt sub!)
  (let ((univ (list 'FORALL 'ogsq_ (list 'IMPLIES (list 'IN 'ogsq_ tt) (list 'IN 'ogsq_ xx)))))
    (dk-have! univ (lambda () (let ((landed (dk-peel!))) (sub! (cadr (car landed))))))
    (dk-have! (list 'SUBSET tt xx) (lambda () (mac 'subset-def) (ass)))
    univ))

;; TT in SET from (SUBSET TT XX), XX in SET; and CARD(TT) in NN from CARD(XX) in NN (as
;; og-connecting.scm's ogc--finite-sub!).  Lands both and returns the second.
(define (ogs--finite-sub! xx tt sub!)
  (let ((univ (ogs--subset! xx tt sub!)))
    (dk-cite! 'subclass-of-set-is-set tt xx)
    (dk-have-and! (list 'IN xx 'SET) (list 'IN (list 'CARD xx) 'NN))
    (dk-have-and! (list 'IN tt 'SET) univ)
    (dk-cite! 'card-subset-nn xx tt)))

;; THE SET MINUS A POINT, difference(u, pair(a, a)); a in SET in context.
;; z in it in context: land z in u and not(z = a).
(define (ogs--minus-out! u a z)
  (let ((pa (list 'PAIR a a)))
    (ogs--iff-out! (dk-cite! 'difference-membership u pa z))
    (dk-have! (list 'NOT (list '= z a))
      (lambda ()
        (di)
        (dk-have! (list 'IN z pa) (lambda () (subst (list '= z a)) (dk-cite! 'pair-self-member a) (ass)))
        (ogs--prop! (list 'IN z pa) (list 'NOT (list 'IN z pa)))))))

;; z in u and not(z = a) in context: land z in difference(u, pair(a, a)).
(define (ogs--minus-in! u a z)
  (let* ((pa (list 'PAIR a a))
         (iff (dk-cite! 'difference-membership u pa z))
         (np (list 'NOT (list 'IN z pa))))
    (dk-have! np
      (lambda ()
        (di)
        (dk-cite! 'pair-self-eq a z)
        (ogs--prop! (list '= z a) (list 'NOT (list '= z a)))))
    (ogs--by-prop! (list 'IN z (list 'DIFFERENCE u pa)) iff (list 'IN z u) np)))

;; m in connecting-lines(g, s), p in m, x in m, x in pts(g) in context: land
;; x in on-connecting-line-through(g, s, p).  (og-connecting.scm's ogc--in-oclt!.)
(define (ogs--in-oclt! gg s p x m)
  (let* ((clt (list 'CONNECTING-LINES-THROUGH gg s p))
         (i1 (dk-cite! 'og-connecting-lines-through-mem gg s p m))
         (mc (ogs--by-prop! (list 'IN m clt) i1 (list 'IN m (list 'CONNECTING-LINES gg s)) (list 'IN p m)))
         (i2 (dk-cite! 'og-on-connecting-line-through-mem gg s p x))
         (ex (caddr (caddr i2))))
    (dk-have! ex (lambda () (ogs--witness! (list m))))
    (ogs--by-prop! (list 'IN x (list 'ON-CONNECTING-LINE-THROUGH gg s p)) i2 (list 'IN x (list 'PTS gg)) ex)))

;; v in s and not(x in s) in context: land not(x = v).
(define (ogs--neq-out! x v s)
  (dk-have! (list 'NOT (list '= x v))
    (lambda ()
      (di)
      (dk-have! (list 'IN x s) (lambda () (subst (list '= x v)) (ass)))
      (ogs--prop! (list 'IN x s) (list 'NOT (list 'IN x s))))))

;;; =======================================================================
;;; IMPS lines-are-infinite: a line is not contained in a finite set.  IMPS takes the finite
;;; set to be a set of points; here s is any finite set (s in set, card(s) in nn).

(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([l, s], is-line(g, l) implies s in set implies card(s) in nn
      implies forsome([x in l], not(x in s))))"))
(let* ((landed (dk-peel!)) (gg (ogs--g)) (pp (list 'PTS gg))
       (l (caddr (find-first (lambda (f) (dk-head-is? f 'IS-LINE)) landed)))
       (s (cadr (find-first (lambda (f) (and (dk-head-is? f 'IN) (eq? (caddr f) 'SET))) landed))))
  (ogs--pts-set! gg)
  (dk-cite! 'og-line-subset-pts gg l)
  (let* ((ab (ogs--skolems! (dk-cite! 'og-line-two-points gg l) 2)) (a (car ab)) (b (cadr ab))
         (lab (list 'LINE-THROUGH gg a b))
         (u (list 'INTERSECTION s l))
         (t (list 'DIFFERENCE u (list 'PAIR a a)))
         (nonempty (list 'FORSOME 'ogsw_ (list 'IN 'ogsw_ t))))
    (ogs--pt! gg l a)
    (ogs--pt! gg l b)
    (dk-cite! 'membership-implies-sethood a pp)
    (dk-cite! 'og-line-is-line-through gg l a b)                 ; l = LE(a, b)
    ;; t = (s inters l) \ {a}: a finite set of points
    (ogs--inter-set! s l (list 'IN s 'SET))
    (ogs--finite-sub! s u (lambda (z) (ogs--inter-out! s l z) (ass)))
    (ogs--finite-sub! u t (lambda (z) (ogs--minus-out! u a z) (ass)))
    (ogs--subset! pp t
      (lambda (z) (ogs--minus-out! u a z) (ogs--inter-out! s l z) (ogs--pt! gg l z) (ass)))
    (ogs--case! nonempty
      ;; t has a member: take x in t with no member of t between a and x
      (lambda ()
        (let* ((x (dk-skolem! (dk-cite! 'og-empty-segment gg a t)))
               (mins (dk-pick (lambda (f) (and (dk-head-is? f 'FORALL) (dk-contains? f x) (dk-contains? f t)))
                              "x minimal in t")))
          (ogs--minus-out! u a x)
          (ogs--inter-out! s l x)
          (ogs--pt! gg l x)
          (dk-cite! 'neq-sym x a)
          ;; a point y strictly between a and x is on l
          (let ((y (dk-skolem! (dk-cite! 'og-exists-middle gg a x))))
            (ogs--get! (list 'IS-COLLINEAR gg a x y))
            (dk-cite! 'og-line-through-left gg a b)
            (dk-rewrite-h! (list 'IN x l) l lab)
            (dk-cite! 'og-line-through-closed gg a b a x y)
            (dk-rewrite-h! (list 'IN y lab) lab l)
            (ogs--case! (list 'IN y s)
              ;; y in s: y is in t and between a and x, against the choice of x
              (lambda ()
                (dk-cite! 'og-bet-distinct-12 gg a y x)
                (dk-cite! 'neq-sym a y)
                (ogs--inter-in! s l y)
                (ogs--minus-in! u a y)
                (let ((nb (dk-apply! mins y)))
                  (ogs--prop! (list 'IS-BETWEEN gg a y x) nb)))
              (lambda () (ogs--witness! (list y)))))))
      ;; t is empty: b is not in s
      (lambda ()
        (ogs--case! (list 'IN b s)
          (lambda ()
            (dk-cite! 'neq-sym a b)
            (ogs--inter-in! s l b)
            (ogs--minus-in! u a b)
            (dk-have! nonempty (lambda () (ogs--witness! (list b))))
            (ogs--prop! nonempty (list 'NOT nonempty)))
          (lambda () (ogs--witness! (list b))))))))
(qed 'og-line-escapes-finite)

;;; =======================================================================
;;; IMPS sylvester-lemma-1: a finite set of points that is not collinear has two points a, b
;;; and a point c collinear with them that lies on no connecting line through a third point p
;;; of the set.  (The four points are guarded in pts(g).)

(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([s], s subset pts(g) implies card(s) in nn implies not(is-collinear-set(g, s))
      implies forsome([a in pts(g), b in pts(g), c in pts(g), p in pts(g)],
        is-collinear(g, a, b, c) and (a in s and (b in s and (p in s
          and not(c in on-connecting-line-through(g, s, p))))))))"))
(let* ((landed (dk-peel!)) (gg (ogs--g)) (s (ogs--s landed gg))
       (ncs (list 'NOT (list 'IS-COLLINEAR-SET gg s)))
       ;; three distinct points of s, not collinear
       (ee `(FORSOME ogsx_ (AND (IN ogsx_ ,s) (FORSOME ogsy_ (AND (IN ogsy_ ,s) (FORSOME ogsz_ (AND (IN ogsz_ ,s)
              (AND (NOT (= ogsx_ ogsy_)) (AND (NOT (= ogsx_ ogsz_)) (AND (NOT (= ogsy_ ogsz_))
                (NOT (IS-COLLINEAR ,gg ogsx_ ogsy_ ogsz_)))))))))))))
  (ogs--case! ee
    (lambda ()
      (let* ((xyz (ogs--skolems! ee 3)) (x (car xyz)) (y (cadr xyz)) (z (caddr xyz))
             (pp (list 'PTS gg))
             (lxy (list 'LINE-THROUGH gg x y))
             (oclt (list 'ON-CONNECTING-LINE-THROUGH gg s z))
             (t (list 'INTERSECTION oclt lxy))
             (nz (list 'NOT (list 'IN z lxy))))
        (for-each (lambda (v) (ogs--pt! gg s v)) xyz)
        (ogs--pts-set! gg)
        (dk-cite! 'og-line-through-is-line gg x y)
        (dk-cite! 'neq-sym x z)
        (dk-cite! 'neq-sym y z)
        ;; z is not on the line through x and y
        (dk-have! nz
          (lambda ()
            (di)
            (ogs--prop! (ogs--mem-out! gg x y z) (list 'NOT (list '= z x)) (list 'NOT (list '= z y))
                        (list 'NOT (list 'IS-COLLINEAR gg x y z)))))
        ;; so the line meets the points on connecting lines through z in a finite set
        (dk-cite! 'og-oclt-meet-line-finite gg s lxy z)
        (dk-cite! 'og-line-subset-pts gg lxy)
        (dk-cite! 'subclass-of-set-is-set lxy pp)
        (ogs--inter-set! oclt lxy (list 'IN lxy 'SET))
        ;; and has a point c outside it
        (let* ((c (dk-skolem! (dk-cite! 'og-line-escapes-finite gg lxy t)))
               (noc (list 'NOT (list 'IN c oclt))))
          (dk-have! noc
            (lambda ()
              (di)
              (ogs--inter-in! oclt lxy c)
              (ogs--prop! (list 'IN c t) (list 'NOT (list 'IN c t)))))
          (dk-or-each! (ogs--mem-out! gg x y c)
            (lambda (d)
              (if (dk-head-is? d '=)
                  ;; c = q for q = x or y: q is on the connecting line through z and q
                  (let* ((q (caddr d)) (lzq (list 'LINE-THROUGH gg z q)))
                    (dk-cite! 'og-line-through-connecting gg s z q)
                    (dk-cite! 'og-line-through-left gg z q)
                    (dk-cite! 'og-line-through-right gg z q)
                    (ogs--in-oclt! gg s z q lzq)
                    (dk-rewrite-h! (list 'IN q oclt) q c)
                    (ogs--prop! (list 'IN c oclt) noc))
                  (ogs--witness! (list x y c z))))))))
    ;; otherwise s is collinear
    (lambda ()
      (dk-have! (list 'IS-COLLINEAR-SET gg s)
        (lambda ()
          (mac 'is-collinear-set)
          (let* ((ls (dk-peel!))
                 (xyz (dk-landed-vars ls s)) (x (car xyz)) (y (cadr xyz)) (z (caddr xyz))
                 (cxyz (list 'IS-COLLINEAR gg x y z)))
            (ogs--case! cxyz
              (lambda () (ass))
              (lambda ()
                (dk-have! ee (lambda () (ogs--witness! (list x y z))))
                (ogs--prop! ee (list 'NOT ee)))))))
      (ogs--prop! (list 'IS-COLLINEAR-SET gg s) ncs))))
(qed 'og-sylvester-1)

;;; =======================================================================
;;; IMPS sylvester-lemma-3: the extremal choice.  p in s and c with: the line through p and c
;;; meets s in p alone; no point strictly between p and c is on a connecting line; the line
;;; through p and c meets the line through two points a, b of s; c is on a connecting line,
;;; c /= p, c not in s.  (a, b, p, c and the x of the universal are guarded in pts(g).)

;; p in s, c, w in pts(g), w in s, w in LE(p, c), not(p = w), not(c in OCLT(s, p)) in context:
;; close the focus goal.  The line through p and w is a connecting line through p, and it is
;; the line through p and c, which then puts c on a connecting line through p.
(define (ogs3--off! gg s p c w)
  (let ((lpc (list 'LINE-THROUGH gg p c))
        (lpw (list 'LINE-THROUGH gg p w))
        (oclt (list 'ON-CONNECTING-LINE-THROUGH gg s p)))
    (dk-cite! 'og-line-through-connecting gg s p w)
    (dk-cite! 'og-line-through-two-points gg p w p c)            ; LE(p, w) = LE(p, c)
    (dk-cite! 'og-line-through-left gg p w)
    (dk-rewrite-h! (list 'IN c lpc) lpc lpw)
    (ogs--in-oclt! gg s p c lpw)
    (ogs--prop! (list 'IN c oclt) (list 'NOT (list 'IN c oclt)))))

(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([s], s subset pts(g) implies card(s) in nn implies not(is-collinear-set(g, s))
      implies forsome([a in pts(g), b in pts(g), p in pts(g), c in pts(g)],
        a in s and (b in s and (p in s
          and (intersection(line-through(g, p, c), s) = pair(p, p)
          and (forall([x in pts(g)], is-between(g, p, x, c) implies not(x in on-connecting-line(g, s)))
          and (forsome([z], z in intersection(line-through(g, p, c), line-through(g, a, b)))
          and (c in on-connecting-line(g, s) and (not(p = c) and not(c in s)))))))))))"))
(let* ((landed (dk-peel!)) (gg (ogs--g)) (s (ogs--s landed gg)) (pp (list 'PTS gg)))
  (ogs--s-set! gg s)
  (let* ((v4 (ogs--skolems! (dk-cite! 'og-sylvester-1 gg s) 4))
         (a (car v4)) (b (cadr v4)) (c (caddr v4)) (p (cadddr v4))
         (ocl (list 'ON-CONNECTING-LINE gg s))
         (oclt (list 'ON-CONNECTING-LINE-THROUGH gg s p))
         (lpc (list 'LINE-THROUGH gg p c))
         (lab (list 'LINE-THROUGH gg a b))
         (u (list 'INTERSECTION ocl lpc))
         (t (list 'DIFFERENCE u (list 'PAIR p p))))
    ;; lemma 2: the four points are distinct and c is not in s
    (dk-split! (dk-cite! 'og-sylvester-2 gg s a b c p))
    (dk-cite! 'membership-implies-sethood p pp)
    (ogs--mem-in! gg a b c (list 'IS-COLLINEAR gg a b c))
    (dk-cite! 'og-ocl-sufficient gg s a b c)                     ; c is on a connecting line
    (dk-cite! 'og-line-through-is-line gg p c)
    (dk-cite! 'og-line-through-left gg p c)
    (dk-cite! 'og-line-through-right gg p c)
    (dk-cite! 'og-line-subset-pts gg lpc)
    (dk-cite! 'subclass-of-set-is-set lpc pp)
    ;; LE(p, c) is not a connecting line (it would put c on one through p) ...
    (dk-have! (list 'NOT (list 'IN lpc (list 'CONNECTING-LINES gg s)))
      (lambda ()
        (di)
        (ogs--in-oclt! gg s p c lpc)
        (ogs--prop! (list 'IN c oclt) (list 'NOT (list 'IN c oclt)))))
    ;; ... so its points on connecting lines form a finite set u; t = u \ {p} holds c
    (dk-cite! 'og-ocl-meet-line-finite gg s lpc)
    (ogs--inter-set! ocl lpc (list 'IN lpc 'SET))
    (ogs--finite-sub! u t (lambda (z) (ogs--minus-out! u p z) (ass)))
    (ogs--subset! pp t
      (lambda (z) (ogs--minus-out! u p z) (ogs--inter-out! ocl lpc z) (ogs--pt! gg lpc z) (ass)))
    (dk-cite! 'neq-sym p c)
    (ogs--inter-in! ocl lpc c)
    (ogs--minus-in! u p c)
    (dk-have! (list 'FORSOME 'ogsw_ (list 'IN 'ogsw_ t)) (lambda () (ogs--witness! (list c))))
    ;; THE EXTREMAL CHOICE: x in t with no member of t between p and x
    (let* ((x (dk-skolem! (dk-cite! 'og-empty-segment gg p t)))
           (mins (dk-pick (lambda (f) (and (dk-head-is? f 'FORALL) (dk-contains? f x) (dk-contains? f t)))
                          "x minimal in t"))
           (lpx (list 'LINE-THROUGH gg p x))
           (c1 (list '= (list 'INTERSECTION lpx s) (list 'PAIR p p)))
           (c2 `(FORALL ogsy_ (IMPLIES (IN ogsy_ ,pp)
                  (IMPLIES (IS-BETWEEN ,gg ,p ogsy_ ,x) (NOT (IN ogsy_ ,ocl))))))
           (c3 (list 'FORSOME 'ogsz_ (list 'IN 'ogsz_ (list 'INTERSECTION lpx lab))))
           (c6 (list 'NOT (list 'IN x s))))
      (ogs--minus-out! u p x)
      (ogs--inter-out! ocl lpc x)
      (ogs--pt! gg lpc x)
      (dk-cite! 'neq-sym x p)
      (dk-cite! 'og-line-through-two-points gg p x p c)          ; LE(p, x) = LE(p, c)
      ;; the line through p and x meets s in p alone
      (dk-have! c1
        (lambda ()
          (subst (list '= lpx lpc))
          (dk-class-ext! (list 'INTERSECTION lpc s) (list 'PAIR p p)
            (lambda (w)
              (ogs--inter-out! lpc s w)
              (ogs--pt! gg s w)
              (ogs--case! (list '= w p)
                (lambda () (subst (list '= w p)) (dk-cite! 'pair-self-member p) (ass))
                (lambda () (dk-cite! 'neq-sym w p) (ogs3--off! gg s p c w))))
            (lambda (w)
              (dk-cite! 'pair-self-eq p w)
              (subst (list '= w p))
              (ogs--inter-in! lpc s p)))
          (ass)))
      ;; no point strictly between p and x is on a connecting line: it would be in t
      (dk-have! c2
        (lambda ()
          (let* ((ys (dk-peel!)) (y (car (dk-landed-vars ys pp))))
            (di)
            (ogs--get! (list 'IS-COLLINEAR gg p x y))
            (dk-cite! 'og-line-through-closed gg p c p x y)
            (dk-cite! 'og-bet-distinct-12 gg p y x)
            (dk-cite! 'neq-sym p y)
            (ogs--inter-in! ocl lpc y)
            (ogs--minus-in! u p y)
            (let ((nb (dk-apply! mins y)))
              (ogs--prop! (list 'IS-BETWEEN gg p y x) nb)))))
      ;; c is on the line through p and x and on the line through a and b
      (dk-rewrite-h! (list 'IN c lpc) lpc lpx)
      (ogs--inter-in! lpx lab c)
      (dk-have! c3 (lambda () (ogs--witness! (list c))))
      ;; x is not in s
      (dk-have! c6 (lambda () (di) (ogs3--off! gg s p c x)))
      (ogs--witness! (list a b p x)))))
(qed 'og-sylvester-3)

;;; =======================================================================
;;; IMPS sylvester-lemma-4: three points of s on a line l through x, x not in s, give points
;;; x1, x2, x3 of s on l with x2 between x1 and x, and x1 between x3 and x or x between x1
;;; and x3.  The guard card(intersection(s, l)) in nn is new (MAP.md 1.3).
;;;
;;; The order step first (EXTRA row): if v is between u and w and between u and x, then w is
;;; between v and x, or x is between u and w.  IMPS does this inside the case explosion of
;;; sylvester-lemma-4 (nesting-2, extending, anti-cyclic); here the case analysis of the three
;;; points is og-coll-all-cases plus og-separates-or, and this lemma places x on the ray.

(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([u in pts(g), v in pts(g), w in pts(g), x in pts(g)],
      is-between(g, u, v, w) implies is-between(g, u, v, x) implies not(x = w)
        implies (is-between(g, v, w, x) or is-between(g, u, x, w))))"))
(let* ((o (ogs--open!)) (gg (car o))
       (u (list-ref o 2)) (v (list-ref o 3)) (w (list-ref o 4)) (x (list-ref o 5)))
  (ogs--get! (list 'IS-COLLINEAR gg v w x))
  (ogs--get! (list 'IS-COLLINEAR gg u w x))
  (ogs--close! (list (list 'IS-BETWEEN gg u v w) (list 'IS-BETWEEN gg u v x)
                     (list 'IS-COLLINEAR gg v w x) (list 'IS-COLLINEAR gg u w x))
               (list (list 'og-coll-all-cases gg v w x)
                     (list 'og-bet-sym gg x w v)
                     (list 'og-bet-sym gg w v x)
                     (list 'og-bet-sym gg w x v)
                     (list 'og-separates-not-both gg u w v x)       ; not bet(x, v, w)
                     (list 'og-nesting gg u v x w))))               ; bet(v, x, w) => bet(u, x, w)
(qed 'og-sylvester-4-ray)

;; The goal of lemma 4 at (x1, x2, x3) := TERMS, its betweenness facts in context.
(define (ogs4--witness! terms)
  (ew (car terms))
  (dk-conj-close!
    (lambda ()
      (let ((g0 (dk-goal)))
        (cond ((dk-head-is? g0 'FORSOME) (ogs4--witness! (cdr terms)))
              ((dk-asm? g0) (ass))
              ((and (dk-head-is? g0 'OR) (dk-asm? (cadr g0))) (ogs--prop! (cadr g0)))
              (#t (ogs--prop! (caddr g0))))))))

;; Lemma 4 in the case bet(u, v, w) (u, v, w the three points): x is on the side of v
;; towards w or towards u (og-separates-or), then on the ray (og-sylvester-4-ray).
(define (ogs4--case! gg x u v w)
  (ogs--get! (list 'IS-COLLINEAR gg u w x))
  (dk-or-each! (dk-cite! 'og-separates-or gg u w v x)
    (lambda (e)
      (if (equal? e (list 'IS-BETWEEN gg u v x))
          (dk-or-each! (dk-cite! 'og-sylvester-4-ray gg u v w x)
            (lambda (e2)
              (if (equal? e2 (list 'IS-BETWEEN gg v w x))
                  (ogs4--witness! (list v w u))       ; bet(v, w, x), bet(u, v, x)
                  (ogs4--witness! (list u v w)))))    ; bet(u, v, x), bet(u, x, w)
          (begin
            (ogs--get! (list 'IS-BETWEEN gg w v x))
            (ogs--get! (list 'IS-BETWEEN gg w v u))
            (dk-or-each! (dk-cite! 'og-sylvester-4-ray gg w v u x)
              (lambda (e2)
                (if (equal? e2 (list 'IS-BETWEEN gg v u x))
                    (ogs4--witness! (list v u w))     ; bet(v, u, x), bet(w, v, x)
                    (ogs4--witness! (list w v u)))))))))) ; bet(w, v, x), bet(w, x, u)

(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([l, x, s], is-line(g, l) implies x in l
      implies card(intersection(s, l)) in nn implies 3 <= card(intersection(s, l))
      implies not(x in s)
      implies forsome([x1, x2, x3], x1 in intersection(s, l) and (x2 in intersection(s, l)
        and (x3 in intersection(s, l) and (is-between(g, x1, x2, x)
        and (is-between(g, x3, x1, x) or is-between(g, x1, x, x3))))))))"))
(let* ((landed (dk-peel!)) (gg (ogs--g)) (pp (list 'PTS gg))
       (l (caddr (find-first (lambda (f) (dk-head-is? f 'IS-LINE)) landed)))
       (nx (find-first (lambda (f) (dk-head-is? f 'NOT)) landed))
       (x (cadr (cadr nx))) (s (caddr (cadr nx)))
       (t (list 'INTERSECTION s l)))
  (ogs--pts-set! gg)
  (dk-cite! 'og-line-subset-pts gg l)
  (dk-cite! 'subclass-of-set-is-set l pp)
  (ogs--pt! gg l x)
  (ogs--inter-set! s l (list 'IN l 'SET))
  ;; three distinct points a, b, c of s on l
  (let* ((abc (ogs--skolems! (dk-cite! 'card-three-elements t) 3))
         (a (car abc)) (b (cadr abc)) (c (caddr abc))
         (lab (list 'LINE-THROUGH gg a b)))
    (for-each (lambda (v) (ogs--inter-out! s l v) (ogs--pt! gg l v) (ogs--neq-out! x v s)) abc)
    (dk-cite! 'og-line-is-line-through gg l a b)                 ; l = LE(a, b)
    (dk-rewrite-h! (list 'IN c l) l lab)
    (dk-rewrite-h! (list 'IN x l) l lab)
    (dk-cite! 'neq-sym a c)
    (dk-cite! 'neq-sym b c)
    (ogs--by-prop! (list 'IS-COLLINEAR gg a b c) (ogs--mem-out! gg a b c)
                   (list 'NOT (list '= c a)) (list 'NOT (list '= c b)))
    (ogs--by-prop! (list 'IS-COLLINEAR gg a b x) (ogs--mem-out! gg a b x)
                   (list 'NOT (list '= x a)) (list 'NOT (list '= x b)))
    ;; one of them is between the other two
    (dk-or-each! (ogs--iff-out! (dk-cite! 'og-coll-all-cases gg a b c))
      (lambda (d) (ogs4--case! gg x (caddr d) (cadddr d) (list-ref d 4))))))
(qed 'og-sylvester-4)

;;; =======================================================================
;;; IMPS sylvester: THE SYLVESTER-GALLAI THEOREM.  A finite set of points that is not
;;; collinear has a line meeting it in exactly two points.

;; w in s and w in LE(p, c) in context, E = (intersection(LE(p, c), s) = pair(p, p)) in
;; context, p in SET: land w = p.
(define (ogs5--at-p! gg s p c w)
  (let* ((lpc (list 'LINE-THROUGH gg p c)) (i (list 'INTERSECTION lpc s)))
    (ogs--inter-in! lpc s w)
    (dk-rewrite-h! (list 'IN w i) i (list 'PAIR p p))
    (dk-cite! 'pair-self-eq p w)))

;; f in on-connecting-line(g, s) and bet(p, f, c) (or its mirror) in context, FF the
;; universal of lemma 3: close the focus goal.
(define (ogs5--close! gg s p c ff f)
  (ogs--get! (list 'IS-BETWEEN gg p f c))
  (let ((nf (dk-apply! ff f)))
    (ogs--prop! (list 'IN f (list 'ON-CONNECTING-LINE gg s)) nf)))

;; Weak Pasch at (PA, PB, PC, PD, PE): bet(PB, PC, PD), bet(PA, PE, PC) in context give f on
;; LE(PD, PE) between PA and PB; {PA, PB} = {p, c} and PD, PE in s, so f is a point of a
;; connecting line between p and c.  (Parameter names: the reader folds case, so c and C
;; would be one variable.)
(define (ogs5--wp! gg s ff p c pa pb pc pd pe)
  (ogs--get! (list 'NOT (list 'IS-COLLINEAR gg pa pb pc)))
  (ogs--neq-get! pa pb)
  (let ((f (dk-skolem! (dk-cite! 'og-weak-pasch gg pa pb pc pd pe))))
    (ogs--neq! pd pe)
    (dk-cite! 'og-ocl-sufficient gg s pd pe f)
    (ogs5--close! gg s p c ff f)))

;; The other weak Pasch at (QA, QB, QC, QD, QF): bet(QB, QC, QD), bet(QA, QF, QB) in context
;; give e collinear with QD and QF between QA and QC; {QA, QC} = {p, c} and QD, QF in s.
(define (ogs5--wpo! gg s ff p c qa qb qc qd qf)
  (ogs--get! (list 'NOT (list 'IS-COLLINEAR gg qa qb qc)))
  (ogs--neq-get! qa qc)
  (let ((e (dk-skolem! (dk-cite! 'og-weak-pasch-other gg qa qb qc qd qf))))
    (ogs--get! (list 'IS-COLLINEAR gg qd qf e))
    (ogs--neq! qd qf)
    (ogs--mem-in! gg qd qf e (list 'IS-COLLINEAR gg qd qf e))
    (dk-cite! 'og-ocl-sufficient gg s qd qf e)
    (ogs5--close! gg s p c ff e)))

;; not(u = v) or not(v = u) in context, and v = w: land not(u = w).
(define (ogs5--neq-via! u v w)
  (let ((goal (list 'NOT (list '= u w))))
    (if (not (dk-asm? goal))
        (dk-have! goal
          (lambda ()
            (di)
            (let* ((n1 (list 'NOT (list '= u v)))
                   (e (if (dk-asm? n1) (list '= u v) (list '= v u))))
              (dk-have! e (lambda () (subst (list '= u w)) (subst (list '= v w)) (rfl)))
              (ogs--prop! e (list 'NOT e))))))))

;; Three pairwise distinct q, y1, y2: run BODY at one of them, z, with not(z = p) and
;; not(z = x1) in context.
(define (ogs5--third! q y1 y2 p x1 body)
  (ogs--case! (list '= q p)
    (lambda ()
      (ogs5--neq-via! y1 q p)
      (ogs5--neq-via! y2 q p)
      (ogs--case! (list '= y1 x1)
        (lambda () (ogs5--neq-via! y2 y1 x1) (body y2))
        (lambda () (body y1))))
    (lambda ()
      (ogs--case! (list '= q x1)
        (lambda ()
          (ogs5--neq-via! y1 q x1)
          (ogs5--neq-via! y2 q x1)
          (ogs--case! (list '= y1 p)
            (lambda () (ogs5--neq-via! y2 y1 p) (body y2))
            (lambda () (body y1))))
        (lambda () (body q))))))

;; card(tt) in NN, 2 <= card(tt), not(card(tt) = 2) in context: land 3 <= card(tt).
(define (ogs5--three! tt)
  (dk-have! '(IN 2 NN) (lambda () (from-context!)))
  (dk-cite! 'nn-le-ne-succ 2 (list 'CARD tt))
  (dk-have! (list '<= 3 (list 'CARD tt)) (lambda () (dk-nn!))))

(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([s], s subset pts(g) implies card(s) in nn implies not(is-collinear-set(g, s))
      implies forsome([l], is-line(g, l) and card(intersection(s, l)) = 2)))"))
(let* ((landed (dk-peel!)) (gg (ogs--g)) (s (ogs--s landed gg)) (pp (list 'PTS gg)))
  (ogs--s-set! gg s)
  ;; lemma 3: p, c with LE(p, c) meeting s in p alone, no connecting-line point between them
  (let* ((v4 (ogs--skolems! (dk-cite! 'og-sylvester-3 gg s) 4))
         (p (caddr v4)) (c (cadddr v4))
         (ocl (list 'ON-CONNECTING-LINE gg s))
         (ff (dk-pick (lambda (f) (and (dk-head-is? f 'FORALL) (dk-contains? f 'IS-BETWEEN) (dk-contains? f ocl)))
                      "no connecting-line point between p and c")))
    (dk-cite! 'membership-implies-sethood p pp)
    ;; c is on a connecting line m
    (let* ((rhs (ogs--iff-out! (dk-cite! 'og-on-connecting-line-mem gg s c)))
           (m (dk-skolem! (caddr rhs)))
           (tm (list 'INTERSECTION s m)))
      (ogs--iff-out! (dk-cite! 'og-connecting-lines-mem gg s m))
      (ogs--case! (list '= (list 'CARD tm) 2)
        (lambda () (ogs--witness! (list m)))
        (lambda ()
          ;; m meets s in three points or more: lemma 4 on m through c
          (ogs5--three! tm)
          (let* ((v3 (ogs--skolems! (dk-cite! 'og-sylvester-4 gg m c s) 3))
                 (x1 (car v3)) (x2 (cadr v3)) (x3 (caddr v3))
                 (alt (dk-pick (lambda (f) (and (dk-head-is? f 'OR) (dk-contains? f x3))) "the case of x3"))
                 (l2 (list 'LINE-THROUGH gg x1 p))
                 (t2 (list 'INTERSECTION s l2)))
            (for-each (lambda (v) (ogs--inter-out! s m v) (ogs--pt! gg s v)) v3)
            ;; x1 /= p: else x2, between p and c, would be a second point of s on LE(p, c)
            (dk-have! (list 'NOT (list '= x1 p))
              (lambda ()
                (di)
                (dk-rewrite-h! (list 'IS-BETWEEN gg x1 x2 c) x1 p)
                (ogs--get! (list 'IS-COLLINEAR gg p c x2))
                (ogs--mem-in! gg p c x2 (list 'IS-COLLINEAR gg p c x2))
                (ogs5--at-p! gg s p c x2)
                (dk-cite! 'og-bet-distinct-12 gg x1 x2 c)
                (dk-have! (list '= x1 x2) (lambda () (subst (list '= x1 p)) (subst (list '= x2 p)) (rfl)))
                (ogs--prop! (list '= x1 x2) (list 'NOT (list '= x1 x2)))))
            ;; x1 is not on LE(p, c)
            (dk-have! (list 'NOT (list 'IS-COLLINEAR gg x1 c p))
              (lambda ()
                (di)
                (ogs--get! (list 'IS-COLLINEAR gg p c x1))
                (ogs--mem-in! gg p c x1 (list 'IS-COLLINEAR gg p c x1))
                (ogs5--at-p! gg s p c x1)
                (ogs--prop! (list '= x1 p) (list 'NOT (list '= x1 p)))))
            ;; the line through x1 and p meets s in x1 and p, and in nothing else
            (dk-cite! 'og-line-through-is-line gg x1 p)
            (ogs--inter-set! s l2 (list 'IN s 'SET))
            (ogs--finite-sub! s t2 (lambda (z) (ogs--inter-out! s l2 z) (ass)))
            (dk-cite! 'og-line-through-left gg x1 p)
            (dk-cite! 'og-line-through-right gg x1 p)
            (ogs--inter-in! s l2 x1)
            (ogs--inter-in! s l2 p)
            (dk-cite! 'card-two-le t2 x1 p)
            (ogs--case! (list '= (list 'CARD t2) 2)
              (lambda () (ogs--witness! (list l2)))
              (lambda ()
                (ogs5--three! t2)
                (let ((qs (ogs--skolems! (dk-cite! 'card-three-elements t2) 3)))
                  (ogs5--third! (car qs) (cadr qs) (caddr qs) p x1
                    ;; z, a third point of s on LE(x1, p): weak Pasch in the triangle x1, p, c
                    (lambda (z)
                      (ogs--inter-out! s l2 z)
                      (ogs--pt! gg s z)
                      (ogs--by-prop! (list 'IS-COLLINEAR gg x1 p z) (ogs--mem-out! gg x1 p z)
                                     (list 'NOT (list '= z x1)) (list 'NOT (list '= z p)))
                      (dk-or-each! (ogs--iff-out! (dk-cite! 'og-coll-all-cases gg x1 p z))
                        (lambda (e)
                          (let ((mid (cadddr e)))
                            (cond
                             ;; p between x1 and z: the line z x2 crosses (p, c)
                             ((equal? mid p)
                              (ogs--get! (list 'IS-BETWEEN gg x1 p z))
                              (ogs--get! (list 'IS-BETWEEN gg c x2 x1))
                              (ogs5--wpo! gg s ff p c c x1 p z x2))
                             ;; x1 between p and z: the line z x2 crosses (c, p)
                             ((equal? mid x1)
                              (ogs--get! (list 'IS-BETWEEN gg p x1 z))
                              (ogs--get! (list 'IS-BETWEEN gg c x2 x1))
                              (ogs5--wp! gg s ff p c c p x1 z x2))
                             ;; z between p and x1: the line x3 z crosses (p, c)
                             (#t
                              (ogs--get! (list 'IS-BETWEEN gg p z x1))
                              (dk-or-each! alt
                                (lambda (e2)
                                  (if (equal? e2 (list 'IS-BETWEEN gg x3 x1 c))
                                      (begin
                                        (ogs--get! (list 'IS-BETWEEN gg c x1 x3))
                                        (ogs5--wp! gg s ff p c p c x1 x3 z))
                                      (ogs5--wpo! gg s ff p c p x1 c x3 z))))))))))))))))))))
(qed 'og-sylvester-gallai)

;;; =======================================================================
;;; The theorem for the SECOND notion of a line (IMPS `line', a maximal collinear set), by
;;; og-line-iff-maximal-collinear.

(sp (make-wff "forall([g], is-ordered-geometry(g) implies
    forall([s], s subset pts(g) implies card(s) in nn implies not(is-collinear-set(g, s))
      implies forsome([l], is-maximal-collinear-set(g, l) and card(intersection(s, l)) = 2)))"))
(let* ((landed (dk-peel!)) (gg (ogs--g)) (s (ogs--s landed gg))
       (l (dk-skolem! (dk-cite! 'og-sylvester-gallai gg s))))
  (ogs--iff-out! (dk-cite! 'og-line-iff-maximal-collinear gg l))
  (ogs--witness! (list l)))
(qed 'og-sylvester-gallai-maximal)
