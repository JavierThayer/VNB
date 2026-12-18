;;; tuple-extensionality.scm -- two tuples with the same length and the same
;;; entry at every index are equal; and, on top of it, matrix-entry-extensionality.
;;;
;;;   tuple-extensionality
;;;     forall A, L, M.  L in TUPLES(A) and M in TUPLES(A)
;;;                      and LENGTH(L) = LENGTH(M)
;;;                      and (forall k in NN. 1 <= k <= LENGTH(L) => NTH(k,L) = NTH(k,M))
;;;                      =>  L = M
;;;
;;;   matrix-entry-extensionality   (the statement verbatim from matrix.scm)
;;;     forall m n X P Q.  P in MAT(m,n,X) and Q in MAT(m,n,X)
;;;                        and (forall i in [1,m], j in [1,n]. ENTRY(P,i,j) = ENTRY(Q,i,j))
;;;                        =>  P = Q
;;;
;;; tuple-extensionality is the case B = A of the axiom tuple-equality (structure-library/list-recursion,
;;; 2026-12-16).  Its proof by list induction, in use until then, is kept in
;;; scratchpad/triage/FACTS-107-old-proofs/tuple-extensionality.txt.
;;;
;;; matrix-entry-extensionality is then tuple-extensionality twice: once per
;;; row (row i of P and row i of Q are tuples over X of length n -- the equilong
;;; conjunct of matrix-membership against SIZE = [m,n] -- with equal entries by
;;; the hypothesis, ENTRY being NTH(j, NTH(i, _))), and once at TUPLES(X) for
;;; the matrices themselves (length m each).  Index conditions cross between
;;; the two shapes -- `i in INTERVAL(1,m)' on the matrix side, `i in NN and
;;; 1 <= i <= LENGTH(P)' on the tuple side -- through interval's own unfolding
;;; (mac INTERVAL + sep-mi), never through interval-membership /
;;; interval-mem-intro, which are asserted.
;;;
;;; Two plumbing equations are proved on the way, both `modulo 0' and both the
;;; shape mat-basics.scm uses: `nth2-pair' (NTH(2,[a,b]) == b, the sibling of
;;; nth1-pair) and `entry-unfold' (ENTRY(M,i,j) == NTH(j,NTH(i,M)), the
;;; functoid's own equation, citable so a `subst' can move between the two
;;; spellings).
;;;
;;; BILL: tuples-induction is proven but bills tuple-length-zero and
;;; tuple-cons-decompose (list-recursion.scm, well-known), and the step here
;;; cites tuple-cons-decompose directly as well; nothing else asserted is
;;; cited.  Same bill as matof-in-mat.
;;;
;;; LOAD WINDOW: after theorem-library/tuples-induction (the latest citation;
;;; also needs list-recursion, matrix, equality-basics, mat-basics,
;;; nn-order-ord, nn-order-basics -- all earlier) and before
;;; theorem-library/matmul-assoc-proof, the earliest citer of
;;; matrix-entry-extensionality.  Beside matof-in-mat is the natural slot.
;;; Helper prefix: tx-.

;;; --------------------------------------------------------------------
;;; helpers

;; The conclusion under all leading FORALL/IMPLIES (discriminate on the
;; CONSEQUENT, never on a binder or a head).
(define (tx-final f)
  (if (and (pair? f) (memq (car f) '(FORALL IMPLIES))) (tx-final (caddr f)) f))

;; The in-context universal whose consequent satisfies PRED.
(define (tx-pick-univ pred what)
  (dk-pick (lambda (f) (and (pair? f) (eq? (car f) 'FORALL) (pred (tx-final f))))
           what))

;; i in INTERVAL(lo, hi), from `i in NN', `lo <= i', `i <= hi' in context --
;; by the functoid's own unfolding (no asserted interval fact).
(define (tx-in-interval! i lo hi)
  (have! (list 'IN i (list 'INTERVAL lo hi))
    (lambda ()
      (mac 'INTERVAL)
      (for-each (lambda (l) (dk-focus! l) (dk-conj-close!))
                (dk-opened (lambda () (sep-mi)))))))

;; have! a conjunction whose conjuncts are all in context, closed by `ass'
;; alone: the default closer `from-context!' sends a numeral membership such
;; as (IN 1 NN) to the arith ORACLE even when it is an assumption, and the
;; oracle would then appear on the bill.
(define (tx-have-and! f)
  (have! f (lambda () (dk-conj-close! (lambda () (ass))))))

;;; --------------------------------------------------------------------
;;; plumbing equations

;;; GUARDED by a, b in SET (R4 species (g), approved 2026-10-13): at a = 0,
;;; b = SET the list [a, b] does not denote (list doctrine), so the left side is
;;; undefined while the right is not.  The guards certify the list.
(sp (make-wff '(FORALL a (FORALL b (IMPLIES (IN a SET) (IMPLIES (IN b SET)
                 (== (NTH 2 (LIST a b)) b)))))))
(let lp () (if (memq (car (dk-goal)) '(FORALL IMPLIES)) (begin (di) (lp))))
(nth-r)
(qrfl)
(qed 'nth2-pair)
(topic! 'nth2-pair 'plumbing)

(sp (make-wff '(FORALL M (FORALL i (FORALL j (== (ENTRY M i j) (NTH j (NTH i M))))))))
(di)
(mac 'ENTRY)
(qrfl)
(qed 'entry-unfold)
(topic! 'entry-unfold 'plumbing)

;;; --------------------------------------------------------------------
;;; tuple-extensionality

;; The entry premise of the class property, for a pair of tuples.  The binder
;; is chosen NOT free in L or M: the row lane of matrix-entry-extensionality
;; builds this for L = NTH(k_, P), where k_ is the row index the OUTER copy
;; of this same premise minted, and a template that always bound k_ captured
;; it (found on the first probe, 2026-09-15).  Alpha-equivalence makes the
;; binder's name irrelevant to every citation that matches this premise.
(define (tx-ext-body-entries l m)
  (let* ((fv (append (free-vars l) (free-vars m)))
         (k  (if (memq 'k_ fv) 'kk_ 'k_)))
    `(FORALL ,k (IMPLIES (AND (IN ,k NN) (AND (<= 1 ,k) (<= ,k (LENGTH ,l))))
                         (= (NTH ,k ,l) (NTH ,k ,m))))))

(sp (make-wff '(FORALL A (FORALL L (FORALL M
   (IMPLIES (IN L (TUPLES A))
   (IMPLIES (IN M (TUPLES A))
   (IMPLIES (= (LENGTH L) (LENGTH M))
   (IMPLIES (FORALL k_ (IMPLIES (AND (IN k_ NN) (AND (<= 1 k_) (<= k_ (LENGTH L))))
                                (= (NTH k_ L) (NTH k_ M))))
     (= L M))))))))))
(dk-peel!)
(dk-cite! 'tuple-equality 'A 'A 'L 'M)
(dk-ass!)
(qed 'tuple-extensionality)
(topic! 'tuple-extensionality 'combinatorial)

;;; --------------------------------------------------------------------
;;; matrix-entry-extensionality

;; Open (IN P (MAT m n X)) through mat-basics' read-offs, landing
;;   P in TUPLES(TUPLES X), the equilong law, LENGTH(P) in NN, LENGTH(P) = m.
;; The column count LENGTH(NTH 1 P) = n is NOT landed here: it is guarded on
;; 1 <= m (`mat-cols'), which only the row lane, holding a row index, can supply.
;; Returns the equilong law.
(define (tx-open-mat! p m n x)
  (begin
    (fact 'mat-in-matrix m n x p)                            ; P in MATRIX(X)
    (dk-split! (dk-landed-1 (lambda () (mac-h 'matrix-membership (list 'IN p (list 'MATRIX x))))))
    (fact 'length-in-nn (list 'TUPLES x) p)                  ; LENGTH(P) in NN
    (fact 'mat-length m n x p)                               ; LENGTH(P) = m
    (tx-pick-univ (lambda (c) (and (pair? c) (eq? (car c) '=)
                                   (pair? (cadr c)) (eq? (car (cadr c)) 'LENGTH)
                                   (pair? (cadr (cadr c))) (eq? (car (cadr (cadr c))) 'NTH)
                                   (equal? (caddr (cadr (cadr c))) p)))
                  "the equilong law")))

;; One row:  goal (= (NTH i P) (NTH i Q)) under i in NN, 1 <= i <= LENGTH(P).
(define (tx-row-lane! p q m n x eqlp eqlq ehyp)
  (dk-split-all! (dk-peel!))
  (let* ((g   (dk-goal))
         (i   (cadr (cadr g)))
         (lp  (list 'LENGTH p))
         (lq  (list 'LENGTH q))
         (rp  (list 'NTH i p))
         (rq  (list 'NTH i q))
         (r1p (list 'NTH 1 p))
         (r1q (list 'NTH 1 q))
         (tt  (list 'TUPLES x)))
    (if (not (and (eq? (car g) '=) (equal? (cadr g) rp)))
        (error "tx-row-lane!: unexpected goal" g))
    ;; the index, on the matrix side
    (have! (list '<= i m) (lambda () (subst (list '= m lp)) (ass)))
    (tx-in-interval! i 1 m)
    ;; 1 <= LENGTH(P), 1 <= LENGTH(Q), i <= LENGTH(Q)
    (fact 'nn-one-in)
    (fact 'nn-le-refl 1)
    (fact 'nn-le-trans-guarded 1 i lp)
    (have! (list '<= i lq) (lambda () (subst (list '= lq m)) (ass)))
    (fact 'nn-le-trans-guarded 1 i lq)
    ;; the column counts: P and Q have a row, so mat-cols applies
    (have! (list '<= 1 m) (lambda () (subst (list '= m lp)) (ass)))
    (fact 'mat-cols m n x p)                                 ; LENGTH(NTH 1 P) = n
    (fact 'mat-cols m n x q)                                 ; LENGTH(NTH 1 Q) = n
    ;; the rows are tuples over X
    (tx-have-and! (list 'AND (list 'IN i 'NN)
                 (list 'AND (list 'IN p (list 'TUPLES tt))
                       (list 'AND (list '<= 1 i) (list '<= i lp)))))
    (fact 'nth-in-range tt i p)                              ; NTH(i,P) in TUPLES(X)
    (tx-have-and! (list 'AND (list 'IN i 'NN)
                 (list 'AND (list 'IN q (list 'TUPLES tt))
                       (list 'AND (list '<= 1 i) (list '<= i lq)))))
    (fact 'nth-in-range tt i q)                              ; NTH(i,Q) in TUPLES(X)
    ;; the rows have length n
    (tx-have-and! (list 'AND (list 'IN i 'NN) (list 'AND (list '<= 1 i) (list '<= i lp))))
    (tx-have-and! (list 'AND '(IN 1 NN) (list 'AND '(<= 1 1) (list '<= 1 lp))))
    (dk-apply! eqlp i 1)                                     ; LENGTH(NTH i P) = LENGTH(NTH 1 P)
    (tx-have-and! (list 'AND (list 'IN i 'NN) (list 'AND (list '<= 1 i) (list '<= i lq))))
    (tx-have-and! (list 'AND '(IN 1 NN) (list 'AND '(<= 1 1) (list '<= 1 lq))))
    (dk-apply! eqlq i 1)                                     ; LENGTH(NTH i Q) = LENGTH(NTH 1 Q)
    (fact 'eq-trans (list 'LENGTH rp) (list 'LENGTH r1p) n)  ; LENGTH(NTH i P) = n
    (fact 'eq-trans (list 'LENGTH rq) (list 'LENGTH r1q) n)  ; LENGTH(NTH i Q) = n
    (fact 'eq-sym (list 'LENGTH rq) n)
    (fact 'eq-trans (list 'LENGTH rp) n (list 'LENGTH rq))   ; LENGTH(NTH i P) = LENGTH(NTH i Q)
    ;; the entries of the two rows agree
    (have! (tx-ext-body-entries rp rq)
      (lambda ()
        (dk-split-all! (dk-peel!))
        (let* ((g2 (dk-goal))                                ; (= (NTH j rp) (NTH j rq))
               (j  (cadr (cadr g2))))
          (have! (list '<= j n) (lambda () (subst (list '= n (list 'LENGTH rp))) (ass)))
          (tx-in-interval! j 1 n)
          (dk-apply! ehyp i j)                               ; ENTRY(P,i,j) = ENTRY(Q,i,j)
          (fact 'entry-unfold p i j)
          (fact 'entry-unfold q i j)
          (subst (list '== (list 'NTH j rp) (list 'ENTRY p i j)))
          (subst (list '== (list 'NTH j rq) (list 'ENTRY q i j)))
          (ass))))
    (fact 'tuple-extensionality x rp rq)                     ; NTH(i,P) = NTH(i,Q)
    (ass)))

(sp (make-wff '(FORALL m (FORALL n (FORALL X (FORALL P (FORALL Q
     (IMPLIES (IN P (MAT m n X))
     (IMPLIES (IN Q (MAT m n X))
     (IMPLIES (FORALL i (IMPLIES (IN i (INTERVAL 1 m))
                (FORALL j (IMPLIES (IN j (INTERVAL 1 n))
                  (= (ENTRY P i j) (ENTRY Q i j))))))
       (= P Q)))))))))))
(dk-peel!)
(let* ((g    (dk-goal))                                     ; (= p q)
       (p    (cadr g))
       (q    (caddr g))
       (hp   (dk-pick (lambda (f) (and (pair? f) (eq? (car f) 'IN) (eq? (cadr f) p)
                                       (pair? (caddr f)) (eq? (car (caddr f)) 'MAT)))
                      "P in MAT(m,n,X)"))
       (mat  (caddr hp))
       (m    (cadr mat))
       (n    (caddr mat))
       (x    (cadddr mat))
       (ehyp (tx-pick-univ (lambda (c) (and (pair? c) (eq? (car c) '=)
                                            (pair? (cadr c)) (eq? (car (cadr c)) 'ENTRY)))
                           "the entry hypothesis")))
  (let ((eqlp (tx-open-mat! p m n x))
        (eqlq (tx-open-mat! q m n x)))
    (have! (tx-ext-body-entries p q)
      (lambda () (tx-row-lane! p q m n x eqlp eqlq ehyp)))
    (fact 'eq-sym (list 'LENGTH q) m)
    (fact 'eq-trans (list 'LENGTH p) m (list 'LENGTH q))     ; LENGTH(P) = LENGTH(Q)
    (fact 'tuple-extensionality (list 'TUPLES x) p q)
    (ass)))
(qed 'matrix-entry-extensionality)
