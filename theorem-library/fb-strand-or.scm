;;; fb-strand-or.scm -- THEOREMS 7.8 AND 7.9 OF THE STRAND-SPACES PAPER WITH "UNIQUELY ORIGINATING IN C" READ
;;; ON THE BUNDLE C (Thayer, Herzog, Guttman, ~/docs/jcs_strand_spaces.pdf, section 7.3), and the laws of
;;; UNIQUELY-ORIGINATES-IN (structure-library/fb-strand-vocab.scm).
;;; Agent FB-STRAND, wave 2026-12-01.  Destination: theorem-library/fb-strand-or.scm.  Library: strand.
;;; Helper prefix fbo-.  The fbo- helpers are COPIES of the orl- helpers of theorem-library/otway-rees-laws.scm
;;; (the trace literals, the strand opener, the regular-origin cases, the node read-offs), renamed: a driver
;;; helper is local to its file or in driver-kit.scm, and these are used by two files now (a kit candidate).
;;;
;;; THE USER'S READING (2026-12-01): "Na (Nb) is uniquely originating in C" = at most one node OF C at which
;;; the value originates, UNIQUELY-ORIGINATES-IN(sp, na, BNODES(c)).  It is implied by the space form
;;; UNIQUELY-ORIGINATES(sp, na) (uniquely-originates-in-of-space), so or-initiator-guarantee and
;;; or-responder-guarantee are corollaries of the theorems here.
;;;
;;; THE PROOFS use only nodes of C: the paper's s1 (the strand on which {Na M1 A X}_KAS originates) is reached
;;; through a node of C (bundle-subterm-originates: the originating node of a subterm of a node of C is in C),
;;; and the initiator's own originating node <s, 1> (responder: <s, 2>) is in C because a later node of s is
;;; (bundle-ssb-closed).  The nonce-source lemmas take the two nodes' membership in the set N as hypotheses.
;;;
;;; LOAD WINDOW: after theorem-library/otway-rees-laws (or-init-nonce-originates, or-resp-nonce-originates,
;;; or-77-server, or-77-initiator, or-77-responder, or-ltkey-no-adversary-origin, bundle-subterm-originates,
;;; or-regular-encr-shapes' helpers) and structure-library/fb-strand-vocab; the end of the strand block.


(dks-use! '(ISPACE (SK-INF orp)))
(define fbo-sp '(ISPACE (SK-INF orp)))
(define fbo-isp '(SK-INF orp))
(define fbo-T '(TOKENS (ISPACE (SK-INF orp))))
(define fbo-K '(KEYS (ISPACE (SK-INF orp))))
(define fbo-A '(MSG-SET (TOKENS (ISPACE (SK-INF orp))) (KEYS (ISPACE (SK-INF orp)))))
(define fbo-names '(SK-NAMES orp))
(define (fbo-ka x) `((LTKEY orp) ,x))

(define (fbo-init-trace a b n m k)
  `(LIST (LIST SENT (LST (LIST ,m ,a ,b (ENCR (LST (LIST ,n ,m ,a ,b)) ,(fbo-ka a)))))
         (LIST RECEIVED (LST (LIST ,m (ENCR (LST (LIST ,n ,k)) ,(fbo-ka a)))))))
(define (fbo-resp-trace a b n m k h g)
  `(LIST (LIST RECEIVED (LST (LIST ,m ,a ,b ,h)))
         (LIST SENT (LST (LIST ,m ,a ,b ,h (ENCR (LST (LIST ,n ,m ,a ,b)) ,(fbo-ka b)))))
         (LIST RECEIVED (LST (LIST ,m ,g (ENCR (LST (LIST ,n ,k)) ,(fbo-ka b)))))
         (LIST SENT (LST (LIST ,m ,g)))))
(define (fbo-serv-trace a b na nb m k)
  `(LIST (LIST RECEIVED (LST (LIST ,m ,a ,b (ENCR (LST (LIST ,na ,m ,a ,b)) ,(fbo-ka a))
                                        (ENCR (LST (LIST ,nb ,m ,a ,b)) ,(fbo-ka b)))))
         (LIST SENT (LST (LIST ,m (ENCR (LST (LIST ,na ,k)) ,(fbo-ka a)) (ENCR (LST (LIST ,nb ,k)) ,(fbo-ka b)))))))

;;; -----------------------------------------------------------------------

(define fbo-names-tokens `(FORALL x (IMPLIES (IN x ,fbo-names) (IN x ,fbo-T))))
(define fbo-names-nonkeys `(FORALL x (IMPLIES (IN x ,fbo-names) (NOT (IN x ,fbo-K)))))
(define fbo-ltk-inj `(FORALL x (FORALL y (IMPLIES (IN x ,fbo-names) (IMPLIES (IN y ,fbo-names)
                       (IMPLIES (= ((LTKEY orp) x) ((LTKEY orp) y)) (= x y)))))))
(define fbo-ltk-sym `(FORALL x (IMPLIES (IN x ,fbo-names) (= ((KINV ,fbo-sp) ((LTKEY orp) x)) ((LTKEY orp) x)))))

;; IS-SK-SPACE orp in context: its parts and the strand space's
(define (fbo-space!)
  (if (not (dk-asm? `(IS-STRAND-SPACE ,fbo-sp)))
      (begin
        (dks-fact-split! 'sk-space-parts 'orp)
        (dks-fact-split! 'strand-space-parts fbo-sp))))

;; a name X: X in T, X not in K, LTKEY(X) in K (and symmetric)
(define (fbo-name! x)
  (if (not (dk-asm? `(IN ,x ,fbo-T))) (dk-apply! fbo-names-tokens x))
  (if (not (dk-asm? `(NOT (IN ,x ,fbo-K)))) (dk-apply! fbo-names-nonkeys x))
  (if (not (dk-asm? `(IN ,(fbo-ka x) ,fbo-K))) (fact 'fun-apply-type-c '(LTKEY orp) fbo-names fbo-K x)))

;; a text X: its three conjuncts
(define (fbo-text! x)
  (if (not (dk-asm? `(NOT (IN ,x ,fbo-K))))
      (begin
        (dks-project! 'is-or-text `(IS-OR-TEXT orp ,x)
          `(AND (IN ,x ,fbo-T) (AND (NOT (IN ,x ,fbo-names)) (NOT (IN ,x ,fbo-K)))))
        (dk-split-all!))))

(define (fbo-text x) `(IS-OR-TEXT orp ,x))
(define (fbo-conjs kind args lit)
  (let ((s (car args)) (a (cadr args)) (b (caddr args)))
    (case kind
      ((init) (list `(IN ,a ,fbo-names) `(IN ,b ,fbo-names) (fbo-text (list-ref args 3)) (fbo-text (list-ref args 4))
                    `(IN ,(list-ref args 5) ,fbo-K) `(= ,s ,lit)))
      ((resp) (list `(IN ,a ,fbo-names) `(IN ,b ,fbo-names) (fbo-text (list-ref args 3)) (fbo-text (list-ref args 4))
                    `(IN ,(list-ref args 5) ,fbo-K) `(IN ,(list-ref args 6) ,fbo-A) `(IN ,(list-ref args 7) ,fbo-A)
                    `(NOT (= ,(list-ref args 3) ,(list-ref args 4)))
                    `(NOT (IS-SUBTERM ,fbo-T ,fbo-K ,(list-ref args 3) ,(list-ref args 6))) `(= ,s ,lit)))
      (else (let ((k (list-ref args 6)))
              (list `(IN ,a ,fbo-names) `(IN ,b ,fbo-names) (fbo-text (list-ref args 3)) (fbo-text (list-ref args 4))
                    (fbo-text (list-ref args 5)) `(IN ,k ,fbo-K) `(NOT (IN ,k (ADV-TOKENS ,fbo-isp)))
                    `(FORALL orsx_ (IMPLIES (IN orsx_ ,fbo-names) (NOT (= ,k ((LTKEY orp) orsx_)))))
                    `(= ((KINV ,fbo-sp) ,k) ,k) `(= ,s ,lit)))))))

(define (fbo-kind hyp) (case (car hyp) ((IS-OR-INIT) 'init) ((IS-OR-RESP) 'resp) (else 'serv)))

;; HYP = (IS-OR-INIT / -RESP / -SERV orp S ...) in context: land its conjuncts, the typings of its names,
;; texts and keys, its literal messages typed in A; return the trace literal
(define (fbo-open! hyp)
  (let* ((kind (fbo-kind hyp))
         (args (cddr hyp))
         (s (car args))
         (lit (case kind
                ((init) (apply fbo-init-trace (cdr args)))
                ((resp) (apply fbo-resp-trace (cdr args)))
                (else (apply fbo-serv-trace (cdr args))))))
    (fbo-space!)
    (if (not (dk-asm? `(= ,s ,lit)))
        (begin
          (dks-project! (case kind ((init) 'is-or-init) ((resp) 'is-or-resp) (else 'is-or-serv)) hyp
                        (dks-and (fbo-conjs kind args lit)))
          (dk-split-all!)))
    (let ((a (cadr args)) (b (caddr args)))
      (fbo-name! a) (fbo-name! b)
      (case kind
        ((init) (fbo-text! (list-ref args 3)) (fbo-text! (list-ref args 4)))
        ((resp) (fbo-text! (list-ref args 3)) (fbo-text! (list-ref args 4)))
        (else (fbo-text! (list-ref args 3)) (fbo-text! (list-ref args 4)) (fbo-text! (list-ref args 5))))
      (let ((k (list-ref args (if (eq? kind 'serv) 6 5))))
        (if (not (dk-asm? `(IN ,k ,fbo-T))) (dk-apply! (dk-cite! 'keys-in-tokens fbo-sp) k))))
    (for-each (lambda (e) (dks-msg! (caddr e))) (cdr lit))
    lit))

;;; -----------------------------------------------------------------------
;;; LEMMA 7.2: the server, initiator and responder strands are pairwise disjoint (on this model: no trace is


;;; -----------------------------------------------------------------------
;;; The Otway-Rees space: its strand law, and the regular strands by kind.

(define fbo-law
  `(FORALL orqi_ (IMPLIES (IN orqi_ (IDS ,fbo-sp))
     (OR (IN orqi_ (ADV-IDS ,fbo-isp))
     (OR (FORSOME orqa_ (FORSOME orqb_ (FORSOME orqn_ (FORSOME orqm_ (FORSOME orqk_
           (IS-OR-INIT orp ((STRAND-MAP ,fbo-sp) orqi_) orqa_ orqb_ orqn_ orqm_ orqk_))))))
     (OR (FORSOME orqa_ (FORSOME orqb_ (FORSOME orqn_ (FORSOME orqm_ (FORSOME orqk_ (FORSOME orqh_ (FORSOME orqg_
           (IS-OR-RESP orp ((STRAND-MAP ,fbo-sp) orqi_) orqa_ orqb_ orqn_ orqm_ orqk_ orqh_ orqg_))))))))
         (FORSOME orqa_ (FORSOME orqb_ (FORSOME orqn_ (FORSOME orqo_ (FORSOME orqm_ (FORSOME orqk_
           (IS-OR-SERV orp ((STRAND-MAP ,fbo-sp) orqi_) orqa_ orqb_ orqn_ orqo_ orqm_ orqk_)))))))))))))

;; IS-OR-SPACE orp in context: IS-SK-SPACE, the parts, the strand law (returned)
(define (fbo-or-space!)
  (dks-project! 'is-or-space '(IS-OR-SPACE orp) '(IS-SK-SPACE orp))
  (fbo-space!)
  (if (not (dk-asm? fbo-law)) (dks-project! 'is-or-space '(IS-OR-SPACE orp) fbo-law))
  fbo-law)

;; the identifier ID, (NOT (IN ID (ADV-IDS isp))) in context: HANDLER gets (kind hyp lit) on each of
;; the three regular kinds, the strand opened
(define (fbo-strand-cases! id handler)
  (let ((o (dk-apply! (fbo-or-space!) id)))
    (dks-or-each! o
      (lambda (d)
        (if (dk-head-is? d 'IN)
            (ai `(NOT (IN ,id (ADV-IDS ,fbo-isp))))
            (let* ((cnt (let loop ((f d) (k 0)) (if (dk-head-is? f 'FORSOME) (loop (caddr f) (+ k 1)) k)))
                   (pred (let loop ((f d)) (if (dk-head-is? f 'FORSOME) (loop (caddr f)) (car f))))
                   (ws (dks-trace-witnesses! d cnt))
                   (hyp (dk-pick (lambda (f) (and (pair? f) (eq? (car f) pred) (dk-contains? f (car (last-pair ws))))) "the strand"))
                   (lit (fbo-open! hyp)))
              (handler (fbo-kind hyp) hyp lit)))))))

;; the regular node N: land N's identifier not adversarial
(define (fbo-regular! n)
  (dks-project! 'is-regular-node `(IS-REGULAR-NODE ,fbo-isp ,n) `(NOT (IN (NTH 2 ,n) (ADV-IDS ,fbo-isp)))))

;;; -----------------------------------------------------------------------
;;; Ideals of atoms: an encryption in I_k[S] has its plaintext in I_k[S] and its key in k.

;; ORIGINATES(sp, W, N) opened, N regular: for each SENT node of N's strand, HANDLER gets
;; (kind hyp lit j) with W @ (the literal content) in context; received nodes are closed
(define (fbo-regular-origin-cases! w n handler)
  (dks-fact-split! 'originates-elim fbo-sp w n)
  (fbo-regular! n)
  (dks-fact-split! 'node-parts fbo-sp n)
  (fbo-strand-cases! `(NTH 2 ,n)
    (lambda (kind hyp lit)
      (dks-lit-node-cases! n lit
        (lambda (j)
          (if (eq? (cadr (list-ref lit j)) 'RECEIVED)
              (dks-recv-absurd! n)
              (let ((cj (caddr (list-ref lit j))))
                (dk-rewrite-h! `(IS-SUBTERM ,fbo-T ,fbo-K ,w (NODE-CONTENT ,fbo-sp ,n)) `(NODE-CONTENT ,fbo-sp ,n) cj)
                (handler kind hyp lit j))))))))

;; W @ V for a message variable V of the content at J: V is in the list received at J - 1, so W is a
;; subterm of that earlier node's content, against origination
(define (fbo-var-earlier! w v n lit j)
  (let* ((jprev (- j 1))
         (lp (cadr (caddr (list-ref lit jprev))))
         (pos (let loop ((xs (cdr lp)) (k 1)) (if (equal? (car xs) v) k (loop (cdr xs) (+ k 1))))))
    (dk-stl--tuples! fbo-T fbo-K lp)
    (dk-have! `(IS-SUBTERM ,fbo-T ,fbo-K ,w (NTH ,pos ,lp)) (lambda () (nth-r) (dk-ass!)))
    (dk-have! `(IN ,pos NN) (lambda () (arith)))
    (dk-have! `(<= 1 ,pos) (lambda () (dk-nn!)))
    (dk-have! `(<= ,pos (LENGTH ,lp)) (lambda () (len-r) (arith)))
    (fact 'subterm-component fbo-T fbo-K w lp pos)
    (dks-num-index! jprev n)
    (let ((np (dks-earlier! jprev n `(= (NTH 1 ,n) ,j))))
      (dks-entry! np jprev (list-ref lit jprev) n)
      (dk-rewrite-h! `(IS-SUBTERM ,fbo-T ,fbo-K ,w (LST ,lp)) `(LST ,lp) `(NODE-CONTENT ,fbo-sp ,np))
      (ai (dk-apply! (dk-pick (lambda (f) (and (dk-head-is? f 'FORALL) (dk-contains? f 'SAME-STRAND-BEFORE) (dk-contains? f w)))
                              "no earlier node")
                     np)))))


;;; PROPOSITION 7.6: the shapes of an encryption under K_XS originating on a regular node.

(define (fbo-76-concl h x)
  `(OR (FORSOME n0 (FORSOME k0 (AND (IS-OR-TEXT orp n0) (AND (IN k0 ,fbo-K) (= ,h (LST (LIST n0 k0)))))))
   (OR (FORSOME n0 (FORSOME m0 (FORSOME c0 (AND (IS-OR-TEXT orp n0) (AND (IS-OR-TEXT orp m0) (AND (IN c0 ,fbo-names)
          (= ,h (LST (LIST n0 m0 ,x c0)))))))))
       (FORSOME n0 (FORSOME m0 (FORSOME c0 (AND (IS-OR-TEXT orp n0) (AND (IS-OR-TEXT orp m0) (AND (IN c0 ,fbo-names)
          (= ,h (LST (LIST n0 m0 c0 ,x))))))))))))

;; ORIGINATES(sp, ENCR(h, K_X), n), n regular: on each sent node, the encryption is one of the content's
;; encryptions; HANDLER gets (kind hyp lit j g y) with (= h g) and (= K_X y) in context
(define (fbo-encr-origin-cases! h x n handler)
  (let ((w `(ENCR ,h ,(fbo-ka x))))
    (fbo-regular-origin-cases! w n
      (lambda (kind hyp lit j)
        (let ((cj (caddr (list-ref lit j))))
          (dks-or-each! (dks-sub-cases! w cj)
            (lambda (e)
              (let ((t (caddr e)))
                (cond
                  ((dk-head-is? e 'IS-SUBTERM) (fbo-var-earlier! w (list-ref e 4) n lit j))
                  ((dk-stl--encr? t)
                   (dks-fact-split! 'encr-injective h (fbo-ka x) (cadr t) (caddr t))
                   (handler kind hyp lit j (cadr t) (caddr t)))
                  (#t (dks-lit-neq! w t)))))))))))


;; a node N of the space and its strand id: the hypothesis H of N's strand, rewritten by the equations
;; EQS (each (= OLD NEW) or (= NEW OLD) in context); returns the rewritten hypothesis
(define (fbo-rewrite-all! h eqs)
  (let loop ((h h) (eqs eqs))
    (if (null? eqs) h
        (let* ((e (car eqs)) (old (cadr e)) (new (caddr e)))
          (loop (if (and (not (equal? old new)) (dk-contains? h old)) (dk-rewrite-h! h old new) h) (cdr eqs))))))

;;; 7.7 (1): {N K}_K_XS originating on a regular node: the node is a server's second, with X its initiator


;; (= P Q) from (= P R) and (= Q R), or the like: the goal (= u v) closed by rewriting through EQS
(define (fbo-paths! eq is)
  (let loop ((is is) (acc '()))
    (if (null? is) (reverse acc)
        (let ((r (dks-lit-path! eq (list 'LST (car is)))))
          (loop (cdr is) (cons r acc))))))

(define (fbo-eq-chain! u v via)
  (dk-have! `(= ,u ,v)
    (lambda ()
      (subst `(= ,u ,via))
      (dks-subst-rfl! `(= ,v ,via)))))

;;; 7.7 (2): {N M A B}_KAS, A /= B, originating on a regular node: the node is an initiator's first, of
;;; Init[A, B, N, M, K] for some K, and N originates there.

;; E @ content(Z), Z in BNODES(c): E = ENCR(G, K_X) originates on a bundle node R1, which is regular (7.5,
;; K_X uncompromised); K! gets R1 (IN R1 (BNODES c)), (IS-REGULAR-NODE isp R1), (ORIGINATES sp E R1) in context
(define (fbo-regular-origin! e z x g k!)
  (let* ((r1 (dk-skolem! (dk-cite! 'bundle-subterm-originates 'c fbo-sp e z))))
    (use-em `(IS-ADVERSARY-NODE ,fbo-isp ,r1)
      (lambda ()
        (ai (dk-apply! (dk-cite! 'or-ltkey-no-adversary-origin 'orp 'c x) r1 g)))
      (lambda ()
        (dk-have! `(IS-REGULAR-NODE ,fbo-isp ,r1)
          (lambda ()
            (mac 'is-regular-node)
            (di)
            (dk-have! `(IS-ADVERSARY-NODE ,fbo-isp ,r1) (lambda () (mac 'is-adversary-node) (dk-ass!)))
            (ai `(NOT (IS-ADVERSARY-NODE ,fbo-isp ,r1)))))
        (k! r1)))))

;; R in BNODES(c), (= (NTH 1 R) J) in context: land (IN (LIST J (NTH 2 R)) (BNODES c)), (NTH 2 R) in IDS, and
;; (NOT (IN (NTH 2 R) ADV-IDS)) when R is regular
(define (fbo-bnode-at! r j)
  (if (not (dk-asm? `(IN ,r (NODES ,fbo-sp))))
      (begin
        (fact 'bundle-space 'c)
        (dk-apply! (dk-cite! 'bundle-nodes-in-space 'c) r)
        (dk-rewrite-h! `(IN ,r (NODES (BSPACE c))) '(BSPACE c) fbo-sp)))
  (dks-fact-split! 'node-parts fbo-sp r)
  (let ((pr `(LIST (NTH 1 ,r) (NTH 2 ,r)))
        (nj `(LIST ,j (NTH 2 ,r))))
    (dk-congr! `(= (NTH 1 ,r) ,j) (lambda (t) `(LIST ,t (NTH 2 ,r))))
    (dk-have! `(IN ,nj (BNODES c))
      (lambda ()
        (subst `(= ,nj ,pr))
        (subst `(= ,pr ,r))
        (dk-ass!)))))

;; the content of the node [J, ID] of a strand whose trace LIT is in context ((= sigma(ID) LIT)), J a numeral:
;; land the node in NODES and its content and direction, reduced; return the content literal
(define (fbo-node-at! id j lit)
  (let* ((sg `((STRAND-MAP ,fbo-sp) ,id))
         (len (length (cdr lit)))
         (nd `(LIST ,j ,id))
         (ej (list-ref lit j)))
    (if (not (dk-asm? `(= (LENGTH ,sg) ,len)))
        (dk-have! `(= (LENGTH ,sg) ,len) (lambda () (subst `(= ,sg ,lit)) (len-r) (rfl))))
    (dk-have! `(= (NTH ,j ,sg) ,ej) (lambda () (subst `(= ,sg ,lit)) (nth-r) (rfl)))
    (dk-have! `(IN ,j NN) (lambda () (arith)))
    (dk-have! `(<= 1 ,j) (lambda () (dk-nn!)))
    (dk-have! `(<= ,j (LENGTH ,sg)) (lambda () (subst `(= (LENGTH ,sg) ,len)) (arith)))
    (fact 'node-intro fbo-sp j id)
    (dk-have! `(= (NTH ,j ((STRAND-MAP ,fbo-sp) (NTH 2 ,nd))) ,ej) (lambda () (nth-r) (dk-ass!)))
    (dk-have! `(= (NTH 1 ,nd) ,j) (lambda () (nth-r) (rfl)))
    (fact 'node-content-eq fbo-sp nd j ej)
    (dk-split-all!)
    (dks-nth-all!)
    (caddr ej)))

;; [I, ID] ==> [J, ID] (I < J numerals, both nodes), and [J, ID] in BNODES(c): land [I, ID] in BNODES(c)
(define (fbo-earlier-in-bundle! id i j)
  (let ((ni `(LIST ,i ,id)) (nj `(LIST ,j ,id)))
    (dk-have! `(SAME-STRAND-BEFORE (BSPACE c) ,ni ,nj)
      (lambda ()
        (subst `(= (BSPACE c) ,fbo-sp))
        (mac 'same-strand-before)
        (nth-r)
        (dk-conj-close! (lambda () (cond ((dk-ass!) #t) ((dk-head-is? (dk-goal) '=) (rfl)) (#t (dk-nn!)))))))
    (dk-apply! (dk-cite! 'bundle-ssb-closed 'c nj) ni)))

;; land E @ (NODE-CONTENT sp ND) for E occurring in the node's literal content C
(define (fbo-sub-at! e nd c . opt)
  (dks-sub-fwd! e c)
  (dk-have! `(IS-SUBTERM ,fbo-T ,fbo-K ,e (NODE-CONTENT ,fbo-sp ,nd))
    (lambda () (dks-subst-ass! (if (pair? opt) (car opt) (dks-eq-for `(NODE-CONTENT ,fbo-sp ,nd)))))))


;;; -----------------------------------------------------------------------
;;; UNIQUELY-ORIGINATES-IN: elimination, the space form implies it, and on a bundle in which u occurs it
;;; gives exactly one originating node of the bundle.

(sp (make-wff '(FORALL spa (FORALL u (FORALL nds (FORALL n (FORALL m
  (IMPLIES (UNIQUELY-ORIGINATES-IN spa u nds) (IMPLIES (IN n nds) (IMPLIES (IN m nds)
  (IMPLIES (ORIGINATES spa u n) (IMPLIES (ORIGINATES spa u m) (= m n)))))))))))))
(dk-peel!)
(mac-h 'uniquely-originates-in '(UNIQUELY-ORIGINATES-IN spa u nds))
(let* ((all (dk-pick (lambda (f) (and (dk-head-is? f 'FORALL) (dk-contains? f 'ORIGINATES))) "uniqueness"))
       (inner (dk-apply! all 'n)))
  (dk-apply! inner 'm)
  (dk-ass!))
(qed 'uniquely-originates-in-elim)

(sp (make-wff '(FORALL spa (FORALL u (FORALL nds
  (IMPLIES (UNIQUELY-ORIGINATES spa u) (UNIQUELY-ORIGINATES-IN spa u nds)))))))
(dk-peel!)
(mac 'uniquely-originates-in)
(dk-peel!)
(let ((g (dk-goal)))
  (fact 'originates-unique 'spa 'u (caddr g) (cadr g))
  (dk-ass!))
(qed 'uniquely-originates-in-of-space)

(sp (make-wff '(FORALL c (FORALL spa (FORALL u (FORALL z
  (IMPLIES (IS-BUNDLE c) (IMPLIES (= (BSPACE c) spa) (IMPLIES (UNIQUELY-ORIGINATES-IN spa u (BNODES c))
  (IMPLIES (IN z (BNODES c)) (IMPLIES (IS-SUBTERM (TOKENS spa) (KEYS spa) u (NODE-CONTENT spa z))
    (FORSOME r (AND (IN r (BNODES c)) (AND (ORIGINATES spa u r)
      (FORALL m (IMPLIES (IN m (BNODES c)) (IMPLIES (ORIGINATES spa u m) (= m r))))))))))))))))))
(dk-peel!)
(let ((r (dk-skolem! (dk-cite! 'bundle-subterm-originates 'c 'spa 'u 'z))))
  (ew r)
  (dk-conj-close!
    (lambda ()
      (if (dk-head-is? (dk-goal) 'FORALL)
          (let* ((lnd (dk-peel!))
                 (g (dk-goal)))
            (fact 'uniquely-originates-in-elim 'spa 'u '(BNODES c) r (cadr g))
            (dk-ass!))
          (dk-ass!)))))
(qed 'uniquely-originates-in-bundle-exists)

;;; -----------------------------------------------------------------------
;;; THE NONCE SOURCES, relativised to a set N of nodes: {Na MM U V}_KAS originating on a regular node R1 of N,
;;; Na originating on at most one node of N, the initiator's originating node [1, s] in N: then MM = M, U = A,
;;; V = B.  Likewise for a responder, with [2, s].

(define (fbo-source-stmt kind)
  (let ((own (if (eq? kind 'init) `(IS-OR-INIT orp ((STRAND-MAP ,fbo-sp) s) a b na m k)
                                 `(IS-OR-RESP orp ((STRAND-MAP ,fbo-sp) s) a b na m k h g)))
        (key (fbo-ka (if (eq? kind 'init) 'a 'b)))
        (j0 (if (eq? kind 'init) 1 2)))
    `(FORALL orp (FORALL s (FORALL a (FORALL b (FORALL na (FORALL m (FORALL k (FORALL h (FORALL g
      (FORALL r1 (FORALL mm (FORALL u (FORALL v (FORALL nds
      ,(dks-curry (list '(IS-OR-SPACE orp) `(IN s (IDS ,fbo-sp)) own `(UNIQUELY-ORIGINATES-IN ,fbo-sp na nds)
                        `(IN (LIST ,j0 s) nds) '(IN r1 nds)
                        `(IS-REGULAR-NODE ,fbo-isp r1) `(IN mm ,fbo-T) `(IN u ,fbo-names) `(IN v ,fbo-names)
                        `(ORIGINATES ,fbo-sp (ENCR (LST (LIST na mm u v)) ,key) r1))
         '(AND (= mm m) (AND (= u a) (= v b))))))))))))))))))))

;; R in NDS, R = [NTH 1 R, NTH 2 R] and (= (NTH 1 R) J) in context: land (IN (LIST J (NTH 2 R)) NDS)
(define (fbo-in-at! r j nds)
  (let ((pr `(LIST (NTH 1 ,r) (NTH 2 ,r)))
        (nj `(LIST ,j (NTH 2 ,r))))
    (if (not (dk-asm? `(IN ,nj ,nds)))
        (begin
          (dk-congr! `(= (NTH 1 ,r) ,j) (lambda (t) `(LIST ,t (NTH 2 ,r))))
          (dk-have! `(IN ,nj ,nds)
            (lambda ()
              (subst `(= ,nj ,pr))
              (subst `(= ,pr ,r))
              (dk-ass!)))))))

(define (fbo-source-proof! kind)
  (let* ((own (if (eq? kind 'init) `(IS-OR-INIT orp ((STRAND-MAP ,fbo-sp) s) a b na m k)
                                 `(IS-OR-RESP orp ((STRAND-MAP ,fbo-sp) s) a b na m k h g)))
         (x (if (eq? kind 'init) 'a 'b))
         (j0 (if (eq? kind 'init) 1 2))
         (hh '(LST (LIST na mm u v))))
    (dk-peel!)
    (fbo-or-space!)
    (fbo-name! 'u) (fbo-name! 'v)
    (let ((own-lit (fbo-open! own)))
      (dk-cite! 'token-in-msgs fbo-T fbo-K 'mm)
      (dks-msg! hh)
      (if (eq? kind 'init)
          (fact 'or-init-nonce-originates 'orp 's 'a 'b 'na 'm 'k)
          (fact 'or-resp-nonce-originates 'orp 's 'a 'b 'na 'm 'k 'h 'g))
      (fbo-encr-origin-cases! hh x 'r1
        (lambda (kind2 hyp lit j gg y)
          (if (eq? kind2 'serv)
              (dks-lit-neq! hh gg)
              (let* ((ps (cdddr hyp))
                     (ws (cdr (cadr gg)))
                     (es (fbo-paths! `(= ,hh ,gg) '(1 2 3 4)))
                     (j1 (if (eq? kind2 'init) 1 2))
                     (id `(NTH 2 r1)))
                (if (not (= j j1)) (error "fbo-source-proof!: the encryption sits at a node other than the nonce's" j j1))
                ;; the nonce na originates on r1's strand at j1, and at [j0, s]; both nodes are in nds
                (dk-landed* (lambda () (apply fact (if (eq? kind2 'init) 'or-init-nonce-originates 'or-resp-nonce-originates)
                                              'orp id ps)))
                (dk-rewrite-h! `(ORIGINATES ,fbo-sp ,(car ws) (LIST ,j1 ,id)) (car ws) 'na)
                (fbo-in-at! 'r1 j1 'nds)
                (fact 'uniquely-originates-in-elim fbo-sp 'na 'nds `(LIST ,j0 s) `(LIST ,j1 ,id))
                (dks-fact-split! 'node-pair-injective j1 id j0 's)
                (if (not (= j0 j1))
                    (dks-nn-absurd! `(= ,j1 ,j0))
                    ;; the same strand: the two traces agree
                    (let* ((lit-r (dk-pick (lambda (f) (and (dk-head-is? f '=) (equal? (cadr f) `((STRAND-MAP ,fbo-sp) ,id)))) "r1's trace"))
                           (eq `(= ,(caddr lit-r) ,own-lit)))
                      (dk-have! eq (lambda () (subst `(= ,(caddr lit-r) ((STRAND-MAP ,fbo-sp) ,id)))
                                              (subst `(= ,id s)) (dk-ass!)))
                      (let* ((pm (dks-lit-path! eq (if (eq? kind 'init) '(1 2 LST 1) '(2 2 LST 1))))
                            (pa (dks-lit-path! eq (if (eq? kind 'init) '(1 2 LST 2) '(2 2 LST 2))))
                            (pb (dks-lit-path! eq (if (eq? kind 'init) '(1 2 LST 3) '(2 2 LST 3)))))
                        (dk-conj-close!
                          (lambda ()
                            (let* ((goal (dk-goal)) (lhs (cadr goal))
                                   (mid (cond ((eq? lhs 'mm) (cadr ws)) ((eq? lhs 'u) (caddr ws)) (#t (cadddr ws)))))
                              (fbo-eq-chain! lhs (caddr goal) mid))))))))))))))

(sp (make-wff (fbo-source-stmt 'init)))
(fbo-source-proof! 'init)
(qed 'or-initiator-nonce-source-in)

(sp (make-wff (fbo-source-stmt 'resp)))
(fbo-source-proof! 'resp)
(qed 'or-responder-nonce-source-in)
;;; THEOREM 7.8: the initiator's guarantee, Na uniquely originating in C.
(sp (make-wff `(FORALL orp (FORALL c (FORALL s (FORALL a (FORALL b (FORALL na (FORALL m (FORALL k
  ,(dks-curry (list '(IS-OR-SPACE orp) '(IS-BUNDLE c) `(= (BSPACE c) ,fbo-sp) `(IN s (IDS ,fbo-sp)) '(NOT (= a b))
                    `(UNIQUELY-ORIGINATES-IN ,fbo-sp na (BNODES c))
                    `(NOT (IN ,(fbo-ka 'a) (ADV-TOKENS ,fbo-isp))) `(NOT (IN ,(fbo-ka 'b) (ADV-TOKENS ,fbo-isp)))
                    `(IS-OR-INIT orp ((STRAND-MAP ,fbo-sp) s) a b na m k)
                    '(IN (LIST 2 s) (BNODES c)))
     `(FORSOME nb (AND (IN nb ,fbo-T)
        (AND (FORSOME sr (AND (IN sr (IDS ,fbo-sp)) (AND (NOT (IN sr (ADV-IDS ,fbo-isp))) (AND (IN (LIST 2 sr) (BNODES c))
               (FORSOME k0 (FORSOME h0 (FORSOME g0 (IS-OR-RESP orp ((STRAND-MAP ,fbo-sp) sr) a b nb m k0 h0 g0))))))))
             (FORSOME sv (AND (IN sv (IDS ,fbo-sp)) (AND (NOT (IN sv (ADV-IDS ,fbo-isp))) (AND (IN (LIST 2 sv) (BNODES c))
               (IS-OR-SERV orp ((STRAND-MAP ,fbo-sp) sv) a b na nb m k)))))))))))))))))))
(dk-peel!)
(fbo-or-space!)
(let* ((own `(IS-OR-INIT orp ((STRAND-MAP ,fbo-sp) s) a b na m k))
       (own-lit (fbo-open! own))
       (c2 (fbo-node-at! 's 2 own-lit))
       (c1o (fbo-node-at! 's 1 own-lit))
       (e1o (fbo-earlier-in-bundle! 's 1 2))
       (e `(ENCR (LST (LIST na k)) ,(fbo-ka 'a))))
  (fbo-sub-at! e '(LIST 2 s) c2)
  (fbo-regular-origin! e '(LIST 2 s) 'a '(LST (LIST na k))
    (lambda (r1)
      (dks-fact-split! 'or-77-server 'orp 'a r1 'na 'k)
      (let ((sv `(NTH 2 ,r1)))
        (fbo-bnode-at! r1 2)
        (fbo-regular! r1)
        (dks-or-each! (dk-pick (lambda (f) (and (dk-head-is? f 'OR) (dk-contains? f 'IS-OR-SERV))) "the two server shapes")
          (lambda (d)
            (let* ((ws (dks-trace-witnesses! d 3))
                   (sh (dk-pick (lambda (f) (and (dk-head-is? f 'IS-OR-SERV) (dk-contains? f (car (last-pair ws))))) "the server"))
                   (ps (cdddr sh))                 ; a' b' na' nb' m' k
                   (lit (fbo-open! sh))
                   (c1 (fbo-node-at! sv 1 lit))
                   (c2s (fbo-node-at! sv 2 lit))
                   (a-resp? (equal? (cadr ps) 'a)))
              (fbo-earlier-in-bundle! sv 1 2)
              (if a-resp?
                  ;; Serv[a0, A, o0, Na, m0, K]: {Na m0 a0 A}_KAS would be the initiator's own, so A = B
                  (let ((e2 `(ENCR (LST (LIST na ,(list-ref ps 4) ,(car ps) a)) ,(fbo-ka 'a))))
                    (fbo-sub-at! e2 `(LIST 1 ,sv) c1)
                    (fbo-regular-origin! e2 `(LIST 1 ,sv) 'a (cadr e2)
                      (lambda (r2)
                        (dks-fact-split! 'or-initiator-nonce-source-in 'orp 's 'a 'b 'na 'm 'k 'k 'k r2 (list-ref ps 4) (car ps) 'a '(BNODES c))
                        (dk-have! '(= a b) (lambda () (dks-subst-rfl! '(= b a))))
                        (ai '(NOT (= a b))))))
                  ;; Serv[A, b0, Na, o0, m0, K]: the initiator's own {Na M A B}_KAS, so b0 = B and m0 = M
                  (let ((e1 `(ENCR (LST (LIST na ,(list-ref ps 4) a ,(cadr ps))) ,(fbo-ka 'a))))
                    (fbo-sub-at! e1 `(LIST 1 ,sv) c1)
                    (fbo-regular-origin! e1 `(LIST 1 ,sv) 'a (cadr e1)
                      (lambda (r2)
                        (dks-fact-split! 'or-initiator-nonce-source-in 'orp 's 'a 'b 'na 'm 'k 'k 'k r2 (list-ref ps 4) 'a (cadr ps) '(BNODES c))
                        (let* ((b0 (cadr ps)) (o0 (list-ref ps 3)) (m0 (list-ref ps 4))
                               (sh2 (fbo-rewrite-all! sh (list `(= ,b0 b) `(= ,m0 m))))
                               (c1b (dk-rewrite-h! (dks-eq-for `(NODE-CONTENT ,fbo-sp (LIST 1 ,sv))) b0 'b))
                               (c1c (dk-rewrite-h! c1b m0 'm))
                               (e3 `(ENCR (LST (LIST ,o0 m a b)) ,(fbo-ka 'b))))
                          (fbo-sub-at! e3 `(LIST 1 ,sv) (caddr c1c) c1c)
                          (fbo-regular-origin! e3 `(LIST 1 ,sv) 'b (cadr e3)
                            (lambda (r3)
                              (dks-fact-split! 'or-77-responder 'orp r3 o0 'm 'a 'b)
                              (fbo-bnode-at! r3 2)
                              (fbo-regular! r3)
                              (ew o0)
                              (dk-conj-close!
                                (lambda ()
                                  (cond ((dk-ass!) #t)
                                        ((dk-contains? (dk-goal) 'IS-OR-RESP)
                                         (ew `(NTH 2 ,r3)) (dk-conj-close! (lambda () (dk-ass!))))
                                        (#t (ew sv) (dk-conj-close! (lambda () (dk-ass!)))))))))))))))))))))
(qed 'or-initiator-guarantee-in-bundle)

;;; THEOREM 7.9: the responder's guarantee, Nb uniquely originating in C.
(sp (make-wff `(FORALL orp (FORALL c (FORALL s (FORALL a (FORALL b (FORALL nb (FORALL m (FORALL k (FORALL h (FORALL g
  ,(dks-curry (list '(IS-OR-SPACE orp) '(IS-BUNDLE c) `(= (BSPACE c) ,fbo-sp) `(IN s (IDS ,fbo-sp)) '(NOT (= a b))
                    `(UNIQUELY-ORIGINATES-IN ,fbo-sp nb (BNODES c))
                    `(NOT (IN ,(fbo-ka 'a) (ADV-TOKENS ,fbo-isp))) `(NOT (IN ,(fbo-ka 'b) (ADV-TOKENS ,fbo-isp)))
                    `(IS-OR-RESP orp ((STRAND-MAP ,fbo-sp) s) a b nb m k h g)
                    '(IN (LIST 3 s) (BNODES c)))
     `(AND (FORSOME si (AND (IN si (IDS ,fbo-sp)) (AND (NOT (IN si (ADV-IDS ,fbo-isp))) (AND (IN (LIST 1 si) (BNODES c))
             (FORSOME n0 (FORSOME k0 (IS-OR-INIT orp ((STRAND-MAP ,fbo-sp) si) a b n0 m k0)))))))
           (FORSOME sv (AND (IN sv (IDS ,fbo-sp)) (AND (NOT (IN sv (ADV-IDS ,fbo-isp))) (AND (IN (LIST 2 sv) (BNODES c))
             (FORSOME n0 (IS-OR-SERV orp ((STRAND-MAP ,fbo-sp) sv) a b n0 nb m k))))))))))))))))))))
(dk-peel!)
(fbo-or-space!)
(let* ((own `(IS-OR-RESP orp ((STRAND-MAP ,fbo-sp) s) a b nb m k h g))
       (own-lit (fbo-open! own))
       (c3 (fbo-node-at! 's 3 own-lit))
       (c2o (fbo-node-at! 's 2 own-lit))
       (e2o (fbo-earlier-in-bundle! 's 2 3))
       (e `(ENCR (LST (LIST nb k)) ,(fbo-ka 'b))))
  (fbo-sub-at! e '(LIST 3 s) c3)
  (fbo-regular-origin! e '(LIST 3 s) 'b '(LST (LIST nb k))
    (lambda (r1)
      (dks-fact-split! 'or-77-server 'orp 'b r1 'nb 'k)
      (let ((sv `(NTH 2 ,r1)))
        (fbo-bnode-at! r1 2)
        (fbo-regular! r1)
        (dks-or-each! (dk-pick (lambda (f) (and (dk-head-is? f 'OR) (dk-contains? f 'IS-OR-SERV))) "the two server shapes")
          (lambda (d)
            (let* ((ws (dks-trace-witnesses! d 3))
                   (sh (dk-pick (lambda (f) (and (dk-head-is? f 'IS-OR-SERV) (dk-contains? f (car (last-pair ws))))) "the server"))
                   (ps (cdddr sh))                 ; a' b' na' nb' m' k
                   (lit (fbo-open! sh))
                   (c1 (fbo-node-at! sv 1 lit))
                   (c2s (fbo-node-at! sv 2 lit))
                   (b-resp? (equal? (cadr ps) 'b)))
              (fbo-earlier-in-bundle! sv 1 2)
              (if (not b-resp?)
                  ;; Serv[B, b0, Nb, o0, m0, K]: {Nb m0 B b0}_KBS would be the responder's own, so B = A
                  (let ((e1 `(ENCR (LST (LIST nb ,(list-ref ps 4) b ,(cadr ps))) ,(fbo-ka 'b))))
                    (fbo-sub-at! e1 `(LIST 1 ,sv) c1)
                    (fbo-regular-origin! e1 `(LIST 1 ,sv) 'b (cadr e1)
                      (lambda (r2)
                        (dks-fact-split! 'or-responder-nonce-source-in 'orp 's 'a 'b 'nb 'm 'k 'h 'g r2 (list-ref ps 4) 'b (cadr ps) '(BNODES c))
                        (dk-have! '(= a b) (lambda () (dks-subst-rfl! '(= b a))))
                        (ai '(NOT (= a b))))))
                  ;; Serv[a0, B, o0, Nb, m0, K]: the responder's own {Nb M A B}_KBS, so a0 = A and m0 = M
                  (let ((e2 `(ENCR (LST (LIST nb ,(list-ref ps 4) ,(car ps) b)) ,(fbo-ka 'b))))
                    (fbo-sub-at! e2 `(LIST 1 ,sv) c1)
                    (fbo-regular-origin! e2 `(LIST 1 ,sv) 'b (cadr e2)
                      (lambda (r2)
                        (dks-fact-split! 'or-responder-nonce-source-in 'orp 's 'a 'b 'nb 'm 'k 'h 'g r2 (list-ref ps 4) (car ps) 'b '(BNODES c))
                        (let* ((a0 (car ps)) (o0 (list-ref ps 2)) (m0 (list-ref ps 4))
                               (sh2 (fbo-rewrite-all! sh (list `(= ,a0 a) `(= ,m0 m))))
                               (c1b (dk-rewrite-h! (dks-eq-for `(NODE-CONTENT ,fbo-sp (LIST 1 ,sv))) a0 'a))
                               (c1c (dk-rewrite-h! c1b m0 'm))
                               (e3 `(ENCR (LST (LIST ,o0 m a b)) ,(fbo-ka 'a))))
                          (fbo-sub-at! e3 `(LIST 1 ,sv) (caddr c1c) c1c)
                          (fbo-regular-origin! e3 `(LIST 1 ,sv) 'a (cadr e3)
                            (lambda (r3)
                              (dks-fact-split! 'or-77-initiator 'orp r3 o0 'm 'a 'b)
                              (fbo-bnode-at! r3 1)
                              (fbo-regular! r3)
                              (dk-conj-close!
                                (lambda ()
                                  (cond ((dk-ass!) #t)
                                        ((dk-contains? (dk-goal) 'IS-OR-INIT)
                                         (ew `(NTH 2 ,r3))
                                         (dk-conj-close! (lambda () (if (dk-head-is? (dk-goal) 'FORSOME) (begin (ew o0) (dk-ass!)) (dk-ass!)))))
                                        (#t (ew sv)
                                            (dk-conj-close! (lambda () (if (dk-head-is? (dk-goal) 'FORSOME) (begin (ew o0) (dk-ass!)) (dk-ass!))))))))))))))))))))))
(qed 'or-responder-guarantee-in-bundle)
