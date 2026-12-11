;;; ca8-semiperiodic.scm -- complex-analysis Proposition 8.3 (semiperiodicity).  Agent CA-8, 2026-11-07.
;;; Library: complex-analysis.  Vocabulary: structure-library/ca8-theta.scm.
;;;
;;;   semiperiodic-of-nonvanishing          8.3: a nowhere-zero entire f has the automorphy factor
;;;                                         w |-> z |-> f(z + w) / f(z)  (237), for any W subset CC
;;;   semiperiodic-of-nonvanishing-sp       ... hence IS-SEMIPERIODIC(W, f)
;;;   semiperiodic-product                  8.3: the product of the automorphy factors of f and g is one of f g
;;;
;;; The book states 8.3 for a discrete additive subgroup W; the proof uses neither hypothesis, and the
;;; statements here hold for any W subset CC.  Helper prefix c8s-.

(define (c8s-open?) (not (sequent-node-grounded? (proof-state-focus *ps*))))
(define (c8s-ass!) (if (c8s-open?) (ass)))

(define (c8s-conj fs) (if (null? (cdr fs)) (car fs) (list 'AND (car fs) (c8s-conj (cdr fs)))))

;;; cite THM whose antecedent is the conjunction FS (each already in context)
(define (c8s-cite-and! thm fs . terms)
  (let ((c (c8s-conj fs)))
    (if (not (dk-asm? c)) (dk-have! c (lambda () (dk-conj-close! (lambda () (ass))))))
    (apply dk-cite! thm terms)))

(define (c8s-cc! t)                      ; (IN t CC) for t = x + y or x * y with x, y typed
  (if (not (dk-asm? (list 'IN t 'CC)))
      (let ((thm (if (eq? (car t) '+) 'cc-add-closed 'cc-mul-closed)))
        (c8s-cite-and! thm (list (list 'IN (cadr t) 'CC) (list 'IN (caddr t) 'CC)) (cadr t) (caddr t)))))

(define (c8s-recip! y)                   ; (IN (recip y) CC), y typed and nonzero in context
  (if (not (dk-asm? (list 'IN (list 'recip y) 'CC)))
      (c8s-cite-and! 'cc-recip-closed (list (list 'IN y 'CC) (list 'NOT (list '= y 0))) y)))

;;; a ring identity over CC, quantified, proved by crs on a lane; returns the formula
(define (c8s-ring-law! vars lhs rhs)
  (let ((f (let loop ((vs vars))
             (if (null? vs)
                 (list '= lhs rhs)
                 (list 'FORALL (car vs) (list 'IMPLIES (list 'IN (car vs) 'CC) (loop (cdr vs))))))))
    (if (not (dk-asm? f)) (dk-have! f (lambda () (dk-peel!) (crs))))
    f))

;;; ---------------------------------------------------------------------------
;;; 8.3, first half

(define c8s-AL '(VNB-LAMBDA c8w_ spw_ (VNB-LAMBDA c8z_ CC (* (spf_ (+ c8z_ c8w_)) (recip (spf_ c8z_))))))

(sp (make-wff (list 'FORALL 'spw_ (list 'IMPLIES '(SUBSET spw_ CC)
  (list 'FORALL 'spf_ (list 'IMPLIES '(HOLOMORPHIC-ON CC spf_)
    (list 'IMPLIES '(FORALL c8y_ (IMPLIES (IN c8y_ CC) (NOT (= (spf_ c8y_) 0))))
      (list 'IS-AUTOMORPHY-FACTOR 'spw_ 'spf_ c8s-AL))))))))
(dk-peel!)
(let* ((g0 (dk-goal)) (wset (cadr g0)) (ff (caddr g0))
       (nz (dk-pick (lambda (q) (and (dk-head-is? q 'FORALL) (dk-contains? q 'NOT))) "nonvanishing")))
  (dk-cite! 'holomorphic-on-in-fun 'CC ff)
  (fact 'cc-is-set)
  (dk-cite! 'subclass-of-set-is-set wset 'CC)
  (mac 'is-automorphy-factor)
  (dk-conj-close!
   (lambda ()
     (let ((g (dk-goal)))
       (cond
        ((dk-asm? g) (ass))
        ((dk-head-is? g 'IN)
         ;; the factor is a function wset -> FUN(CC, CC)
         (dk-lam-type!
          (lambda ()
            (let ((w (dk-di-var!)))
              (dk-cite! 'subset-mem-fwd wset 'CC w)
              (dk-lam-type!
               (lambda ()
                 (let ((z (dk-di-var!)))
                   (c8s-cc! (list '+ z w))
                   (dk-cite! 'fun-apply-type-c ff 'CC 'CC (list '+ z w))
                   (dk-cite! 'fun-apply-type-c ff 'CC 'CC z)
                   (dk-apply! nz z)
                   (c8s-recip! (list ff z))
                   (c8s-cc! (list '* (list ff (list '+ z w)) (list 'recip (list ff z))))
                   (c8s-ass!))))))))
        ((dk-head-is? g 'FORALL)
         (let* ((landed (dk-peel!))
                (z (cadr (car (filter (lambda (q) (and (dk-head-is? q 'IN) (eq? (caddr q) 'CC))) landed))))
                (w (cadr (car (filter (lambda (q) (and (dk-head-is? q 'IN) (equal? (caddr q) wset))) landed))))
                (zw (list '+ z w)) (aa (list ff zw)) (bb (list ff z)) (rr0 (list 'recip bb)))
           (dk-cite! 'subset-mem-fwd wset 'CC w)
           (c8s-cc! zw)
           (dk-cite! 'fun-apply-type-c ff 'CC 'CC zw)
           (dk-cite! 'fun-apply-type-c ff 'CC 'CC z)
           (dk-apply! nz z)
           (dk-apply! nz zw)
           (c8s-recip! bb)
           (c8s-cc! (list '* aa rr0))
           (dk-lam-b!)
           ;; (aa rr0) bb = aa
           (let* ((law (c8s-ring-law! '(c8a_ c8b_ c8c_) '(* (* c8a_ c8b_) c8c_) '(* c8a_ (* c8c_ c8b_))))
                  (inv (c8s-cite-and! 'cc-recip-inverse (list (list 'IN bb 'CC) (list 'NOT (list '= bb 0))) bb))
                  (eq2 (list '= aa (list '* (list '* aa rr0) bb))))
             (dk-have! eq2
               (lambda ()
                 (dk-apply! law aa rr0 bb)
                 (subst (list '= (list '* (list '* aa rr0) bb) (list '* aa (list '* bb rr0))))
                 (subst (list '= (list '* bb rr0) 1))
                 (dk-have! (list '= (list '* aa 1) aa) (lambda () (crs)))
                 (subst (list '= (list '* aa 1) aa))
                 (if (c8s-open?) (rfl))))
             (dk-have! (list 'NOT (list '= (list '* aa rr0) 0))
               (lambda ()
                 (di)
                 (let ((e1 (dk-rewrite-h! eq2 (list '* aa rr0) 0)))
                   (dk-have! (list '= (list '* 0 bb) 0) (lambda () (crs)))
                   (dk-rewrite-h! e1 (list '* 0 bb) 0)
                   (ai (list 'NOT (list '= aa 0))))))
             (dk-conj-close! (lambda () (ass))))))
        (#t (error "c8s: unexpected conjunct" (expression->string g))))))))
(qed 'semiperiodic-of-nonvanishing)

(sp (make-wff '(FORALL spw_ (IMPLIES (SUBSET spw_ CC)
  (FORALL spf_ (IMPLIES (HOLOMORPHIC-ON CC spf_)
    (IMPLIES (FORALL c8y_ (IMPLIES (IN c8y_ CC) (NOT (= (spf_ c8y_) 0))))
      (IS-SEMIPERIODIC spw_ spf_))))))))
(dk-peel!)
(let* ((g0 (dk-goal)) (wset (cadr g0)) (ff (caddr g0)))
  (mac 'is-semiperiodic)
  (let ((inst (dk-cite! 'semiperiodic-of-nonvanishing wset ff)))
    (ew (cadddr inst))
    (ass)))
(qed 'semiperiodic-of-nonvanishing-sp)

;;; ---------------------------------------------------------------------------
;;; 8.3, second half: the product

(define c8s-FG '(VNB-LAMBDA c8z_ CC (* (spf_ c8z_) (spg_ c8z_))))
(define c8s-AB '(VNB-LAMBDA c8w_ spw_ (VNB-LAMBDA c8z_ CC (* ((spa_ c8w_) c8z_) ((spb_ c8w_) c8z_)))))

(sp (make-wff (list 'FORALL 'spw_ (list 'FORALL 'spf_ (list 'FORALL 'spg_ (list 'FORALL 'spa_ (list 'FORALL 'spb_
  (list 'IMPLIES '(IS-AUTOMORPHY-FACTOR spw_ spf_ spa_)
    (list 'IMPLIES '(IS-AUTOMORPHY-FACTOR spw_ spg_ spb_)
      (list 'IS-AUTOMORPHY-FACTOR 'spw_ c8s-FG c8s-AB))))))))))
(dk-peel!)
(let* ((fg0 (caddr (dk-goal))) (ff0 (car (cadr (cadddr fg0))))
       (ha (dk-pick (lambda (q) (and (dk-head-is? q 'IS-AUTOMORPHY-FACTOR) (equal? (caddr q) ff0))) "factor of f"))
       (hb (dk-pick (lambda (q) (and (dk-head-is? q 'IS-AUTOMORPHY-FACTOR) (not (equal? q ha)))) "factor of g"))
       (wset (cadr ha)) (ff (caddr ha)) (AL (cadddr ha)) (gg (caddr hb)) (BE (cadddr hb)) (FG (caddr (dk-goal))))
  ;; open both hypotheses on lanes, keeping them
  (define (c8s-parts h)
    (dk-have! (list 'AND (list 'HOLOMORPHIC-ON 'CC (caddr h))
                (list 'AND (list 'SUBSET wset 'CC) (list 'IN (cadddr h) (list 'FUN wset '(FUN CC CC)))))
      (lambda () (mac-h 'is-automorphy-factor h) (dk-split-all!) (dk-conj-close! (lambda () (ass)))))
    (dk-split-all!)
    (let ((law (list 'FORALL 'c8o_ (list 'IMPLIES (list 'IN 'c8o_ wset)
                 (list 'FORALL 'c8x_ (list 'IMPLIES '(IN c8x_ CC)
                   (list 'AND (list 'NOT (list '= (list (list (cadddr h) 'c8o_) 'c8x_) 0))
                         (list '= (list (caddr h) '(+ c8x_ c8o_)) (list '* (list (list (cadddr h) 'c8o_) 'c8x_) (list (caddr h) 'c8x_))))))))))
      (dk-have! law (lambda () (mac-h 'is-automorphy-factor h) (dk-split-all!) (ass)))
      law))
  (let ((lawa (c8s-parts ha)) (lawb (c8s-parts hb)))
    (dk-cite! 'holomorphic-on-in-fun 'CC ff)
    (dk-cite! 'holomorphic-on-in-fun 'CC gg)
    (fact 'cc-is-set)
    (dk-cite! 'subclass-of-set-is-set wset 'CC)
    (mac 'is-automorphy-factor)
    (dk-conj-close!
     (lambda ()
       (let ((g (dk-goal)))
         (cond
          ((dk-asm? g) (ass))
          ((dk-head-is? g 'HOLOMORPHIC-ON)
           (dk-have! (list 'IN FG '(FUN CC CC))
             (lambda ()
               (dk-lam-type!
                (lambda ()
                  (let ((z (dk-di-var!)))
                    (dk-cite! 'fun-apply-type-c ff 'CC 'CC z)
                    (dk-cite! 'fun-apply-type-c gg 'CC 'CC z)
                    (c8s-cc! (list '* (list ff z) (list gg z)))
                    (c8s-ass!))))))
           (let ((pw (list 'FORALL 'hbx_ (list 'IMPLIES '(IN hbx_ CC) (list '== (list FG 'hbx_) (list '* (list ff 'hbx_) (list gg 'hbx_)))))))
             (dk-have! pw
               (lambda ()
                 (let ((z (dk-di-var!)))
                   (dk-cite! 'fun-apply-type-c ff 'CC 'CC z)
                   (dk-cite! 'fun-apply-type-c gg 'CC 'CC z)
                   (c8s-cc! (list '* (list ff z) (list gg z)))
                   (dk-lam-b!)
                   (if (c8s-open?) (qrfl)))))
             (dk-cite! 'holomorphic-product 'CC ff gg FG)
             (c8s-ass!)))
          ((dk-head-is? g 'IN)
           (dk-lam-type!
            (lambda ()
              (let ((w (dk-di-var!)))
                (dk-cite! 'fun-apply-type-c AL wset '(FUN CC CC) w)
                (dk-cite! 'fun-apply-type-c BE wset '(FUN CC CC) w)
                (dk-lam-type!
                 (lambda ()
                   (let ((z (dk-di-var!)))
                     (dk-cite! 'fun-apply-type-c (list AL w) 'CC 'CC z)
                     (dk-cite! 'fun-apply-type-c (list BE w) 'CC 'CC z)
                     (c8s-cc! (list '* (list (list AL w) z) (list (list BE w) z)))
                     (c8s-ass!))))))))
          ((dk-head-is? g 'FORALL)
           (let* ((landed (dk-peel!))
                  (z (cadr (car (filter (lambda (q) (and (dk-head-is? q 'IN) (eq? (caddr q) 'CC))) landed))))
                  (w (cadr (car (filter (lambda (q) (and (dk-head-is? q 'IN) (equal? (caddr q) wset))) landed))))
                  (zw (list '+ z w))
                  (a (list (list AL w) z)) (b (list (list BE w) z)))
             (dk-cite! 'subset-mem-fwd wset 'CC w)
             (c8s-cc! zw)
             (dk-cite! 'fun-apply-type-c AL wset '(FUN CC CC) w)
             (dk-cite! 'fun-apply-type-c BE wset '(FUN CC CC) w)
             (dk-cite! 'fun-apply-type-c (list AL w) 'CC 'CC z)
             (dk-cite! 'fun-apply-type-c (list BE w) 'CC 'CC z)
             (dk-cite! 'fun-apply-type-c ff 'CC 'CC z)
             (dk-cite! 'fun-apply-type-c gg 'CC 'CC z)
             (dk-cite! 'fun-apply-type-c ff 'CC 'CC zw)
             (dk-cite! 'fun-apply-type-c gg 'CC 'CC zw)
             (let ((ia (dk-apply! lawa w z)) (ib (dk-apply! lawb w z)))
               (dk-split-all!)
               (c8s-cc! (list '* a b))
               (dk-lam-b!)
               (dk-conj-close!
                (lambda ()
                  (let ((g2 (dk-goal)))
                    (if (dk-head-is? g2 'NOT)
                        (begin (dk-cite! 'cc-mul-nonzero a b) (c8s-ass!))
                        (begin
                          (subst (list '= (list ff zw) (list '* a (list ff z))))
                          (subst (list '= (list gg zw) (list '* b (list gg z))))
                          (crs)))))))))
          (#t (error "c8s: unexpected conjunct" (expression->string g)))))))))
(qed 'semiperiodic-product)
