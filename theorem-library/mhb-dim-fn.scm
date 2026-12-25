;;; mhb-dim-fn.scm -- THE HILBERT DIMENSION AS A FUNCTION: DIM(v) (structure-library/hilbert-dim-vocab) and
;;; x |-> dim H(x) on a measurable Hilbert bundle (Thayer, "Operadores", docs/th-main.pdf, ch. 10, s.10.1:
;;; Cor. 10.7, Prop. 10.6, Ex. 10.3's dimension function).
;;; Agent CH10-W3D, 2026-12-22.  Library: operator-algebras.  Helper prefix dm7- / dm7 binders.
;;;
;;; THE RESULTS
;;;   dim-is-hilbert-dim           v a separable Hilbert space  =>  DIM(v) in NN u {POS-INF} and
;;;                                HAS-HILBERT-DIM(v, DIM(v));
;;;   dim-of-hilbert-dim           v a Hilbert space, m in NN u {POS-INF}, HAS-HILBERT-DIM(v, m)  =>  DIM(v) = m;
;;;   mhb-dim-dimension-function   for a bundle h, x |-> DIM(H(x)) on PTS(h) is a dimension function
;;;                                (IS-DIMENSION-FUNCTION(PTS h, SIGMA h, .));
;;;   mhb-dim-esum                 Cor. 10.7: for a pre-orthoframe e, DIM(H(x)) = sum_k <e_k(x)|e_k(x)>;
;;;   mhb-orthoframe-nonzero-dim   for an orthoframe e, e_j(x) /= 0 exactly when j < DIM(H(x))
;;;                                (Prop. 10.6 (a), (b) with the dimension named);
;;;   mhb-dim-level-measurable     the level sets { x in PTS(h) : DIM(H(x)) = n }, n in NN u {POS-INF}, are in
;;;                                SIGMA(h).
;;; H(x) is (FIBRE h)(x).  The first two unfold DIM and use `iota-d' (rake-esup-defined.scm is the model);
;;; the rest cite them.
;;;
;;; Cites CH10-B3's separable-hilbert-dim, mhb-fibre-separable, mhb-pre-orthoframe-dim, mhb-dim-level-sets and
;;; mhb-dimension-function-exists (mhb-dimension), CH10-B4's mhb-orthoframe-onb and CH10-M2's
;;; mhb-orthoframe-dim (mhb-orthoframe), CH10-HD's hilbert-dim-unique (hilbert-dim), CH10-B1's mhb-fibre-hilbert
;;; and mhb-pts-set (mhb-basics).  All load before this file.  No theorem of library compact-groups.
;;;
;;; NO MEASURE: measurability is with respect to SIGMA(h) alone.

;;; ---------------------------------------------------------------------------------------------
;;; helpers (no proof step); after CH10-B3's md3- helpers

(define dm7-guard-leaf #f)
(define (dm7-open?)                       ; the focus is open and lies below the lane's leaf
  (let ((f (proof-state-focus *ps*)))
    (and (not (sequent-node-grounded? f))
         (or (not dm7-guard-leaf)
             (and (not (sequent-node-grounded? dm7-guard-leaf))
                  (memq f (dk--open-below dm7-guard-leaf))
                  #t)))))
(define (dm7-guarded thunk)
  (lambda () (fluid-let ((dm7-guard-leaf (proof-state-focus *ps*))) (thunk))))
(define (dm7-guarded-x proc)
  (lambda (z) (fluid-let ((dm7-guard-leaf (proof-state-focus *ps*))) (proc z))))
(define (dm7-show! tag)
  (display "\n--- DM7 ") (display tag) (display " GOAL: ") (display (expression->string (dk-goal))) (newline)
  (for-each (lambda (a) (display "      asm: ") (display (expression->string a)) (newline))
            (list-head (dk-asms) (min 50 (length (dk-asms))))))
(define (dm7-done! name)
  (if (not (proof-done? *ps*))
      (begin
        (display ";; dm7: OPEN LEAVES before qed ") (display name) (newline)
        (for-each (lambda (l)
                    (display ";;   GOAL ") (display (expression->string (dk-goal-of l))) (newline)
                    (for-each (lambda (a) (display ";;     | ") (display (expression->string a)) (newline))
                              (list-head (dk-asms-of l) (min 40 (length (dk-asms-of l))))))
                  (dk-open-leaves))))
  (qed name)
  (topic! name 'analysis))
(define (dm7-has-redex? e)
  (cond ((and (pair? e) (pair? (car e)) (eq? (caar e) 'VNB-LAMBDA)) #t)
        ((pair? e) (let loop ((l e)) (and (pair? l) (or (dm7-has-redex? (car l)) (loop (cdr l))))))
        (#t #f)))
(define (dm7-close!)
  (cond ((not (dm7-open?)) #t)
        ((dk-asm? (dk-goal)) (ass))
        ((and (dm7-has-redex? (dk-goal)) (eq? #t (vnb-guard (lambda () (dk-lam-b!) #t)))) (dm7-close!))
        ((dk-head-is? (dk-goal) '==) (qrfl))
        ((and (dk-head-is? (dk-goal) '=) (equal? (cadr (dk-goal)) (caddr (dk-goal)))) (rfl))
        (#t (dm7-show! "close failed")
            (if dm7-guard-leaf
                (begin (display "      lane goal: ") (display (expression->string (dk-goal-of dm7-guard-leaf)))
                       (display (if (sequent-node-grounded? dm7-guard-leaf) " [grounded]" " [open]")) (newline)))
            (error "dm7-close!: cannot close" (expression->string (dk-goal))))))
(define (dm7-ass!) (if (dm7-open?) (dm7-close!)))
(define (dm7-beta-only!)
  (let loop ((n 0))
    (if (and (< n 4) (dm7-open?) (dm7-has-redex? (dk-goal)))
        (begin (vnb-guard (lambda () (dk-lam-b!))) (loop (+ n 1))))))
(define (dm7-finish!)
  (for-each (lambda (l) (if (not (sequent-node-grounded? l)) (begin (dk-focus! l) (dm7-close!))))
            (dk-open-leaves)))
(define (dm7-typer thunk)                 ; a dk-lam-type! typer: an owed (= t t) leaf is closed by rfl
  (dm7-guarded (lambda ()
    (let ((g (dk-goal)))
      (if (and (dk-head-is? g '=) (equal? (cadr g) (caddr g)))
          (rfl)
          (thunk))))))
(define (dm7-iff-fwd! iff)                 ; IFF instance: land the right side (split) from the left
  (ai iff)
  (let ((r (dk-landed-1 (lambda () (detach! (list 'IMPLIES (cadr iff) (caddr iff)))))))
    (if (dk-head-is? r 'AND) (dk-split! r))
    r))
(define (dm7-iff-bwd! iff)                 ; IFF instance: land the left side from the right
  (ai iff)
  (detach! (list 'IMPLIES (caddr iff) (cadr iff))))
(define (dm7-iff-goal! fwd bwd)           ; goal (IFF P Q): drive P => Q by FWD, Q => P by BWD
  (let ((q (caddr (dk-goal))))
    (dk-iff! (lambda (g) (equal? g q)) (dm7-guarded fwd) (dm7-guarded bwd))))
(define (dm7-st vars hyps body) (make-wff (dk-foralls vars (dk-curry hyps body))))
(define (dm7-all v dom body) (list 'FORALL v (list 'IMPLIES (list 'IN v dom) body)))
(define (dm7-and-have! . fs)
  (let ((cj (dk-and fs)))
    (if (not (dk-asm? cj)) (dk-have! cj (lambda () (dk-conj-close! (lambda () (dm7-ass!))))))
    cj))
(define (dm7-var!)                        ; peel one bounded universal; return the variable
  (let ((pl (dk-peel!))) (cadr (find-first (lambda (frm) (dk-head-is? frm 'IN)) pl))))
(define (dm7-vars-of pl dom) (map cadr (filter (lambda (fm) (and (dk-head-is? fm 'IN) (equal? (caddr fm) dom))) pl)))
(define (dm7-app! f a b x)                ; f in FUN(a, b), x in a: land f(x) in b
  (if (not (dk-asm? (list 'IN (list f x) b)))
      (dk-cite! 'fun-apply-type-c f a b x)))
(define (dm7-sep-open! f)                 ; (IN t (SEP x A p)) in context: land t in A and p[x:=t] (consumes f)
  (let* ((l (dk-landed (lambda () (sep-me f))))
         (s (dk-split-all! l)))
    (append (filter (lambda (x) (not (dk-head-is? x 'AND))) l) s)))
(define (dm7-split-landed! f)             ; split a landed conjunction (any nesting); return its atoms
  (if (dk-head-is? f 'AND) (dk-split-all! (list f)) (list f)))

(define dm7-NI '(UNION NN (SINGLETON POS-INF)))           ; the dimensions NN u {POS-INF}
(define (dm7-H hb x) (list (list 'FIBRE hb) x))           ; the fibre H(x)
(define (dm7-ip v a b) (list (list 'IP v) a b))

;;; The existence-and-uniqueness obligation `iota-d' posts for DIM(v)'s description, with a dimension M of
;;; V in context ((IN M NI), (HAS-HILBERT-DIM V M), (IS-HILBERT-SPACE V)):
;;;   (FORSOME b (AND (AND (IN b NI) (HAS-HILBERT-DIM V b)) (FORALL y (IMPLIES (AND ...) (= b y)))))
;;; M is the witness; uniqueness is hilbert-dim-unique.
(define (dm7-exuniq! v m)
  (ew m)
  (let close ()
    (dk-conj-close!
      (lambda ()
        (cond ((dk-head-is? (dk-goal) 'AND) (close))
              ((dk-head-is? (dk-goal) 'FORALL)
               (let ((pl (dk-peel!)))
                 (for-each (lambda (f) (if (and (dk-head-is? f 'AND) (dk-asm? f)) (dk-split! f))) pl)
                 (let ((y (caddr (dk-goal))))
                   (dk-cite! 'hilbert-dim-unique v m y)
                   (dm7-ass!))))
              (#t (dm7-ass!)))))))

;;; Unfold DIM in the goal and run `iota-d' on its description: EXUNIQ! drives the existence-and-uniqueness
;;; leaf, MAIN! the goal with the defining property in context.  Each runs on its own leaf, guarded.
(define (dm7-iota! exuniq! main!)
  (mac 'DIM)
  (let* ((io (let find ((e (dk-goal)))
               (cond ((and (pair? e) (eq? (car e) 'IOTA)) e)
                     ((pair? e) (let loop ((l e)) (and (pair? l) (or (find (car l)) (loop (cdr l))))))
                     (#t #f))))
         (leaves (if io (dk-opened (lambda () (iota-d io))) (error "dm7-iota!: no IOTA in the goal"))))
    (for-each (lambda (l)
                (if (not (sequent-node-grounded? l))
                    (begin
                      (dk-focus! l)
                      (if (dk-head-is? (dk-goal) 'FORSOME)
                          ((dm7-guarded exuniq!))
                          ((dm7-guarded (lambda () (main! io))))))))
              leaves)))

;;; With (IS-MEASURABLE-HILBERT-BUNDLE hb) and x in PTS(hb) in context: land IS-HILBERT-SPACE(H(x)),
;;; its separability, and dim-is-hilbert-dim at H(x): DIM(H(x)) in NI, HAS-HILBERT-DIM(H(x), DIM(H(x))).
(define (dm7-fibre-dim! hb x)
  (let ((v (dm7-H hb x)))
    (if (not (dk-asm? (list 'IS-HILBERT-SPACE v))) (dk-apply! (dk-cite! 'mhb-fibre-hilbert hb) x))
    (if (not (dk-asm? (list 'IN (list 'DIM v) dm7-NI)))
        (begin
          (if (not (dk-asm? (list 'IS-SEPARABLE (list 'IP-METRIC-SPACE v))))
              (dk-apply! (dk-cite! 'mhb-fibre-separable hb) x))
          (dm7-split-landed! (dk-cite! 'dim-is-hilbert-dim v))))
    v))

;;; ---------------------------------------------------------------------------------------------
;;; Part 1.  DIM(v): the typing and the characterisation.

;;; ---- A SEPARABLE HILBERT SPACE v: DIM(v) is in NN u {POS-INF} and is the Hilbert dimension of v ----
(sp (dm7-st '(dm7v_) '((IS-HILBERT-SPACE dm7v_) (IS-SEPARABLE (IP-METRIC-SPACE dm7v_)))
      (list 'AND (list 'IN '(DIM dm7v_) dm7-NI) '(HAS-HILBERT-DIM dm7v_ (DIM dm7v_)))))
(dk-peel!)
(dm7-iota!
  (lambda ()                                ; a dimension exists (separable-hilbert-dim) and is unique
    (let ((m (dk-skolem! (dk-cite! 'separable-hilbert-dim 'dm7v_) #t)))
      (dm7-exuniq! 'dm7v_ m)))
  (lambda (io) (dm7-ass!)))                 ; the defining property IS the goal
(dm7-finish!)
(dm7-done! 'dim-is-hilbert-dim)

;;; ---- A HILBERT SPACE v WITH HILBERT DIMENSION m IN NN u {POS-INF}: DIM(v) = m ----
(sp (dm7-st '(dm7v_ dm7m_) (list '(IS-HILBERT-SPACE dm7v_) (list 'IN 'dm7m_ dm7-NI) '(HAS-HILBERT-DIM dm7v_ dm7m_))
      '(= (DIM dm7v_) dm7m_)))
(dk-peel!)
(dm7-iota!
  (lambda () (dm7-exuniq! 'dm7v_ 'dm7m_))  ; m itself is the witness
  (lambda (io)                              ; DIM(v) has the property; uniqueness gives DIM(v) = m
    (let ((dp (list 'AND (list 'IN io dm7-NI) (list 'HAS-HILBERT-DIM 'dm7v_ io))))
      (if (dk-asm? dp) (dk-split! dp))
      (dk-cite! 'hilbert-dim-unique 'dm7v_ io 'dm7m_)
      (dm7-ass!))))
(dm7-finish!)
(dm7-done! 'dim-of-hilbert-dim)

;;; ---------------------------------------------------------------------------------------------
;;; Part 2.  x |-> dim H(x) on a measurable Hilbert bundle.

(define (dm7-DL hb) (list 'VNB-LAMBDA 'dm7dx_ (list 'PTS hb) (list 'DIM (dm7-H hb 'dm7dx_))))

;;; ---- x |-> DIM(H(x)) IS A DIMENSION FUNCTION (it agrees with the dm of mhb-dimension-function-exists) ----
(sp (dm7-st '(dm7hb_) '((IS-MEASURABLE-HILBERT-BUNDLE dm7hb_))
      (list 'IS-DIMENSION-FUNCTION '(PTS dm7hb_) '(SIGMA dm7hb_) (dm7-DL 'dm7hb_))))
(dk-peel!)
(let* ((hb 'dm7hb_) (o '(PTS dm7hb_)) (a '(SIGMA dm7hb_)) (DL (dm7-DL hb))
       (dm (dk-skolem! (dk-cite! 'mhb-dimension-function-exists hb) #t))
       (HD (dk-pick (lambda (f) (and (dk-head-is? f 'FORALL) (dk-contains? f 'HAS-HILBERT-DIM) (dk-contains? f dm)))
                    "the dimension at every point")))
  (dk-cite! 'mhb-pts-set hb)
  ;; dm : PTS(h) -> NN u {POS-INF}, from its IS-DIMENSION-FUNCTION (read on a lane: the hypothesis survives)
  (if (not (dk-asm? (list 'IN dm (list 'FUN o dm7-NI))))
      (dk-project! (list 'IN dm (list 'FUN o dm7-NI))
                   (lambda () (dm7-iff-fwd! (dk-cite! 'is-dimension-function o a dm)))))
  ;; x |-> DIM(H(x)) : PTS(h) -> NN u {POS-INF}
  (dk-have! (list 'IN DL (list 'FUN o dm7-NI))
    (dm7-guarded (lambda ()
      (dk-lam-type! (dm7-typer (lambda () (let ((x (dm7-var!))) (dm7-fibre-dim! hb x) (dm7-ass!))))
                    (dm7-guarded (lambda () (dm7-ass!)))))))
  ;; the two functions agree: DIM(H(z)) = dm(z) by dim-of-hilbert-dim
  (dk-fun-ext! DL dm o dm7-NI #f #f
    (dm7-guarded-x (lambda (z)
      (let ((v (dm7-H hb z)))
        (dk-apply! (dk-cite! 'mhb-fibre-hilbert hb) z)
        (dm7-app! dm o dm7-NI z)
        (dk-apply! HD z)
        (dm7-beta-only!)
        (dk-cite! 'dim-of-hilbert-dim v (list dm z))
        (dm7-ass!)))))
  (subst (list '= DL dm))
  (dm7-ass!))
(dm7-finish!)
(dm7-done! 'mhb-dim-dimension-function)

;;; ---- COR. 10.7: FOR A PRE-ORTHOFRAME e, DIM(H(x)) = sum_k <e_k(x)|e_k(x)> ----
(define (dm7-esum hb e x)
  (let ((v (dm7-H hb x)))
    (list 'ESUM (list 'VNB-LAMBDA 'dm7dk_ 'NN (dm7-ip v (list (list e 'dm7dk_) x) (list (list e 'dm7dk_) x))))))
(sp (dm7-st '(dm7hb_ dm7e_) '((IS-MEASURABLE-HILBERT-BUNDLE dm7hb_) (IS-PRE-ORTHOFRAME dm7hb_ dm7e_))
      (dm7-all 'dm7x_ '(PTS dm7hb_) (list '= (list 'DIM (dm7-H 'dm7hb_ 'dm7x_)) (dm7-esum 'dm7hb_ 'dm7e_ 'dm7x_)))))
(let* ((pl (dk-peel!)) (hb 'dm7hb_) (e 'dm7e_) (x (car (dm7-vars-of pl '(PTS dm7hb_)))) (v (dm7-H hb x))
       (cj (dk-apply! (dk-cite! 'mhb-pre-orthoframe-dim hb e) x))
       (es (cadr (cadr cj))))
  (dk-split! cj)
  (dk-apply! (dk-cite! 'mhb-fibre-hilbert hb) x)
  (dk-cite! 'dim-of-hilbert-dim v es)
  (dm7-ass!))
(dm7-finish!)
(dm7-done! 'mhb-dim-esum)

;;; ---- PROP. 10.6 WITH THE DIMENSION NAMED: FOR AN ORTHOFRAME e, e_j(x) /= 0 EXACTLY WHEN j < DIM(H(x)) ----
(sp (dm7-st '(dm7hb_ dm7e_) '((IS-MEASURABLE-HILBERT-BUNDLE dm7hb_) (IS-ORTHOFRAME dm7hb_ dm7e_))
      (dm7-all 'dm7x_ '(PTS dm7hb_)
        (dm7-all 'dm7j_ 'NN
          (list 'IFF (list 'NOT (list '= '((dm7e_ dm7j_) dm7x_) (list 'VZERO (dm7-H 'dm7hb_ 'dm7x_))))
                     (list '< 'dm7j_ (list 'DIM (dm7-H 'dm7hb_ 'dm7x_))))))))
(let* ((pl (dk-peel!)) (hb 'dm7hb_) (e 'dm7e_)
       (x (car (dm7-vars-of pl '(PTS dm7hb_)))) (j (car (dm7-vars-of pl 'NN))) (v (dm7-H hb x))
       (n (dk-skolem! (dk-apply! (dk-cite! 'mhb-orthoframe-onb hb e) x) #t)))
  (dk-apply! (dk-cite! 'mhb-fibre-hilbert hb) x)
  ;; n is the Hilbert dimension of H(x), and e_j(x) /= 0 exactly when j < n (mhb-orthoframe-dim)
  (dm7-split-landed! (dk-apply! (dk-cite! 'mhb-orthoframe-dim hb e) x n))
  (let ((IFFS (dk-pick (lambda (f) (and (dk-head-is? f 'FORALL) (dk-contains? f 'IFF) (dk-contains? f n)))
                       "e_j(x) /= 0 iff j < n")))
    (dk-cite! 'dim-of-hilbert-dim v n)
    (subst (list '= (list 'DIM v) n))
    (dk-apply! IFFS j)
    (dm7-ass!)))
(dm7-finish!)
(dm7-done! 'mhb-orthoframe-nonzero-dim)

;;; ---- THE LEVEL SETS { x : DIM(H(x)) = n }, n IN NN u {POS-INF}, ARE MEASURABLE ----
;;; { x : DIM(H(x)) = n } = { x : HAS-HILBERT-DIM(H(x), n) } (dim-is-hilbert-dim one way, dim-of-hilbert-dim
;;; the other), and the second is in SIGMA by CH10-B3's mhb-dim-level-sets.
(sp (dm7-st '(dm7hb_) '((IS-MEASURABLE-HILBERT-BUNDLE dm7hb_))
      (dm7-all 'dm7n_ dm7-NI
        (list 'IN (list 'SEP 'dm7lx_ '(PTS dm7hb_) (list '= (list 'DIM (dm7-H 'dm7hb_ 'dm7lx_)) 'dm7n_)) '(SIGMA dm7hb_)))))
(let* ((pl (dk-peel!)) (hb 'dm7hb_) (o '(PTS dm7hb_)) (n (car (dm7-vars-of pl dm7-NI)))
       (LV (dk-apply! (dk-cite! 'mhb-dim-level-sets hb) n))
       (HSET (cadr LV))
       (DSET (list 'SEP 'dm7lx_ o (list '= (list 'DIM (dm7-H hb 'dm7lx_)) n))))
  (dk-cite! 'mhb-pts-set hb)
  (dk-have! (list 'IN DSET 'SET) (dm7-guarded (lambda () (sep-set) (dm7-ass!))))
  (dk-have! (list 'IN HSET 'SET) (dm7-guarded (lambda () (sep-set) (dm7-ass!))))
  (dm7-and-have! (list 'IN DSET 'SET) (list 'IN HSET 'SET))
  (let ((ext (dk-cite! 'extensionality DSET HSET)))
    (dk-have! (caddr ext)
      (dm7-guarded (lambda ()
        (let* ((x (begin (di) (cadr (cadr (dk-goal))))) (v (dm7-H hb x)))
          (dm7-iff-goal!
            (lambda ()                          ; DIM(H(x)) = n  =>  HAS-HILBERT-DIM(H(x), n)
              (let* ((l (dm7-sep-open! (list 'IN x DSET)))
                     (eqh (find-first (lambda (fm) (dk-head-is? fm '=)) l)))
                (dm7-fibre-dim! hb x)
                (dk-rewrite-h! (list 'HAS-HILBERT-DIM v (list 'DIM v)) (list 'DIM v) n)
                (in-sep! (lambda () (dm7-ass!)))))
            (lambda ()                          ; HAS-HILBERT-DIM(H(x), n)  =>  DIM(H(x)) = n
              (dm7-sep-open! (list 'IN x HSET))
              (dk-apply! (dk-cite! 'mhb-fibre-hilbert hb) x)
              (dk-cite! 'dim-of-hilbert-dim v n)
              (in-sep! (lambda () (dm7-ass!)))))))))
    (dm7-iff-bwd! ext)
    (subst (list '= DSET HSET))
    (dm7-ass!)))
(dm7-finish!)
(dm7-done! 'mhb-dim-level-measurable)
