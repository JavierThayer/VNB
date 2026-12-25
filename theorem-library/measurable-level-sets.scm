;;; measurable-level-sets.scm -- THE LEVEL SETS OF A [0, +inf]-VALUED MEASURABLE FUNCTION AT m IN
;;; NN u {POS-INF}: for IS-MEASURABLE-FN(o, A, u), every { x in o : u(x) = m } is in A (a real level set
;;; for m in NN; the complement of the finite part for m = POS-INF).  No measure.
;;; Library: measure.  Helper prefix dm7l-.
;;;
;;; MOVED 2026-12-22 (agent CH10-W3D; the user approved the move of general lemmas out of chapter 10 on
;;; 12-22) from theorem-library/mhb-dimension.scm, where agent CH10-B3 proved it as md3-meas-level-ni.
;;; The statement and the proof are B3's, unchanged; only the theorem name and the helper prefix
;;; (md3- -> dm7l-) changed.  The statement's binders keep their md3 names.
;;;
;;;   measurable-fn-level-set-nn-inf   (was md3-meas-level-ni)

;;; ---------------------------------------------------------------------------------------------
;;; helpers (no proof step)

(define dm7l-guard-leaf #f)
(define (dm7l-open?)                       ; the focus is open and lies below the lane's leaf
  (let ((f (proof-state-focus *ps*)))
    (and (not (sequent-node-grounded? f))
         (or (not dm7l-guard-leaf)
             (and (not (sequent-node-grounded? dm7l-guard-leaf))
                  (memq f (dk--open-below dm7l-guard-leaf))
                  #t)))))
(define (dm7l-guarded thunk)
  (lambda () (fluid-let ((dm7l-guard-leaf (proof-state-focus *ps*))) (thunk))))
(define (dm7l-show! tag)
  (display "\n--- DM7L ") (display tag) (display " GOAL: ") (display (expression->string (dk-goal))) (newline)
  (for-each (lambda (a) (display "      asm: ") (display (expression->string a)) (newline))
            (list-head (dk-asms) (min 50 (length (dk-asms))))))
(define (dm7l-done! name)
  (if (not (proof-done? *ps*))
      (begin
        (display ";; dm7l: OPEN LEAVES before qed ") (display name) (newline)
        (for-each (lambda (l)
                    (display ";;   GOAL ") (display (expression->string (dk-goal-of l))) (newline)
                    (for-each (lambda (a) (display ";;     | ") (display (expression->string a)) (newline))
                              (list-head (dk-asms-of l) (min 40 (length (dk-asms-of l))))))
                  (dk-open-leaves))))
  (qed name)
  (topic! name 'analysis))
(define (dm7l-has-redex? e)
  (cond ((and (pair? e) (pair? (car e)) (eq? (caar e) 'VNB-LAMBDA)) #t)
        ((pair? e) (let loop ((l e)) (and (pair? l) (or (dm7l-has-redex? (car l)) (loop (cdr l))))))
        (#t #f)))
(define (dm7l-close!)
  (cond ((not (dm7l-open?)) #t)
        ((dk-asm? (dk-goal)) (ass))
        ((and (dm7l-has-redex? (dk-goal)) (eq? #t (vnb-guard (lambda () (dk-lam-b!) #t)))) (dm7l-close!))
        ((dk-head-is? (dk-goal) '==) (qrfl))
        ((and (dk-head-is? (dk-goal) '=) (equal? (cadr (dk-goal)) (caddr (dk-goal)))) (rfl))
        (#t (dm7l-show! "close failed")
            (if dm7l-guard-leaf
                (begin (display "      lane goal: ") (display (expression->string (dk-goal-of dm7l-guard-leaf)))
                       (display (if (sequent-node-grounded? dm7l-guard-leaf) " [grounded]" " [open]")) (newline)))
            (error "dm7l-close!: cannot close" (expression->string (dk-goal))))))
(define (dm7l-ass!) (if (dm7l-open?) (dm7l-close!)))
(define (dm7l-finish!)
  (for-each (lambda (l) (if (not (sequent-node-grounded? l)) (begin (dk-focus! l) (dm7l-close!))))
            (dk-open-leaves)))
(define (dm7l-iff-fwd! iff)                 ; IFF instance: land the right side (split) from the left
  (ai iff)
  (let ((r (dk-landed-1 (lambda () (detach! (list 'IMPLIES (cadr iff) (caddr iff)))))))
    (if (dk-head-is? r 'AND) (dk-split! r))
    r))
(define (dm7l-iff-bwd! iff)                 ; IFF instance: land the left side from the right
  (ai iff)
  (detach! (list 'IMPLIES (caddr iff) (cadr iff))))
(define (dm7l-st vars hyps body) (make-wff (dk-foralls vars (dk-curry hyps body))))
(define (dm7l-all v dom body) (list 'FORALL v (list 'IMPLIES (list 'IN v dom) body)))
(define (dm7l-and-have! . fs)
  (let ((cj (dk-and fs)))
    (if (not (dk-asm? cj)) (dk-have! cj (lambda () (dk-conj-close! (lambda () (dm7l-ass!))))))
    cj))
(define (dm7l-vars-of pl dom) (map cadr (filter (lambda (fm) (and (dk-head-is? fm 'IN) (equal? (caddr fm) dom))) pl)))
(define (dm7l-app! f a b x)                ; f in FUN(a, b), x in a: land f(x) in b
  (if (not (dk-asm? (list 'IN (list f x) b)))
      (dk-cite! 'fun-apply-type-c f a b x)))
(define (dm7l-contra! p)                   ; P and NOT P in context: close the focus leaf
  (let ((home (proof-state-focus *ps*)))
    (keep p (list 'NOT p))
    (if (not (sequent-node-grounded? home)) (prop))))
(define (dm7l-sep-open! f)                 ; (IN t (SEP x A p)) in context: land t in A and p[x:=t] (consumes f)
  (let* ((l (dk-landed (lambda () (sep-me f))))
         (s (dk-split-all! l)))
    (append (filter (lambda (x) (not (dk-head-is? x 'AND))) l) s)))
(define dm7l-ni '(UNION NN (SINGLETON POS-INF)))              ; the dimensions NN u {POS-INF}
(define (dm7l-iff-goal! fwd bwd)           ; goal (IFF P Q): drive P => Q by FWD, Q => P by BWD
  (let ((q (caddr (dk-goal))))
    (dk-iff! (lambda (g) (equal? g q)) (dm7l-guarded fwd) (dm7l-guarded bwd))))

;;; ---- the level sets { x : u(x) = m }, m in NN u {POS-INF}, of a measurable u are measurable ----
(sp (dm7l-st '(md3o_ md3a_ md3u_) '((IS-MEASURABLE-FN md3o_ md3a_ md3u_))
      (dm7l-all 'md3m_ dm7l-ni '(IN (SEP md3lx_ md3o_ (= (md3u_ md3lx_) md3m_)) md3a_))))
(let* ((pl (dk-peel!)) (o 'md3o_) (a 'md3a_) (u 'md3u_)
       (m (car (dm7l-vars-of pl dm7l-ni))))
  (dm7l-iff-fwd! (dk-cite! 'is-measurable-fn o a u))
  (dk-cite! 'sigma-algebra-ambient-set o a)
  (let ((LS (dk-cite! 'measurable-fn-level-set o a u)))
    (dk-or-each! (dm7l-iff-fwd! (dk-cite! 'union-membership 'NN '(SINGLETON POS-INF) m))
      (lambda (dsj)
        (if (equal? (caddr dsj) 'NN)
            (begin                            ; m in NN: a real level set
              (dk-cite! 'nn-in-rr m)
              (dk-apply! LS m)
              (dm7l-ass!))
            (begin                            ; m = POS-INF: the complement of the finite part
              (dm7l-iff-fwd! (dk-cite! 'singleton-membership 'POS-INF m))
              (subst (list '= m 'POS-INF))
              (let* ((fp (cadr (dk-cite! 'measurable-fn-finite-part o a u)))
                     (CP (cadr (dk-cite! 'sigma-algebra-complement-closed o a fp)))
                     (SI (list 'SEP 'md3lx_ o (list '= (list u 'md3lx_) 'POS-INF))))
                (dk-have! (list 'IN SI 'SET) (dm7l-guarded (lambda () (sep-set) (dm7l-ass!))))
                (dk-cite! 'membership-implies-sethood CP a)
                (dm7l-and-have! (list 'IN SI 'SET) (list 'IN CP 'SET))
                (let ((ext (dk-cite! 'extensionality SI CP)))
                  (dk-have! (caddr ext)
                    (dm7l-guarded (lambda ()
                      (let ((x (begin (di) (cadr (cadr (dk-goal))))))
                        (dm7l-iff-goal!
                          (lambda ()                  ; x in SI => x in CP
                            (dm7l-sep-open! (list 'IN x SI))
                            (dk-have! (list 'NOT (list 'IN x fp))
                              (dm7l-guarded (lambda ()
                                (di)
                                (dm7l-sep-open! (list 'IN x fp))
                                (dk-cite! 'pos-inf-not-in-rr)
                                (dm7l-contra! (dk-rewrite-h! (list 'IN (list u x) 'RR) (list u x) 'POS-INF)))))
                            (dm7l-and-have! (list 'IN x o) (list 'NOT (list 'IN x fp)))
                            (dm7l-iff-bwd! (dk-cite! 'complement-in-membership o fp x))
                            (dm7l-ass!))
                          (lambda ()                  ; x in CP => x in SI
                            (dm7l-iff-fwd! (dk-cite! 'complement-in-membership o fp x))
                            (dm7l-app! u o 'RR-POS-STAR x)
                            (in-sep!
                              (lambda ()
                                (use-em (list '= (list u x) 'POS-INF)
                                  (dm7l-guarded (lambda () (dm7l-ass!)))
                                  (dm7l-guarded (lambda ()
                                    (dk-cite! 'rps-real-of-not-pos-inf (list u x))
                                    (dk-have! (list 'IN x fp) (dm7l-guarded (lambda () (in-sep! (lambda () (dm7l-ass!))))))
                                    (dm7l-contra! (list 'IN x fp)))))))))))))
                  (dm7l-iff-bwd! ext)
                  (subst (list '= SI CP))
                  (dm7l-ass!)))))))))
(dm7l-finish!)
(dm7l-done! 'measurable-fn-level-set-nn-inf)
