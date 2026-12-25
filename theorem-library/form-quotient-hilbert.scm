;;; form-quotient-hilbert.scm -- THE QUOTIENT OF A COMPLEX MODULE BY THE NULL SPACE OF A POSITIVE SEMI-DEFINITE
;;; FORM IS A HILBERT SPACE WHEN THE FORM IS COMPLETE.  Agent CH10-D1B, 2026-12-23 (design block 9 of
;;; scratchpad/ch10-e/e1/DESIGN-10-2.md, Q4 adopted).  Destination: theorem-library/form-quotient-hilbert.scm.
;;; Library: operator-algebras.  Helper prefix dqb-.  Nothing is asserted.
;;;
;;;   form-quotient-is-hilbert   md a module over CC (IS-MODULE md, SCAL md the ring view of CC), fq a positive
;;;                              semi-definite hermitian form on md, and every fq-Cauchy sequence of vectors has an
;;;                              fq-limit in VEC md  =>  IS-HILBERT-SPACE(FORM-QUOTIENT(md, fq)).
;;;
;;; "fq-Cauchy" and "fq-limit" are read with the seminorm p(x) = SQRT(fq(x, x)) of the form, in the shape in which
;;; seminorm-quotient-is-banach (nsq.scm), the Banach twin, states its hypothesis: for every eps > 0 there is n with
;;; p(s_a - s_b) <= eps for a, b >= n; and there is l in VEC md with p(s_a - l) <= eps for a >= n.
;;;
;;; The proof is the Banach twin's, read through the inner product: the metric of IP-METRIC-SPACE(FORM-QUOTIENT) is
;;; the norm metric of IP-NORMED-AG (ip-metric-space-unfold), so nag-complete-of-norm-cauchy applies; a Cauchy
;;; sequence of classes has a sequence of representatives (quotient-seq-reps); the distance of two classes is
;;; ||[a] - [b]|| = SQRT(FORM-QIP([a - b], [a - b])) = SQRT(fq(a - b, a - b)) (form-quotient-vadd / -vneg / -ip,
;;; qmod-vadd-computes, qmod-vneg-computes, form-qip-computes), so the representatives are fq-Cauchy, and the
;;; class of their fq-limit is the limit.
;;;
;;; LOAD WINDOW: after theorem-library/ipf-quotient (form-quotient-is-cips, form-qip-computes, form-null-submodule),
;;; theorem-library/hilbert-completion (form-quotient-vadd / -vneg / -vec / -ip), theorem-library/nsq
;;; (quotient-seq-reps), theorem-library/basw3-nag (nag-complete-of-norm-cauchy), the hilbert-space read-offs
;;; (ip-normed-ag-*, ip-metric-space-unfold, ip-norm-unfold).  Binders in the statement: dqbs_ dqba_ dqbb_ dqbl_.

(define (dqb-qed! name)
  (if (not (proof-done? *ps*))
      (for-each (lambda (l)
                  (display ";; DQB OPEN ") (display (expression->string (dk-goal-of l))) (newline)
                  (for-each (lambda (a) (display ";; DQB    asm: ") (display (expression->string a)) (newline))
                            (list-head (dk-asms-of l) (min 40 (length (dk-asms-of l))))))
                (dk-open-leaves)))
  (qed name) (topic! name 'analysis))
(define (dqb-done?) (sequent-node-grounded? (proof-state-focus *ps*)))
(define (dqb-and! a b)
  (let ((f (list 'AND a b)))
    (if (not (dk-asm? f)) (dk-have! f (lambda () (dk-conj-close! dk-ass!))))
    f))

(define dqb-R '(NORMED-FIELD-AS-COMMUTATIVE-RING CC-NORMED-FIELD))
(define dqb-FQ '(FORM-QUOTIENT md fq))
(define dqb-N '(FORM-NULL md fq))
(define dqb-QM (list 'QUOTIENT-MODULE 'md dqb-N))
(define dqb-S (list 'QMOD-SETOID 'md dqb-N))
(define dqb-NAG (list 'IP-NORMED-AG dqb-FQ))
(define (dqb-cls x) (list 'CLASS dqb-S x))
(define (dqb-D a b) (list '(VADD md) a (list '(VNEG md) b)))
(define (dqb-p x) (list 'SQRT (list 'fq x x)))

;;; the hypothesis: fq-Cauchy sequences of vectors have fq-limits (the shape of nsq-cauchy-hyp, p = SQRT(fq(x, x)))
(define dqb-cauchy-hyp
  (list 'FORALL 'dqbs_ (list 'IMPLIES '(IN dqbs_ (FUN NN (VEC md)))
    (list 'IMPLIES
      (list 'FORALL 'eps (list 'IMPLIES '(POS-RR eps) (list 'FORSOME 'n (list 'AND '(IN n NN)
        (list 'FORALL 'dqba_ (list 'IMPLIES '(IN dqba_ NN) (list 'FORALL 'dqbb_ (list 'IMPLIES '(IN dqbb_ NN)
          (list 'IMPLIES '(AND (<= n dqba_) (<= n dqbb_))
            (list '<= (dqb-p (dqb-D '(dqbs_ dqba_) '(dqbs_ dqbb_))) 'eps))))))))))
      (list 'FORSOME 'dqbl_ (list 'AND '(IN dqbl_ (VEC md))
        (list 'FORALL 'eps (list 'IMPLIES '(POS-RR eps) (list 'FORSOME 'n (list 'AND '(IN n NN)
          (list 'FORALL 'dqba_ (list 'IMPLIES '(IN dqba_ NN) (list 'IMPLIES '(<= n dqba_)
            (list '<= (dqb-p (dqb-D '(dqbs_ dqba_) 'dqbl_)) 'eps))))))))))))))

;;; the norm expression ||[a] - [b]|| of the normed group of the quotient
(define (dqb-nag-dist u v)
  (list (list 'NRM dqb-NAG) (list (list 'OPR dqb-NAG) u (list (list 'INV dqb-NAG) v))))

;;; the standing read-offs, landed in the main context so that every lane sees them
(define (dqb-setup!)
  (dk-cite! 'form-quotient-is-cips 'md 'fq)
  (dk-cite! 'ip-normed-ag-is-normed-ag dqb-FQ)
  (dk-cite! 'ip-normed-ag-carrier dqb-FQ)
  (dk-cite! 'ip-normed-ag-opr dqb-FQ)
  (dk-cite! 'ip-normed-ag-inv dqb-FQ)
  (dk-cite! 'form-null-submodule 'md 'fq)
  (dk-cite! 'qmod-setoid-is-setoid 'md dqb-N)
  (dk-cite! 'qmod-setoid-pts 'md dqb-N)
  (dk-cite! 'qmod-ro-vec 'md dqb-N)
  (dk-cite! 'form-quotient-vec 'md 'fq)
  (dk-cite! 'form-quotient-vadd 'md 'fq)
  (dk-cite! 'form-quotient-vneg 'md 'fq)
  (dk-cite! 'form-quotient-ip 'md 'fq))

;;; a, b in VEC md:  ||[a] - [b]|| == SQRT(fq(a - b, a - b))  (quasi-equality: closed by qrfl, used by subst)
(define (dqb-nag-dist! a b)
  (let ((e (list '== (dqb-nag-dist (dqb-cls a) (dqb-cls b)) (dqb-p (dqb-D a b)))))
    (if (not (dk-asm? e))
        (dk-have! e
          (lambda ()
            (let* ((nb (list '(VNEG md) b))
                   (d (dqb-D a b))
                   (cd (dqb-cls d)))
              (dk-cite! 'module-vneg-type 'md b)
              (dk-cite! 'module-vadd-type 'md a nb)
              (subst (list '== (list 'OPR dqb-NAG) (list 'VADD dqb-FQ)))
              (subst (list '== (list 'INV dqb-NAG) (list 'VNEG dqb-FQ)))
              (subst (list '== (list 'VADD dqb-FQ) (list 'VADD dqb-QM)))
              (subst (list '== (list 'VNEG dqb-FQ) (list 'VNEG dqb-QM)))
              (subst (dk-cite! 'qmod-vneg-computes 'md dqb-N b))
              (subst (dk-cite! 'qmod-vadd-computes 'md dqb-N a nb))
              ;; [d] in VEC(FQ)
              (dk-have! (list 'IN d (list 'PTS dqb-S)) (lambda () (subst (list '== (list 'PTS dqb-S) '(VEC md))) (dk-ass!)))
              (dk-cite! 'class-in-quotient dqb-S d)
              (dk-have! (list 'IN cd (list 'VEC dqb-FQ))
                (lambda ()
                  (subst (list '== (list 'VEC dqb-FQ) (list 'VEC dqb-QM)))
                  (subst (list '== (list 'VEC dqb-QM) (list 'QUOTIENT dqb-S)))
                  (dk-ass!)))
              (subst (dk-cite! 'ip-normed-ag-norm-value dqb-FQ cd))
              (subst (dk-cite! 'ip-norm-unfold dqb-FQ cd))
              (subst (list '== (list 'IP dqb-FQ) '(FORM-QIP md fq)))
              (subst (dk-cite! 'form-qip-computes 'md 'fq d d))
              (if (not (dqb-done?)) (qrfl))))))
    e))

(define dqb-ant
  (list 'FORALL 'dqbf_ (list 'IMPLIES (list 'IN 'dqbf_ (list 'FUN 'NN (list 'CARR dqb-NAG)))
    (list 'IMPLIES
      (list 'FORALL 'eps (list 'IMPLIES '(POS-RR eps) (list 'FORSOME 'n (list 'AND '(IN n NN)
        (list 'FORALL 'dqba_ (list 'IMPLIES '(IN dqba_ NN) (list 'FORALL 'dqbb_ (list 'IMPLIES '(IN dqbb_ NN)
          (list 'IMPLIES '(AND (<= n dqba_) (<= n dqbb_)) (list '<= (dqb-nag-dist '(dqbf_ dqba_) '(dqbf_ dqbb_)) 'eps))))))))))
      (list 'FORSOME 'dqbl_ (list 'AND (list 'IN 'dqbl_ (list 'CARR dqb-NAG))
        (list 'FORALL 'eps (list 'IMPLIES '(POS-RR eps) (list 'FORSOME 'n (list 'AND '(IN n NN)
          (list 'FORALL 'dqba_ (list 'IMPLIES '(IN dqba_ NN) (list 'IMPLIES '(<= n dqba_)
            (list '<= (dqb-nag-dist '(dqbf_ dqba_) 'dqbl_) 'eps))))))))))))))

(sp (make-wff (list 'FORALL 'md (list 'FORALL 'fq
  (list 'IMPLIES '(IS-MODULE md) (list 'IMPLIES (list '= '(SCAL md) dqb-R) (list 'IMPLIES '(IS-PSD-FORM md fq)
    (list 'IMPLIES dqb-cauchy-hyp (list 'IS-HILBERT-SPACE dqb-FQ)))))))))
(dk-peel!)
(dqb-setup!)
(fact 'nag-complete-of-norm-cauchy dqb-NAG)
(dk-have! dqb-ant
  (lambda ()
    (di) (di)
    (let ((cq (list 'QUOTIENT dqb-S)))
      (dk-rewrite-h! (list 'IN 'dqbf_ (list 'FUN 'NN (list 'CARR dqb-NAG))) (list 'CARR dqb-NAG) (list 'VEC dqb-FQ))
      (dk-rewrite-h! (list 'IN 'dqbf_ (list 'FUN 'NN (list 'VEC dqb-FQ))) (list 'VEC dqb-FQ) (list 'VEC dqb-QM))
      (dk-rewrite-h! (list 'IN 'dqbf_ (list 'FUN 'NN (list 'VEC dqb-QM))) (list 'VEC dqb-QM) cq)
      (let* ((ex (dk-cite! 'quotient-seq-reps dqb-S 'dqbf_))
             (rf (dk-skolem! ex)))
        (dk-split-all!)
        (dk-rewrite-h! (list 'IN rf (list 'FUN 'NN (list 'PTS dqb-S))) (list 'PTS dqb-S) '(VEC md))
        (let ((reps (list 'FORALL 'p_ (list 'IMPLIES '(IN p_ NN) (list '= '(dqbf_ p_) (dqb-cls (list rf 'p_)))))))
          ;; the representatives are fq-Cauchy
          (dk-have! (list 'FORALL 'eps (list 'IMPLIES '(POS-RR eps) (list 'FORSOME 'n (list 'AND '(IN n NN)
                      (list 'FORALL 'dqba_ (list 'IMPLIES '(IN dqba_ NN) (list 'FORALL 'dqbb_ (list 'IMPLIES '(IN dqbb_ NN)
                        (list 'IMPLIES '(AND (<= n dqba_) (<= n dqbb_))
                          (list '<= (dqb-p (dqb-D (list rf 'dqba_) (list rf 'dqbb_))) 'eps))))))))))
            (lambda ()
              (let* ((lk (dk-peel!))
                     (ev (cadr (find-first (lambda (f) (and (pair? f) (memq (car f) '(POS-RR pos-rr)))) lk)))
                     (cauchy (dk-pick (lambda (a) (and (dk-head-is? a 'FORALL) (dk-contains? a '(POS-RR eps))
                                                       (dk-contains? a '(dqbf_ dqbb_))))
                                      "the norm-Cauchy hypothesis"))
                     (ex2 (dk-apply! cauchy ev))
                     (n0 (dk-skolem! ex2)))
                (dk-split-all!)
                (ew n0)
                (dk-conj-close!
                  (lambda ()
                    (if (dk-asm? (dk-goal)) (ass)
                        (let* ((lk2 (dk-peel!))
                               (ab (map cadr (filter (lambda (f) (and (pair? f) (memq (car f) '(IN in)) (memq (caddr f) '(NN nn)))) lk2)))
                               (a (car ab)) (b (cadr ab)))
                          (dk-apply! (dk-pick (lambda (h) (and (dk-head-is? h 'FORALL) (dk-contains? h '(dqbf_ dqbb_))
                                                               (not (dk-contains? h '(POS-RR eps)))))
                                              "the Cauchy instance")
                                     a b)
                          (dqb-and! (list '<= n0 a) (list '<= n0 b))
                          (fact 'fun-apply-type-c rf 'NN '(VEC md) a)
                          (fact 'fun-apply-type-c rf 'NN '(VEC md) b)
                          (dk-apply! (dk-ctx-form reps) a)
                          (dk-apply! (dk-ctx-form reps) b)
                          (let ((ineq (list '<= (dqb-nag-dist (list 'dqbf_ a) (list 'dqbf_ b)) ev)))
                            (if (not (dk-asm? ineq)) (detach! (list 'IMPLIES (list 'AND (list '<= n0 a) (list '<= n0 b)) ineq)))
                            (dk-rewrite-h! ineq (list 'dqbf_ a) (dqb-cls (list rf a)))
                            (dk-rewrite-h! (list '<= (dqb-nag-dist (dqb-cls (list rf a)) (list 'dqbf_ b)) ev)
                                           (list 'dqbf_ b) (dqb-cls (list rf b)))
                            (dqb-nag-dist! (list rf a) (list rf b))
                            (subst (list '= (dqb-p (dqb-D (list rf a) (list rf b)))
                                            (dqb-nag-dist (dqb-cls (list rf a)) (dqb-cls (list rf b)))))
                            (dk-ass!)))))))))
          ;; the class of their fq-limit is the limit
          (let* ((lim (dk-apply! (dk-ctx-form dqb-cauchy-hyp) rf))
                 (x (dk-skolem! lim))
                 (cx (dqb-cls x)))
            (dk-split-all!)
            (ew cx)
            (dk-conj-close!
              (lambda ()
                (let ((g (dk-goal)))
                  (cond
                    ((dk-head-is? g 'IN)
                     (subst (list '== (list 'CARR dqb-NAG) (list 'VEC dqb-FQ)))
                     (subst (list '== (list 'VEC dqb-FQ) (list 'VEC dqb-QM)))
                     (subst (list '== (list 'VEC dqb-QM) cq))
                     (dk-have! (list 'IN x (list 'PTS dqb-S)) (lambda () (subst (list '== (list 'PTS dqb-S) '(VEC md))) (dk-ass!)))
                     (dk-cite! 'class-in-quotient dqb-S x)
                     (if (not (dqb-done?)) (dk-ass!)))
                    (#t
                     (let* ((lk (dk-peel!))
                            (ev (cadr (find-first (lambda (f) (and (pair? f) (memq (car f) '(POS-RR pos-rr)))) lk)))
                            (lh (dk-pick (lambda (h) (and (dk-head-is? h 'FORALL) (dk-contains? h '(POS-RR eps)) (dk-contains? h x)
                                                          (not (dk-contains? h 'dqbb_))))
                                         "the limit"))
                            (ex2 (dk-apply! lh ev))
                            (n1 (dk-skolem! ex2)))
                       (dk-split-all!)
                       (ew n1)
                       (dk-conj-close!
                         (lambda ()
                           (if (dk-asm? (dk-goal)) (ass)
                               (let* ((lk2 (dk-peel!))
                                      (a (cadr (find-first (lambda (f) (and (pair? f) (memq (car f) '(IN in)) (memq (caddr f) '(NN nn)))) lk2))))
                                 (dk-apply! (dk-pick (lambda (h) (and (dk-head-is? h 'FORALL) (dk-contains? h x) (dk-contains? h ev)
                                                                      (not (dk-contains? h '(POS-RR eps)))))
                                                     "the limit instance")
                                            a)
                                 (let ((ineq (list '<= (dqb-p (dqb-D (list rf a) x)) ev)))
                                   (if (not (dk-asm? ineq)) (detach! (list 'IMPLIES (list '<= n1 a) ineq))))
                                 (fact 'fun-apply-type-c rf 'NN '(VEC md) a)
                                 (dk-apply! (dk-ctx-form reps) a)
                                 (subst (list '= (list 'dqbf_ a) (dqb-cls (list rf a))))
                                 (dqb-nag-dist! (list rf a) x)
                                 (subst (list '= (dqb-nag-dist (dqb-cls (list rf a)) (dqb-cls x)) (dqb-p (dqb-D (list rf a) x))))
                                 (dk-ass!)))))))))))))))))
(detach! (list 'IMPLIES dqb-ant (list 'IS-COMPLETE (list 'NAG-METRIC-SPACE dqb-NAG))))
(mac 'IS-HILBERT-SPACE)
(subst (dk-cite! 'ip-metric-space-unfold dqb-FQ))
(dk-conj-close! (lambda () (dk-ass!)))
(dqb-qed! 'form-quotient-is-hilbert)
