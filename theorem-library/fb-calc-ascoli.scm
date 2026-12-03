;;; fb-calc-ascoli.scm -- calculus.pdf Lemma 3.36 as the notes state it: convergence on a
;;; dense SUBSET D, not on a dense sequence.  FB-CALC, 2026-12-01.  Helper prefix fba-.
;;;
;;;   equicont-dense-subset-ptwise-limit       t complete, fam equicontinuous from s to t, D dense
;;;     in s, fam(k)(x) convergent for every x in D  ==>  fam(k)(x) convergent for every x
;;;   equicont-dense-subset-limit-continuous   (Lemma 3.36)  ... ==> some f with fam -> f pointwise
;;;     and f continuous from s to t
;;;
;;; The argument is equicont-dense-ptwise-limit's (isom-dense.scm), carried on D directly: the
;;; point of the dense sequence near x is replaced by a point of D near x
;;; (dense-meets-every-ball).  The notes assume X compact; the proof does not use it, and the
;;; statement is made without it.
;;;
;;; WINDOW.  Citations: is-dense (structure-library/calc3-vocab, load ~4065),
;;; dense-meets-every-ball (theorem-library/calc3-extension, ~4187), is-complete,
;;; is-equicontinuous, converges, converges-to, is-cauchy-seq, metric laws,
;;; ptwise-limit-function (isom-dense), equicont-ptwise-limit-continuous (isom2-dense).
;;; lo = after calc3-extension; hi = none.  Library: analysis.

(define (fba-head g) (and (pair? g) (car g)))
(define (fba-iff-rhs! iff)
  (let ((rhs (caddr iff)))
    (dk-have! rhs (lambda () (prop)))
    (if (eq? (fba-head rhs) 'AND) (dk-split-all! (list rhs)))
    rhs))
(define (fba-dt a b) (list '(DIST t) a b))

(sp (make-wff '(FORALL s (FORALL t (FORALL fam (FORALL dd
     (IMPLIES (IS-COMPLETE t)
       (IMPLIES (IS-EQUICONTINUOUS s t fam)
         (IMPLIES (IS-DENSE s dd)
           (IMPLIES (FORALL m (IMPLIES (IN m dd)
                      (FORSOME y (AND (IN y (PTS t))
                        (CONVERGES-TO t (VNB-LAMBDA k NN ((fam k) m)) y)))))
             (FORALL x (IMPLIES (IN x (PTS s))
               (FORSOME y (AND (IN y (PTS t))
                 (CONVERGES-TO t (VNB-LAMBDA k NN ((fam k) x)) y)))))))))))))))
(dk-peel!)
(define fba-x (cadr (car (filter (lambda (f) (and (eq? (fba-head f) 'IN) (equal? (caddr f) '(PTS s))))
                                 (dk-asms)))))
(fba-iff-rhs! (dk-cite! 'is-complete 't))
(fba-iff-rhs! (dk-cite! 'is-equicontinuous 's 't 'fam))
(dk-project! '(SUBSET dd (PTS s)) (lambda () (fba-iff-rhs! (dk-cite! 'is-dense 's 'dd))))
(dk-cite! 'dense-meets-every-ball 's 'dd)
(define fba-cpl (dk-pick (lambda (h) (and (eq? (fba-head h) 'FORALL) (dk-contains? h 'IS-CAUCHY-SEQ))) "completeness"))
(define fba-eq (dk-pick (lambda (h) (and (eq? (fba-head h) 'FORALL) (dk-contains? h 'del))) "equicontinuity"))
(define fba-dn (dk-pick (lambda (h) (and (eq? (fba-head h) 'FORALL) (dk-contains? h 'dd)
                                         (dk-contains? h 'POS-RR) (not (dk-contains? h 'fam))))
                        "density"))
(define fba-H (dk-pick (lambda (h) (and (eq? (fba-head h) 'FORALL) (dk-contains? h 'CONVERGES-TO))) "the hypothesis"))
(define fba-Fx (list 'VNB-LAMBDA 'ick_ 'NN (list '(fam ick_) fba-x)))
(define (fba-fk! k)
  (let ((fk (list 'fam k)))
    (if (not (dk-asm? (list 'IN fk '(FUN (PTS s) (PTS t)))))
        (fact 'fun-apply-type-c 'fam 'NN '(FUN (PTS s) (PTS t)) k))
    fk))
(define (fba-pt! f x)
  (if (not (dk-asm? (list 'IN (list f x) '(PTS t))))
      (fact 'fun-apply-type-c f '(PTS s) '(PTS t) x))
  (list f x))
(define (fba-real! a b)
  (let ((r (list 'IN (fba-dt a b) 'RR)))
    (if (not (dk-asm? r)) (fact 'metric-dist-real 't a b))
    r))
(dk-have! (list 'IS-CAUCHY-SEQ 't fba-Fx)
  (lambda ()
    (mac 'is-cauchy-seq)
    (dk-conj-close!
     (lambda ()
       (let ((g (dk-goal)))
         (cond
          ((and (eq? (fba-head g) 'IN) (dk-contains? g 'VNB-LAMBDA))
           (for-each
            (lambda (kn)
              (if (not (sequent-node-grounded? kn))
                  (begin
                    (dk-focus! kn)
                    (if (and (eq? (fba-head (dk-goal)) 'IN) (eq? (caddr (dk-goal)) 'SET))
                        (dk-close-if! (lambda () (fact 'nn-is-set)) ass)
                        (let* ((k (dk-di-var!)) (fk (fba-fk! k)))
                          (dk-close-if! (lambda () (fact 'fun-apply-type-c fk '(PTS s) '(PTS t) fba-x)) ass))))))
            (dk-opened (lambda () (lam-t)))))
          ((eq? (fba-head g) 'FORALL)
           (let* ((pe (dk-peel!))
                  (eps (cadr (car (filter (lambda (f) (eq? (fba-head f) 'POS-RR)) pe))))
                  (h1 (dk-halve! eps))
                  (c (dk-halve! h1))
                  (del (dk-skolem! (dk-apply! fba-eq fba-x c)))
                  (ecl (dk-pick (lambda (h) (and (eq? (fba-head h) 'FORALL) (dk-contains? h del))) "the delta clause"))
                  (m0 (dk-skolem! (dk-apply! fba-dn fba-x del)))
                  (q m0)
                  (_q (fact 'subset-mem-fwd 'dd '(PTS s) m0))
                  (y0 (dk-skolem! (dk-apply! fba-H m0)))
                  (cv (dk-pick (lambda (h) (and (eq? (fba-head h) 'CONVERGES-TO) (dk-contains? h y0))) "the convergence at the point of D")))
             (dk-split-all! (dk-landed (lambda () (mac-h 'converges-to cv))))
             (let* ((ccl (dk-pick (lambda (h) (and (eq? (fba-head h) 'FORALL) (dk-contains? h y0)
                                                   (dk-contains? h 'POS-RR)))
                                  "the convergence clause"))
                    (nN (dk-skolem! (dk-apply! ccl c)))
                    (ncl (dk-pick (lambda (h) (and (eq? (fba-head h) 'FORALL) (dk-contains? h nN))) "the threshold clause")))
               (ew nN)
               (dk-conj-close!
                (lambda ()
                  (if (not (eq? (fba-head (dk-goal)) 'FORALL))
                      (ass)
                      (begin
                        (dk-peel!)
                        (dk-split-all!)
                        (dk-lam-b!)
                        (let* ((gl (dk-goal))
                               (a (cadr (cadr gl))) (b (caddr (cadr gl)))
                               (m (cadr (car a))) (n (cadr (car b)))
                               (Fm (fba-fk! m)) (Fn (fba-fk! n))
                               (Fmx (fba-pt! Fm fba-x)) (Fnx (fba-pt! Fn fba-x))
                               (Fmq (fba-pt! Fm q)) (Fnq (fba-pt! Fn q)))
                          (dk-lam-b-h! (dk-apply! ncl m))
                          (dk-lam-b-h! (dk-apply! ncl n))
                          (dk-apply! ecl m q)
                          (dk-apply! ecl n q)
                          (fact 'metric-triangle 't Fmx Fmq Fnx)
                          (fact 'metric-triangle 't Fmq y0 Fnx)
                          (fact 'metric-triangle 't y0 Fnq Fnx)
                          (fact 'metric-sym 't y0 Fnq)
                          (fact 'metric-sym 't Fnq Fnx)
                          (fact 'rr-pos-rr-in-rr c)
                          (fact 'rr-pos-rr-in-rr h1)
                          (fact 'rr-pos-rr-in-rr eps)
                          (apply dk-ineq!
                                 (append
                                  (list (list '<= (fba-dt Fmx Fnx) (list '+ (fba-dt Fmx Fmq) (fba-dt Fmq Fnx)))
                                        (list '<= (fba-dt Fmq Fnx) (list '+ (fba-dt Fmq y0) (fba-dt y0 Fnx)))
                                        (list '<= (fba-dt y0 Fnx) (list '+ (fba-dt y0 Fnq) (fba-dt Fnq Fnx)))
                                        (list '= (fba-dt y0 Fnq) (fba-dt Fnq y0))
                                        (list '= (fba-dt Fnq Fnx) (fba-dt Fnx Fnq))
                                        (list '< (fba-dt Fmx Fmq) c) (list '< (fba-dt Fnx Fnq) c)
                                        (list '<= (fba-dt Fmq y0) c) (list '<= (fba-dt Fnq y0) c)
                                        (list '= (list '+ c c) h1) (list '= (list '+ h1 h1) eps)
                                        (list 'IN c 'RR) (list 'IN h1 'RR) (list 'IN eps 'RR))
                                  (map (lambda (pq) (fba-real! (car pq) (cadr pq)))
                                       (list (list Fmx Fnx) (list Fmx Fmq) (list Fmq Fnx) (list Fmq y0)
                                             (list y0 Fnx) (list y0 Fnq) (list Fnq Fnx) (list Fnq y0)
                                             (list Fnx Fnq)))))))))))))
          (#t (ass))))))))
(define fba-cvg (dk-apply! fba-cpl fba-Fx))
(define fba-l (dk-skolem! (car (dk-landed (lambda () (mac-h 'converges fba-cvg))))))
(define fba-lcv (dk-pick (lambda (h) (and (eq? (fba-head h) 'CONVERGES-TO) (dk-contains? h fba-l))) "the limit"))
(dk-project! (list 'IN fba-l '(PTS t)) 'converges-to fba-lcv)
(ew fba-l)
(dk-conj-close! (lambda () (ass)))
(qed 'equicont-dense-subset-ptwise-limit)
(topic! 'equicont-dense-subset-ptwise-limit 'analysis)
(alias! 'equicont-dense-subset-ptwise-limit
        "an equicontinuous sequence into a complete space that converges on a dense set converges everywhere")

;;; Lemma 3.36.
(sp (make-wff '(FORALL s (FORALL t (FORALL fam (FORALL dd
     (IMPLIES (IS-COMPLETE t)
       (IMPLIES (IS-EQUICONTINUOUS s t fam)
         (IMPLIES (IS-DENSE s dd)
           (IMPLIES (FORALL m (IMPLIES (IN m dd)
                      (FORSOME y (AND (IN y (PTS t))
                        (CONVERGES-TO t (VNB-LAMBDA k NN ((fam k) m)) y)))))
             (FORSOME g (AND (CONVERGES-PTWISE-TO s t fam g) (IS-CONTINUOUS s t g)))))))))))))
(dk-peel!)
(fba-iff-rhs! (dk-cite! 'is-equicontinuous 's 't 'fam))
(dk-project! '(IS-METRIC-SPACE t) 'is-complete '(IS-COMPLETE t))
(fact 'equicont-dense-subset-ptwise-limit 's 't 'fam 'dd)
(define fba-g (dk-skolem! (dk-cite! 'ptwise-limit-function 's 't 'fam)))
(fact 'equicont-ptwise-limit-continuous 's 't 'fam fba-g)
(ew fba-g)
(dk-conj-close! (lambda () (ass)))
(qed 'equicont-dense-subset-limit-continuous)
(topic! 'equicont-dense-subset-limit-continuous 'analysis)
(alias! 'equicont-dense-subset-limit-continuous
        "an equicontinuous sequence into a complete space convergent on a dense set has a continuous pointwise limit")

(display ";; FBA qed-failures: ") (display *vnb-qed-failures*) (newline)
