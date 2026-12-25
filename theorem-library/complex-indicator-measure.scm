;;; complex-indicator-measure.scm -- THE INDEFINITE INTEGRAL OF AN INTEGRABLE COMPLEX FUNCTION IS A COMPLEX
;;; MEASURE: for g complex integrable with respect to a measure mu on (omega, ca), the set function
;;; A |-> COMPLEX-INTEGRAL(1_A g) is a complex measure on ca.  The scalar lemma behind the missing clause of
;;; Cor. 10.13 of Thayer, "Operadores" (docs/th-main.pdf), ch. 10, section 10.2: there the integrand is the
;;; fibrewise inner product x |-> <s(x)|t(x)> of two square-integrable sections.  Agent CH10-D3 (bundle D-3,
;;; item 1), 2026-12-24.  Every theorem proven modulo 0.  Library: measure.  Helper prefix dq3- (top-level
;;; defines); bound names dq3*_.
;;;
;;; THE PROOF.  Write u = Re g and v = Im g (the lambdas of IS-C-INTEGRABLE and COMPLEX-INTEGRAL) and let p
;;; range over the four nonnegative parts u+, u-, v+, v-.  Each is measurable, so density-measure (l1-dual)
;;; makes m_p(A) = INTEGRAL(p 1_A) a measure; it is finite because m_p(omega) = INTEGRAL(p), finite since u and
;;; v are integrable.  rintegral-restrict gives RINTEGRAL(u 1_A) = m_{u+}(A) - m_{u-}(A), and the same for v.
;;; Since Re(g 1_A) = u 1_A and Im(g 1_A) = v 1_A pointwise (1_A is 0 or 1), rintegral-congruence turns
;;; COMPLEX-INTEGRAL(g 1_A) = RINTEGRAL(Re(g 1_A)) + i RINTEGRAL(Im(g 1_A)) into
;;; (m_{u+}(A) - m_{u-}(A)) + i (m_{v+}(A) - m_{v-}(A)), the form IS-COMPLEX-MEASURE asks for.
;;;
;;; WHAT IS HERE
;;;   1. complex-integral-indicator-cc: COMPLEX-INTEGRAL(g 1_A) is a complex number, for A in ca;
;;;   2. complex-measure-of-indicator-integrals: a function nu on ca with nu(A) = COMPLEX-INTEGRAL(g 1_A) for
;;;      every A in ca is a complex measure (the form the spectral measure of Cor. 10.13 is matched against);
;;;   3. complex-integral-indicator-measure: A |-> COMPLEX-INTEGRAL(g 1_A) is a complex measure.
;;;
;;; The integrand g 1_A is written x |-> g(x) * 1_A(x), the order of rintegral-restrict.
;;;
;;; LOAD WINDOW: after theorem-library/real-integral (rintegral-restrict, rintegral-in-rr), l1-dual
;;; (density-measure), complex-measure-laws (rintegral-congruence), integral-laws (indicator-value-in/-out,
;;; ptwise-etimes-value-q), cc-real-imag and cc-real-part-facts (real-part-in-rr, rr-imag-part-zero).  It cites
;;; nothing of chapter 10; it is wired after dint-functor with the other files of the bundle.

;;; ==================================================================================================
;;; HELPERS (no proof step)
(define (dq3-done?) (sequent-node-grounded? (proof-state-focus *ps*)))
(define (dq3-show-open name)
  (display "\n*** complex-indicator-measure: ") (display name) (display " did NOT close.  Open goals:\n")
  (for-each (lambda (l)
              (display "   GOAL: ") (display (expression->string (dk-goal-of l))) (newline)
              (for-each (lambda (a) (display "      asm: ") (display (expression->string a)) (newline))
                        (list-head (dk-asms-of l) (min 40 (length (dk-asms-of l))))))
            (dk-open-leaves)))
(define (dq3-qed! name)
  (if (not (proof-done? *ps*)) (dq3-show-open name))
  (qed name))
(define (dq3-st vars hyps concl) (make-wff (dk-foralls vars (dk-curry hyps concl))))
(define (dq3-sp vars hyps concl) (sp (dq3-st vars hyps concl)))
(define (dq3-has-redex? e)
  (cond ((and (pair? e) (pair? (car e)) (eq? (caar e) 'VNB-LAMBDA)) #t)
        ((pair? e) (let loop ((l e)) (and (pair? l) (or (dq3-has-redex? (car l)) (loop (cdr l))))))
        (#t #f)))
;;; close the focus goal: in context, its symmetric form in context, an identity, a redex
(define (dq3-close!)
  (let ((g (dk-goal)))
    (cond ((dq3-done?) #t)
          ((dk-asm? g) (ass))
          ((and (memq (car g) '(= ==)) (dk-asm? (list '= (caddr g) (cadr g))))
           (dk-cite! 'eq-sym (caddr g) (cadr g)) (if (not (dq3-done?)) (ass)))
          ((and (eq? (car g) '==) (not (dk-ctx-form g))) (qrfl))
          ((and (eq? (car g) '=) (equal? (cadr g) (caddr g))) (rfl))
          ((dq3-has-redex? g) (dk-lam-b!) (if (not (dq3-done?)) (dq3-close!)))
          (#t (ass)))))
(define (dq3-ctx f) (or (dk-ctx-form f) (error "dq3-ctx: not in context" (expression->string f))))
;;; close the focus goal only if LEAF (the node the closer was written for) is still open: a step that closed
;;; LEAF moves the focus to a sibling, which the closer must not touch
(define (dq3-finish! leaf) (if (not (sequent-node-grounded? leaf)) (dq3-close!)))
;;; every subterm of E satisfying PRED, outermost first
(define (dq3-find-all pred e)
  (cond ((pred e) (list e))
        ((pair? e) (apply append (map (lambda (s) (dq3-find-all pred s)) e)))
        (#t '())))

;;; ---- the standing objects ----
;;; x |-> g(x) 1_A(x)
(define (dq3-G a) (list 'VNB-LAMBDA 'dq3x_ 'omega (list '* '(g dq3x_) (list (list 'INDICATOR 'omega a) 'dq3x_))))
(define (dq3-ci a) (list 'COMPLEX-INTEGRAL 'omega 'ca 'mu (dq3-G a)))
;;; Re g, Im g as COMPLEX-INTEGRAL and IS-C-INTEGRABLE write them
(define (dq3-part prt) (list 'VNB-LAMBDA 'cix_ 'omega (list prt '(g cix_))))
(define (dq3-ppart prt) (list 'POS-PART 'omega (dq3-part prt)))
(define (dq3-npart prt) (list 'NEG-PART 'omega (dq3-part prt)))
(define dq3-parts (list (dq3-ppart 'REAL-PART) (dq3-npart 'REAL-PART) (dq3-ppart 'IMAG-PART) (dq3-npart 'IMAG-PART)))

;;; the facts every proof here starts from: IS-MEASURE(omega, ca, mu) and IS-C-INTEGRABLE(omega, ca, mu, g) in
;;; context; lands the sigma-algebra and its sethood facts, g in FUN(omega, CC), and for u = Re g, v = Im g:
;;; integrable, real measurable, u, v in FUN(omega, RR), their parts measurable with finite integrals
(define (dq3-setup!)
  (dk-project! '(IS-SIGMA-ALGEBRA omega ca) 'is-measure '(IS-MEASURE omega ca mu))
  (dk-cite! 'sigma-algebra-ambient-set 'omega 'ca)
  (dk-project! '(IN omega ca) 'is-sigma-algebra '(IS-SIGMA-ALGEBRA omega ca))
  (dk-project! '(SUBSET ca (POWER omega)) 'is-sigma-algebra '(IS-SIGMA-ALGEBRA omega ca))
  (fact 'rr-zero-in) (fact 'rr-one-in) (fact 'cc-i-in)
  (dk-have! '(<= 0 1) (lambda () (arith)))
  (dk-cite! 'cc-re-of-real 0)
  (dk-cite! 'rr-imag-part-zero 0)
  (dk-iff-parts! (dk-cite! 'is-c-integrable 'omega 'ca 'mu 'g))
  (for-each (lambda (prt)
              (let ((w (dq3-part prt)))
                (dk-iff-parts! (dk-cite! 'is-integrable 'omega 'ca 'mu w))
                (dk-iff-parts! (dk-cite! 'is-real-measurable-fn 'omega 'ca w))))
            '(REAL-PART IMAG-PART)))

;;; THE FOUR MEASURES.  P = POS-PART / NEG-PART of w (w = Re g or Im g): lands IS-FINITE-MEASURE of
;;; m_P = A |-> INTEGRAL(P 1_A) and returns m_P (read off density-measure's landing)
(define (dq3-finite! p)
  (let* ((w   (caddr p))
         (im  (dk-cite! 'density-measure 'omega 'ca 'mu p))
         (m   (cadddr im))
         (one '(INDICATOR omega omega))
         (pe  (list 'PTWISE-ETIMES 'omega p one))
         ;; at y in omega: etimes(P(y), 1_omega(y)) = P(y), with the P(y) typings landed
         (val! (lambda (y)
                 (dk-split-all! (list (dk-cite! 'pos-neg-parts-ptwise 'omega w y)))
                 (subst (dk-cite! 'indicator-value-in 'omega 'omega y))
                 (subst (dk-cite! 'etimes-real-defined (list p y) 1))
                 (subst (dk-cite! 'bintimes-apply (list p y) 1))
                 (let ((c (list '= (list '* (list p y) 1) (list p y))))
                   (if (equal? (dk-goal) c)
                       (crs)
                       (begin (dk-have! c (lambda () (crs))) (subst c)))))))
    (if (not (dk-head-is? im 'IS-MEASURE)) (error "dq3-finite!: density-measure did not land" (expression->string im)))
    (dk-cite! (if (eq? (car p) 'POS-PART) 'pos-part-fun 'neg-part-fun) 'omega w)
    (dk-have! (list 'IN pe '(FUN omega RR-POS-STAR))
      (lambda ()
        (mac 'ptwise-etimes)
        (dk-lam-type! (lambda ()
                        (let ((y (dk-di-var!)))
                          (val! y)
                          (dk-cite! 'fun-apply-type-c p 'omega 'RR-POS-STAR y)
                          (dq3-close!)))
                      (lambda () (ass)))))
    (dk-have! (list 'FORALL 'dq3y_ (list 'IMPLIES '(IN dq3y_ omega) (list '= (list pe 'dq3y_) (list p 'dq3y_))))
      (lambda ()
        (let ((y (dk-di-var!)) (leaf (proof-state-focus *ps*)))
          (subst (dk-cite! 'ptwise-etimes-value-q 'omega p one y))
          (val! y)
          (dq3-finish! leaf))))
    (let ((ie (dk-cite! 'integral-congruence-ptwise 'omega 'ca 'mu pe p)))
      (dk-have! (list 'IS-FINITE-MEASURE 'omega 'ca m)
        (lambda ()
          (mac 'is-finite-measure)
          (dk-conj-close!
            (lambda ()
              (if (dk-head-is? (dk-goal) 'IN)
                  (begin (dk-lam-b!) (subst (list '= (cadr ie) (caddr ie))) (dq3-close!))
                  (dq3-close!)))))))
    m))

;;; THE PART PRT (REAL-PART / IMAG-PART) OF THE INTEGRAND, at A in ca.  The goal holds
;;; F1 = cix_ |-> PRT((g 1_A)(cix_)) under RINTEGRAL (COMPLEX-INTEGRAL unfolded); with F2 = rx_ |-> w(rx_) 1_A(rx_)
;;; (w = PRT o g, rintegral-restrict's integrand), lands the rintegral-restrict facts, F1, F2 in FUN(omega, RR),
;;; their pointwise equality, RINTEGRAL(F2) in RR, and rewrites RINTEGRAL(F1) to RINTEGRAL(F2) in the goal.
;;; Returns the rintegral-restrict equation RINTEGRAL(F2) = INTEGRAL(w+ 1_A) - INTEGRAL(w- 1_A).
(define (dq3-part-rw! a prt)
  (let* ((w   (dq3-part prt))
         (lem (if (eq? prt 'REAL-PART) 'real-part-in-rr 'imag-part-in-rr))
         (rr  (dk-cite! 'rintegral-restrict 'omega 'ca 'mu w a))
         (F2  (list-ref (cadr rr) 4))
         (F1s (dq3-find-all (lambda (e) (and (pair? e) (eq? (car e) 'VNB-LAMBDA) (pair? (cdr e)) (eq? (cadr e) 'cix_)
                                             (pair? (cadddr e)) (eq? (car (cadddr e)) prt) (not (equal? e w))))
                            (dk-goal)))
         (F1  (if (= (length F1s) 1) (car F1s)
                  (error "dq3-part-rw!: the part of the integrand is not in the goal once" prt (expression->string (dk-goal)))))
         (ind (lambda (y) (list (list 'INDICATOR 'omega a) y))))
    (dk-split-all! (list rr))
    (dk-iff-parts! (dk-cite! 'is-integrable 'omega 'ca 'mu F2))
    (dk-project! (list 'IN F2 '(FUN omega RR)) 'is-real-measurable-fn (list 'IS-REAL-MEASURABLE-FN 'omega 'ca F2))
    (dk-cite! 'rintegral-in-rr 'omega 'ca 'mu F2)
    ;; F1 is real-valued: PRT of g(y) 1_A(y), a complex number
    (dk-have! (list 'IN F1 '(FUN omega RR))
      (lambda ()
        (dk-lam-type! (lambda ()
                        (let* ((y (dk-di-var!)) (leaf (proof-state-focus *ps*)) (gy (list 'g y)) (pr (list '* gy (ind y))))
                          (dk-cite! 'fun-apply-type-c 'g 'omega 'CC y)
                          (dk-split-all! (list (dk-cite! 'rmc-indicator-values 'omega a y)))
                          (dk-cite! 'rr-subset-cc (ind y))
                          (dk-have! (list 'AND (list 'IN gy 'CC) (list 'IN (ind y) 'CC)) (lambda () (dk-conj-close! dk-ass!)))
                          (dk-cite! 'cc-mul-closed gy (ind y))
                          (dk-cite! lem pr)
                          (dk-lam-b!)
                          (dq3-finish! leaf)))
                      (lambda () (ass)))))
    ;; F1 = F2 pointwise: PRT(g(y) 1_A(y)) = PRT(g(y)) 1_A(y), by the two values of 1_A(y)
    (dk-have! (list 'FORALL 'dq3y_ (list 'IMPLIES '(IN dq3y_ omega) (list '= (list F1 'dq3y_) (list F2 'dq3y_))))
      (lambda ()
        (let* ((y (dk-di-var!)) (gy (list 'g y)) (pg (list prt gy)))
          (dk-cite! 'fun-apply-type-c 'g 'omega 'CC y)
          (dk-cite! lem gy)
          (dk-lam-b!)
          (use-em (list 'IN y a)
            (lambda ()
              (subst (dk-cite! 'indicator-value-in 'omega a y))
              (dk-have! (list '= (list '* gy 1) gy) (lambda () (crs)))
              (subst (list '= (list '* gy 1) gy))
              (crs))
            (lambda ()
              (subst (dk-cite! 'indicator-value-out 'omega a y))
              (dk-have! (list '= (list '* gy 0) 0) (lambda () (crs)))
              (subst (list '= (list '* gy 0) 0))
              (dk-have! (list '= (list '* pg 0) 0) (lambda () (crs)))
              (subst (list '= (list '* pg 0) 0))
              (dq3-close!))))))
    (subst (dk-cite! 'rintegral-congruence 'omega 'ca 'mu F1 F2))
    (caddr rr)))

;;; ==================================================================================================
;;; 1. COMPLEX-INTEGRAL(g 1_A) is a complex number.
(dq3-sp '(omega ca mu g aa) (list '(IS-MEASURE omega ca mu) '(IS-C-INTEGRABLE omega ca mu g) '(IN aa ca))
  (list 'IN (dq3-ci 'aa) 'CC))
(dk-peel!)
(dq3-setup!)
(mac 'complex-integral)
(for-each (lambda (prt) (dq3-part-rw! 'aa prt)) '(REAL-PART IMAG-PART))
(let* ((gl (dk-goal))
       (r1 (cadr (cadr gl)))
       (r2 (caddr (caddr (cadr gl))))
       (ir (list '* '+i r2)))
  (dk-cite! 'rr-subset-cc r1)
  (dk-cite! 'rr-subset-cc r2)
  (dk-have! (list 'AND '(IN +i CC) (list 'IN r2 'CC)) (lambda () (dk-conj-close! dk-ass!)))
  (dk-cite! 'cc-mul-closed '+i r2)
  (dk-have! (list 'AND (list 'IN r1 'CC) (list 'IN ir 'CC)) (lambda () (dk-conj-close! dk-ass!)))
  (dk-cite! 'cc-add-closed r1 ir)
  (dq3-close!))
(dq3-qed! 'complex-integral-indicator-cc)

;;; ==================================================================================================
;;; 2. A function nu on ca with nu(A) = COMPLEX-INTEGRAL(g 1_A) for every A in ca is a complex measure.
(define dq3-nuhyp
  (list 'FORALL 'dq3a_ (list 'IMPLIES '(IN dq3a_ ca) (list '= '(nu dq3a_) (dq3-ci 'dq3a_)))))
(dq3-sp '(omega ca mu g nu) (list '(IS-MEASURE omega ca mu) '(IS-C-INTEGRABLE omega ca mu g) '(IN nu (FUN ca CC)) dq3-nuhyp)
  '(IS-COMPLEX-MEASURE omega ca nu))
(dk-peel!)
(dq3-setup!)
(let ((ms (map dq3-finite! dq3-parts))
      (hyp (dq3-ctx dq3-nuhyp)))
  (mac 'is-complex-measure)
  (dk-conj-close!
    (lambda ()
      (if (dk-head-is? (dk-goal) 'FORSOME)
          (let loop ((l ms))
            (if (pair? l)
                (witness! (car l) (lambda () (loop (cdr l))))
                (dk-conj-close!
                  (lambda ()
                    (if (dk-head-is? (dk-goal) 'FORALL)
                        ;; nu(A) = (m1(A) - m2(A)) + i (m3(A) - m4(A))
                        (let ((a (dk-di-var!)))
                          (subst (dk-apply! hyp a))
                          (dk-lam-b!)
                          (mac 'complex-integral)
                          (for-each (lambda (prt)
                                      (let ((e (dq3-part-rw! a prt)))
                                        (subst (list '= (caddr e) (cadr e)))))
                                    '(REAL-PART IMAG-PART))
                          (dq3-close!))
                        (dq3-close!))))))
          (dq3-close!)))))
(dq3-qed! 'complex-measure-of-indicator-integrals)

;;; ==================================================================================================
;;; 3. A |-> COMPLEX-INTEGRAL(g 1_A) is a complex measure on ca.
(define dq3-nu (list 'VNB-LAMBDA 'dq3b_ 'ca (dq3-ci 'dq3b_)))
(dq3-sp '(omega ca mu g) (list '(IS-MEASURE omega ca mu) '(IS-C-INTEGRABLE omega ca mu g))
  (list 'IS-COMPLEX-MEASURE 'omega 'ca dq3-nu))
(dk-peel!)
(dk-project! '(IS-SIGMA-ALGEBRA omega ca) 'is-measure '(IS-MEASURE omega ca mu))
(dk-cite! 'sigma-algebra-ambient-set 'omega 'ca)
(dk-project! '(SUBSET ca (POWER omega)) 'is-sigma-algebra '(IS-SIGMA-ALGEBRA omega ca))
(dk-cite! 'power-set 'omega)
(dk-cite! 'subclass-of-set-is-set 'ca '(POWER omega))
(dk-have! (list 'IN dq3-nu '(FUN ca CC))
  (lambda ()
    (dk-lam-type! (lambda ()
                    (let ((a (dk-di-var!)))
                      (dk-cite! 'complex-integral-indicator-cc 'omega 'ca 'mu 'g a)
                      (dq3-close!)))
                  (lambda () (ass)))))
(dk-have! (list 'FORALL 'dq3a_ (list 'IMPLIES '(IN dq3a_ ca) (list '= (list dq3-nu 'dq3a_) (dq3-ci 'dq3a_))))
  (lambda ()
    (let ((a (dk-di-var!)))
      (dk-cite! 'complex-integral-indicator-cc 'omega 'ca 'mu 'g a)
      (dk-lam-b!)
      (dq3-close!))))
(dk-cite! 'complex-measure-of-indicator-integrals 'omega 'ca 'mu 'g dq3-nu)
(dq3-close!)
(dq3-qed! 'complex-integral-indicator-measure)
