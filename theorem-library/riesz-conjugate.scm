;;; fbf-riesz-conjugate.scm -- FourierIntegrals Theorem 1.15, last sentence: the Riesz representation of a
;;; continuous CONJUGATE linear functional.
;;;
;;; Notes (FourierIntegrals.pdf, Thm 1.15): "For any continuous linear functional f on H there is a unique
;;; a in H which represents f [f(eta) = <eta | a>].  A similar result holds for continuous conjugate linear
;;; functionals" [g(eta) = <a | eta>].
;;;
;;; A conjugate linear functional is stated inline: g : VEC(v) -> CC, additive, g(c x) = conj(c) g(x).
;;;
;;; riesz-conjugate-representation-exists   H Hilbert, g continuous conjugate linear
;;;                                          => exists a in H, forall x in H, g(x) = <a | x>
;;; riesz-conjugate-representation-unique   two representing vectors are equal
;;; riesz-conjugate-representation          exists a unique representing vector
;;;
;;; Plan: f = (x |-> conj(g(x))) is CC-linear and continuous (hc-cont-conj-ptwise); Riesz for f
;;; (riesz-representation-exists) gives f(x) = <x | e>; then g(x) = conj(<x | e>) = <e | x> (cips-ip-conj-sym).
;;; Uniqueness: <x | e1> = conj(g x) = <x | e2> for all x, then cips-ip-separates.
;;;
;;; Library: complex-analysis (continuity of conjugation, hc-cont-conj-ptwise, lives there; the Riesz theorem
;;; for linear functionals is in analysis, which complex-analysis imports).
;;; Load window: after theorem-library/ca-hopf-fibration (hc-cont-conj-ptwise, load.scm 4431), the latest
;;; citation; every other citation is in analysis or earlier (hilbert-projection 3831, structure-library/
;;; complex-inner-product 401, number-systems).

(define rzc-F '(VNB-LAMBDA rcw_ (VEC v) (conjugate (g rcw_))))
(define rzc-ms '(IP-METRIC-SPACE v))
(define rzc-add-hyp
  '(FORALL rcx_ (IMPLIES (IN rcx_ (VEC v)) (FORALL rcy_ (IMPLIES (IN rcy_ (VEC v))
     (= (g ((VADD v) rcx_ rcy_)) (+ (g rcx_) (g rcy_))))))))
(define rzc-hom-hyp
  '(FORALL rcc_ (IMPLIES (IN rcc_ CC) (FORALL rcx_ (IMPLIES (IN rcx_ (VEC v))
     (= (g ((ACT v) rcc_ rcx_)) (* (conjugate rcc_) (g rcx_))))))))
(define rzc-cont-hyp '(IS-CONTINUOUS (IP-METRIC-SPACE v) CC-MS g))
(define (rzc-rep a)
  `(FORALL rcx_ (IMPLIES (IN rcx_ (VEC v)) (= (g rcx_) ((IP v) ,a rcx_)))))

;; g(z) and conj(g(z)) in CC
(define (rzc-type-gz! z)
  (dk-cite! 'fun-apply-type-c 'g '(VEC v) 'CC z)
  (dk-cite! 'cc-conjugate-closed (list 'g z)))

;; land conj(a + b) = conj a + conj b, a and b typed in context
(define (rzc-conj-add! a b)
  (dk-have! `(AND (IN ,a CC) (IN ,b CC)) (lambda () (dk-conj-close! (lambda () (dk-ass!)))))
  (dk-chain-ass! (dk-cite! 'cc-conjugate-add a b)))
(define (rzc-conj-mul! a b)
  (dk-have! `(AND (IN ,a CC) (IN ,b CC)) (lambda () (dk-conj-close! (lambda () (dk-ass!)))))
  (dk-chain-ass! (dk-cite! 'cc-conjugate-mul a b)))

;; close the focus leaf: by ass, else by rfl on a trivial equation
(define (rzc-finish! leaf)   ; LEAF is unused: subst replaces the focus node at every step
  (if (pair? (dk-open-leaves))
      (let ((g (dk-goal)))
        (cond ((dk-asm? g) (ass))
              ((and (dk-head-is? g '=) (equal? (cadr g) (caddr g))) (rfl))
              (#t (error "rzc-finish!: leaf left open" (expression->string g)))))))
(define (rzc-leaf) (proof-state-focus *ps*))
;; peel a goal forall a in A. forall b in B. body (di is greedy: one call); return (a b), checked
(define (rzc-peel2!)
  (let* ((g (dk-goal)) (a (cadr g)) (ga (cadr (caddr g)))
         (inner (caddr (caddr g))) (b (cadr inner)) (gb (cadr (caddr inner))))
    (dk-peel!)
    (if (not (and (dk-asm? ga) (dk-asm? gb))) (error "rzc-peel2!: binders renamed" a b))
    (list a b)))

;;; ---------------------------------------------------------------- existence
(sp (make-wff `(FORALL v (FORALL g (IMPLIES (IS-HILBERT-SPACE v) (IMPLIES (IN g (FUN (VEC v) CC))
   (IMPLIES ,rzc-add-hyp (IMPLIES ,rzc-hom-hyp (IMPLIES ,rzc-cont-hyp
     (FORSOME rca_ (AND (IN rca_ (VEC v)) ,(rzc-rep 'rca_))))))))))))
(dk-peel!)
(dk-cite! 'hilbert-space-is-cips 'v)
(dk-cite! 'cips-vec-set 'v)
;; the value equation of F
(define rzc-val `(FORALL rcz_ (IMPLIES (IN rcz_ (VEC v)) (= (,rzc-F rcz_) (conjugate (g rcz_))))))
(dk-have! rzc-val
  (lambda ()
    (let ((z (dk-di-var!)))
      (rzc-type-gz! z)
      (if (not (dk-lam-b!)) (rfl)))))
;; F : VEC(v) -> CC
(dk-have! `(IN ,rzc-F (FUN (VEC v) CC))
  (lambda ()
    (dk-lam-type! (lambda () (let ((z (dk-di-var!))) (rzc-type-gz! z) (dk-ass!))))))
;; F is CC-linear
(dk-have! `(IS-CC-LINEAR-FUNCTIONAL v ,rzc-F)
  (lambda ()
    (mac 'is-cc-linear-functional)
    (dk-conj-close!
      (lambda ()
        (cond
          ((dk-ass!) #t)
          ((dk-contains? (dk-goal) 'VADD)
           (let* ((xy2 (rzc-peel2!)) (x (car xy2)) (y (cadr xy2))
                  (xy `((VADD v) ,x ,y)) (lf (rzc-leaf)))
             (dk-cite! 'cips-vadd-type 'v x y)
             (rzc-type-gz! x) (rzc-type-gz! y) (rzc-type-gz! xy)
             (subst (dk-apply! (dk-ctx-form rzc-val) xy))
             (subst (dk-apply! (dk-ctx-form rzc-val) x))
             (subst (dk-apply! (dk-ctx-form rzc-val) y))
             (subst (dk-apply! (dk-ctx-form rzc-add-hyp) x y))
             (rzc-conj-add! `(g ,x) `(g ,y))
             (rzc-finish! lf)))
          (#t
           (let* ((cx2 (rzc-peel2!)) (c (car cx2)) (x (cadr cx2))
                  (cx `((ACT v) ,c ,x)) (lf (rzc-leaf)))
             (dk-cite! 'cips-act-type 'v c x)
             (dk-cite! 'cc-conjugate-closed c)
             (rzc-type-gz! x) (rzc-type-gz! cx)
             (subst (dk-apply! (dk-ctx-form rzc-val) cx))
             (subst (dk-apply! (dk-ctx-form rzc-val) x))
             (subst (dk-apply! (dk-ctx-form rzc-hom-hyp) c x))
             (subst (rzc-conj-mul! `(conjugate ,c) `(g ,x)))
             (subst (dk-cite! 'cc-conjugate-involution c))
             (rzc-finish! lf))))))))
;; F is continuous
(dk-project! `(IS-METRIC-SPACE ,rzc-ms) (lambda () (mac-h 'is-continuous rzc-cont-hyp)))
(dk-project! '(IS-METRIC-SPACE CC-MS) (lambda () (mac-h 'is-continuous rzc-cont-hyp)))
(define rzc-ptw `(FORALL rcp_ (IMPLIES (IN rcp_ (PTS ,rzc-ms)) (IS-CONTINUOUS-AT ,rzc-ms CC-MS g rcp_))))
(dk-project! rzc-ptw (lambda () (mac-h 'is-continuous rzc-cont-hyp)))
(dk-cite! 'ip-metric-space-pts 'v)
(dk-have! `(IN ,rzc-F (FUN (PTS ,rzc-ms) CC))
  (lambda () (subst `(= (PTS ,rzc-ms) (VEC v))) (dk-ass!)))
(dk-have! `(FORALL rcq_ (IMPLIES (IN rcq_ (PTS ,rzc-ms)) (= (,rzc-F rcq_) (conjugate (g rcq_)))))
  (lambda ()
    (subst `(= (PTS ,rzc-ms) (VEC v)))
    (let ((q (dk-di-var!)))
      (dk-apply! (dk-ctx-form rzc-val) q)
      (dk-close-if-asm!))))
(dk-have! `(IS-CONTINUOUS ,rzc-ms CC-MS ,rzc-F)
  (lambda ()
    (mac 'is-continuous)
    (dk-conj-close!
      (lambda ()
        (cond
          ((dk-ass!) #t)
          ((dk-head-is? (dk-goal) 'IN)
           (fact 'cc-ms@pts)
           (subst '(= (PTS CC-MS) CC))
           (dk-ass!))
          (#t
           (let ((a (dk-di-var!)))
             (dk-apply! (dk-ctx-form rzc-ptw) a)
             (dk-chain-ass! (dk-cite! 'hc-cont-conj-ptwise rzc-ms 'g rzc-F a))
             (dk-close-if-asm!))))))))
;; Riesz for F, then transport
(let* ((ex (dk-cite! 'riesz-representation-exists 'v rzc-F))
       (e (dk-skolem! ex))
       (rep (dk-pick (lambda (f) (and (dk-head-is? f 'FORALL) (memq e (free-vars f)))) "the representation")))
  (witness! e
    (lambda ()
      (dk-conj-close!
        (lambda ()
          (if (not (dk-ass!))
              (let* ((x (dk-di-var!)) (lf (rzc-leaf)))
                (rzc-type-gz! x)
                (dk-cite! 'cips-ip-type 'v x e)
                (dk-cite! 'cips-ip-conj-sym 'v x e)                 ; <e|x> = conj <x|e>
                (subst `(= ((IP v) ,e ,x) (conjugate ((IP v) ,x ,e))))
                (dk-apply! rep x)                                    ; F x = <x|e>
                (subst `(= ((IP v) ,x ,e) (,rzc-F ,x)))
                (subst (dk-apply! (dk-ctx-form rzc-val) x))
                (subst (dk-cite! 'cc-conjugate-involution `(g ,x)))
                (rzc-finish! lf))))))))
(qed 'riesz-conjugate-representation-exists)

;;; ---------------------------------------------------------------- uniqueness
(sp (make-wff `(FORALL v (FORALL g (FORALL rce1_ (FORALL rce2_
   (IMPLIES (IS-COMPLEX-INNER-PRODUCT-SPACE v) (IMPLIES (IN rce1_ (VEC v)) (IMPLIES (IN rce2_ (VEC v))
     (IMPLIES ,(rzc-rep 'rce1_) (IMPLIES ,(rzc-rep 'rce2_) (= rce1_ rce2_))))))))))))
(dk-peel!)
(dk-have! '(FORALL hrx_ (IMPLIES (IN hrx_ (VEC v)) (= ((IP v) hrx_ rce1_) ((IP v) hrx_ rce2_))))
  (lambda ()
    (let* ((x (dk-di-var!)) (lf (rzc-leaf)))
      (dk-cite! 'cips-ip-conj-sym 'v 'rce1_ x)                       ; <x|e1> = conj <e1|x>
      (dk-cite! 'cips-ip-conj-sym 'v 'rce2_ x)
      (subst `(= ((IP v) ,x rce1_) (conjugate ((IP v) rce1_ ,x))))
      (subst `(= ((IP v) ,x rce2_) (conjugate ((IP v) rce2_ ,x))))
      (dk-apply! (dk-ctx-form (rzc-rep 'rce1_)) x)
      (dk-apply! (dk-ctx-form (rzc-rep 'rce2_)) x)
      (subst `(= ((IP v) rce1_ ,x) (g ,x)))
      (subst `(= (g ,x) ((IP v) rce2_ ,x)))
      (dk-cite! 'cips-ip-type 'v 'rce2_ x)
      (dk-cite! 'cc-conjugate-closed `((IP v) rce2_ ,x))
      (rzc-finish! lf))))
(dk-chain-ass! (dk-cite! 'cips-ip-separates 'v 'rce1_ 'rce2_))
(dk-close-if-asm!)
(qed 'riesz-conjugate-representation-unique)

;;; ---------------------------------------------------------------- Theorem 1.15, conjugate form
(sp (make-wff `(FORALL v (FORALL g (IMPLIES (IS-HILBERT-SPACE v) (IMPLIES (IN g (FUN (VEC v) CC))
   (IMPLIES ,rzc-add-hyp (IMPLIES ,rzc-hom-hyp (IMPLIES ,rzc-cont-hyp
     (FORSOME rca_ (AND (IN rca_ (VEC v)) (AND ,(rzc-rep 'rca_)
       (FORALL rcb_ (IMPLIES (IN rcb_ (VEC v)) (IMPLIES ,(rzc-rep 'rcb_) (= rcb_ rca_))))))))))))))))
(dk-peel!)
(dk-cite! 'hilbert-space-is-cips 'v)
(let* ((ex (dk-cite! 'riesz-conjugate-representation-exists 'v 'g))
       (e (dk-skolem! ex #t)))
  (witness! e
    (lambda ()
      (dk-conj-close!
        (lambda ()
          (if (not (dk-ass!))
              (let ((b (begin (dk-peel!) (cadr (dk-goal)))))
                (dk-chain-ass! (dk-cite! 'riesz-conjugate-representation-unique 'v 'g b e))
                (dk-close-if-asm!))))))))
(qed 'riesz-conjugate-representation)

;;; ---------------------------------------------------------------- Theorem 1.15, linear form, existence and
;;; uniqueness in one statement (the parts are riesz-representation-exists and riesz-representation-unique)
(define (rzl-rep a)
  `(FORALL rcx_ (IMPLIES (IN rcx_ (VEC v)) (= (f rcx_) ((IP v) rcx_ ,a)))))
(sp (make-wff `(FORALL v (FORALL f (IMPLIES (IS-HILBERT-SPACE v) (IMPLIES (IS-CC-LINEAR-FUNCTIONAL v f)
   (IMPLIES (IS-CONTINUOUS (IP-METRIC-SPACE v) CC-MS f)
     (FORSOME rca_ (AND (IN rca_ (VEC v)) (AND ,(rzl-rep 'rca_)
       (FORALL rcb_ (IMPLIES (IN rcb_ (VEC v)) (IMPLIES ,(rzl-rep 'rcb_) (= rcb_ rca_))))))))))))))
(dk-peel!)
(dk-cite! 'hilbert-space-is-cips 'v)
(let* ((ex (dk-cite! 'riesz-representation-exists 'v 'f))
       (e (dk-skolem! ex #t)))
  (witness! e
    (lambda ()
      (dk-conj-close!
        (lambda ()
          (if (not (dk-ass!))
              (let ((b (begin (dk-peel!) (cadr (dk-goal)))))
                (dk-chain-ass! (dk-cite! 'riesz-representation-unique 'v 'f b e))
                (dk-close-if-asm!))))))))
(qed 'riesz-representation-exists-unique)

(display ";; FBF qed failures: ") (display *vnb-qed-failures*) (newline)
