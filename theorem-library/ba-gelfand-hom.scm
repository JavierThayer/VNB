;;; ba-gelfand-hom.scm -- Proposition 1.15 of F. J. Thayer, "Banach Algebras and Applications", ch. 1 s. 1:
;;; the Gelfand transform G : A -> C(A-hat) is an algebra homomorphism, bounded of norm 1.
;;;   gelfand-transform-alg-hom   A unital Banach: G is a unital algebra homomorphism (IS-ALG-HOM) of A into
;;;                               CCONT-ALGEBRA(GELFAND-SPACE a).  Commutativity is not used.
;;;   gelfand-transform-norm-le   A unital Banach: ||G(x)||_sup <= ||x|| (the norm of G is at most 1).
;;;   gelfand-transform-norm-one  A commutative unital Banach: moreover ||G(1)||_sup = 1 = ||1||, so the
;;;                               norm of G is exactly 1 (A-hat is nonempty: spectrum-nonempty and
;;;                               spectrum-character-value at x = 1).
;;; The pointwise laws are BA-1's (gelfand-transform-add/-act/-mul/-one, gelfand-transform-bounded); the
;;; route through function extensionality is gelfand-star-iso's (gn-onto).
;;; Agent BA-1125-A, wave 2026-11-25.  All proofs modulo 0.  Destination: theorem-library/ba-gelfand-hom.scm.
;;; Library: operator-algebras.  Helper prefix bzh-.  No binders.
;;;
;;; LOAD WINDOW: after ba-gelfand (gelfand-transform-*, gelfand-space-compact, gelfand-space-pts),
;;; basw2-cx (ccont-algebra-*, ccont-*-val, sup-norm-t-least, sup-norm-t-one), ba-spectrum-nonempty
;;; (spectrum-nonempty), ba-characters (spectrum-character-value), kal-laws (kal-uba typing roles).

(define (bzh-qed! name)
  (if (proof-done? *ps*)
      (begin (qed name) (topic! name 'analysis))
      (begin
        (display "\n*** ba-gelfand-hom: ") (display name) (display " did NOT close.  Open goals:\n")
        (for-each (lambda (l)
                    (display "   GOAL: ") (display (expression->string (dk-goal-of l))) (newline)
                    (for-each (lambda (a) (if (< (string-length (expression->string a)) 300)
                                              (begin (display "      asm: ") (display (expression->string a)) (newline))))
                              (dk-asms-of l)))
                  (dk-open-leaves))
        (error "ba-gelfand-hom: unfinished" name))))
(define (bzh-open?) (not (sequent-node-grounded? (proof-state-focus *ps*))))
(define (bzh-ass!) (if (and (bzh-open?) (dk-asm? (dk-goal))) (ass)))
(define bzh-T '(GELFAND-SPACE a))
(define bzh-PT '(PTS (GELFAND-SPACE a)))
(define bzh-CH '(CHARACTERS a))
(define bzh-C (list 'CCONT-ALGEBRA bzh-T))
(define bzh-Gf '(GELFAND-TRANSFORM a))
(define (bzh-G x) (list bzh-Gf x))
(define (bzh-setup!)
  (dk-cite! 'gelfand-space-compact 'a)
  (dk-project! (list 'IS-TOP-SPACE bzh-T) 'IS-COMPACT-T (list 'IS-COMPACT-T bzh-T))
  (dk-cite! 'gelfand-space-pts 'a)
  (dk-cite! 'bal-uba-vec-set 'a))
(define (bzh-gin! x) (dk-alg-type! 'kal-uba 'a x) (dk-cite! 'gelfand-transform-in-ccont 'a x) (bzh-G x))
(define (bzh-ch! z) (if (not (dk-asm? (list 'IN z bzh-CH))) (dk-rewrite-h! (list 'IN z bzh-PT) bzh-PT bzh-CH)))
(define bzh-opmap '((VADD CCONT-VADD) (ACT CCONT-ACT) (VMUL CCONT-VMUL) (VONE CCONT-VONE)))

;;; ---- G is a unital algebra homomorphism ----------------------------------------------------------------
(sp (make-wff (list 'FORALL 'a (list 'IMPLIES '(IS-UNITAL-BANACH-ALGEBRA a) (list 'IS-ALG-HOM 'a bzh-C bzh-Gf)))))
(dk-peel!)
(bzh-setup!)
(for-each (lambda (n) (dk-cite! n bzh-T))
          '(ccont-algebra-vec ccont-algebra-vadd ccont-algebra-act ccont-algebra-vmul ccont-algebra-vone))
(for-each (lambda (n) (dk-cite! n bzh-T))
          '(ccont-is-set ccont-vadd-type ccont-vmul-type ccont-vneg-type ccont-vstar-type ccont-act-type
            ccont-vzero-type ccont-vone-type ccont-vnrm-type))
(dk-cite! 'cc-is-normed-field)
(dk-cite! 'normed-field-as-commutative-ring-is-commutative-ring 'CC-NORMED-FIELD)
(dk-cite! 'commutative-ring-is-ring '(NORMED-FIELD-AS-COMMUTATIVE-RING CC-NORMED-FIELD))
(dk-have! (list '= bzh-C bzh-C) (lambda () (mac 'CCONT-ALGEBRA) (rfl)))
(mac 'is-alg-hom)
(for-each (lambda (p) (if (dk-contains? (dk-goal) (list (car p) bzh-C))
                          (subst (list '== (list (car p) bzh-C) (list (cadr p) bzh-T)))))
          bzh-opmap)
(if (dk-contains? (dk-goal) (list 'VEC bzh-C)) (subst (list '== (list 'VEC bzh-C) (list 'CCONT bzh-T))))
(define (bzh-ptw! L R rin! ptw)       ; L = R in CCONT(T), pointwise at the characters
  (dk-fun-ext! L R bzh-PT 'CC
    (lambda () (dk-split-all! (list (dk-cite! 'ccont-parts bzh-T L))) (bzh-ass!))
    (lambda () (rin!) (dk-split-all! (list (dk-cite! 'ccont-parts bzh-T R))) (bzh-ass!))
    (lambda (z) (bzh-ch! z) (ptw z) (if (bzh-open?) (rfl)))))
(dk-conj-close!
  (lambda ()
    (let ((g (dk-goal)))
      (cond
        ((dk-asm? g) (bzh-ass!))
        ((dk-head-is? g 'IN)                                  ; G in FUN(VEC a, CCONT T)
         (mac 'GELFAND-TRANSFORM)
         (dk-lam-type!
           (lambda ()
             (let* ((x (dk-di-var!)))
               (bzh-gin! x)
               (dk-have! (list '= (bzh-G x) (cadr (dk-goal)))
                 (lambda () (mac 'GELFAND-TRANSFORM) (if (not (dk-lam-b!)) (rfl))))
               (dk-rewrite-h! (list 'IN (bzh-G x) (list 'CCONT bzh-T)) (bzh-G x) (cadr (dk-goal)))
               (bzh-ass!)))))
        ((dk-head-is? g '=)                                   ; G(1) = 1
         (let ((R (caddr g)))
           (bzh-ptw! (bzh-gin! '(VONE a)) R (lambda () (dk-cite! 'ccont-vone-type bzh-T))
             (lambda (z)
               (dk-cite! 'gelfand-transform-one 'a z)
               (subst (list '= (list (bzh-G '(VONE a)) z) 1))
               (dk-cite! 'ccont-vone-val bzh-T z)
               (subst (list '= (list R z) 1))))))
        (#t
         (let* ((ls (dk-peel!)) (g2 (dk-goal)) (L (cadr g2)) (R (caddr g2)) (arg (cadr L)) (op (car arg)) (vs (map cadr ls)))
           (bzh-gin! arg)
           (for-each (lambda (v) (if (dk-asm? (list 'IN v '(VEC a))) (bzh-gin! v))) vs)
           (cond
             ((equal? op '(VADD a))
              (let ((x (cadr arg)) (y (caddr arg)))
                (bzh-ptw! L R (lambda () (dk-cite! 'ccont-vadd-in bzh-T (bzh-G x) (bzh-G y)))
                  (lambda (z)
                    (subst (dk-cite! 'gelfand-transform-add 'a x y z))
                    (subst (dk-cite! 'ccont-vadd-val bzh-T (bzh-G x) (bzh-G y) z))))))
             ((equal? op '(VMUL a))
              (let ((x (cadr arg)) (y (caddr arg)))
                (bzh-ptw! L R (lambda () (dk-cite! 'ccont-vmul-in bzh-T (bzh-G x) (bzh-G y)))
                  (lambda (z)
                    (subst (dk-cite! 'gelfand-transform-mul 'a x y z))
                    (subst (dk-cite! 'ccont-vmul-val bzh-T (bzh-G x) (bzh-G y) z))))))
             ((equal? op '(ACT a))
              (let ((c (cadr arg)) (x (caddr arg)))
                (bzh-ptw! L R (lambda () (dk-cite! 'ccont-act-in bzh-T c (bzh-G x)))
                  (lambda (z)
                    (subst (dk-cite! 'gelfand-transform-act 'a c x z))
                    (subst (dk-cite! 'ccont-act-val bzh-T c (bzh-G x) z))))))
             (#t (error "bzh: unknown hom clause" (expression->string g2))))))))))
(bzh-qed! 'gelfand-transform-alg-hom)

;;; ---- ||G(x)|| <= ||x|| -------------------------------------------------------------------------------
(sp (make-wff (list 'FORALL 'a (list 'IMPLIES '(IS-UNITAL-BANACH-ALGEBRA a) (list 'FORALL 'x (list 'IMPLIES '(IN x (VEC a))
  (list '<= (list 'SUP-NORM-T bzh-T (bzh-G 'x)) '((VNRM a) x))))))))
(dk-peel!)
(bzh-setup!)
(bzh-gin! 'x)
(dk-split-all! (list (dk-cite! 'ccont-parts bzh-T (bzh-G 'x))))
(dk-cite! 'bae-vnrm-type 'a 'x)
(dk-cite! 'bal-uba-vnrm-nonneg 'a 'x)
(let ((lst (dk-cite! 'sup-norm-t-least bzh-T (bzh-G 'x) '((VNRM a) x))))
  (let ((r (detach-with! lst
             (lambda ()
               (let ((z (dk-di-var!)))
                 (bzh-ch! z)
                 (dk-cite! 'gelfand-transform-bounded 'a 'x z)
                 (bzh-ass!))))))
    (dk-split-all! (list r))
    (bzh-ass!)))
(bzh-qed! 'gelfand-transform-norm-le)

;;; ---- norm exactly 1 (a commutative unital Banach algebra) -------------------------------------------
(sp (make-wff (list 'FORALL 'a (list 'IMPLIES '(IS-COMMUTATIVE-BANACH-ALGEBRA a)
  (list 'AND '(IS-UNITAL-BANACH-ALGEBRA a)
   (list 'AND (list 'FORALL 'x (list 'IMPLIES '(IN x (VEC a)) (list '<= (list 'SUP-NORM-T bzh-T (bzh-G 'x)) '((VNRM a) x))))
              (list 'AND (list '= (list 'SUP-NORM-T bzh-T (bzh-G '(VONE a))) 1) '(= ((VNRM a) (VONE a)) 1))))))))
(dk-peel!)
(dk-cite! 'bch-comm-uba 'a)
(bzh-setup!)
(dk-conj-close!
  (lambda ()
    (let ((g (dk-goal)))
      (cond
        ((dk-asm? g) (bzh-ass!))
        ((dk-head-is? g 'FORALL)
         (let ((x (dk-di-var!))) (dk-cite! 'gelfand-transform-norm-le 'a x) (bzh-ass!)))
        ((dk-contains? g 'SUP-NORM-T)
         (let* ((one '(VONE a)) (G1 (bzh-gin! one)))
           (dk-split-all! (list (dk-cite! 'ccont-parts bzh-T G1)))
           (let* ((z (dk-skolem! (dk-cite! 'spectrum-nonempty 'a one)))
                  (ch (dk-skolem! (dk-cite! 'spectrum-character-value 'a one z))))
             (dk-have! (list 'FORSOME 'tp_ (list 'IN 'tp_ bzh-PT))
               (lambda () (ew ch) (subst (list '== bzh-PT bzh-CH)) (bzh-ass!)))
             (let ((s1 (dk-cite! 'sup-norm-t-one bzh-T G1)))
               (detach-with! s1 (lambda () (let ((p (dk-di-var!))) (bzh-ch! p) (dk-cite! 'gelfand-transform-one 'a p) (bzh-ass!))))
               (bzh-ass!)))))
        (#t (dk-cite! 'bal-uba-vone-norm 'a) (bzh-ass!))))))
(bzh-qed! 'gelfand-transform-norm-one)
