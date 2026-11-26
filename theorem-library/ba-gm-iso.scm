;;; ba-gm-iso.scm -- Theorem 1.10 (Gelfand-Mazur) of F. J. Thayer, "Banach Algebras and Applications",
;;; ch. 1 s. 1, in the notes' form: a unital Banach algebra which is a field is ALGEBRAICALLY ISOMORPHIC
;;; to C.  The isomorphism is z |-> z 1 from CC-ALGEBRA (ba-cc-algebra-vocab) onto A: a unital algebra
;;; homomorphism (IS-ALG-HOM), onto by gelfand-mazur (ba-spectrum-nonempty), injective by
;;; scalar-embedding-injective (ba-gelfand-mazur).  Commutativity is not used (nor by the notes' proof).
;;; Agent BA-1125-A, wave 2026-11-25.  All proofs modulo 0.  Destination: theorem-library/ba-gm-iso.scm.
;;; Library: operator-algebras.  Helper prefix bzg-.  Binder bzaz_ (the map's), used by no other file.
;;;
;;; LOAD WINDOW: after ba-cc-algebra-vocab (structure-library), ba-spectrum-nonempty (gelfand-mazur),
;;; ba-gelfand-mazur (scalar-embedding-injective), kal-laws (the kal-uba law set of dk-alg-norm!).

(define (bzg-qed! name)
  (if (proof-done? *ps*)
      (begin (qed name) (topic! name 'algebra))
      (begin
        (display "\n*** ba-gm-iso: ") (display name) (display " did NOT close.  Open goals:\n")
        (for-each (lambda (l)
                    (display "   GOAL: ") (display (expression->string (dk-goal-of l))) (newline)
                    (for-each (lambda (a) (if (< (string-length (expression->string a)) 300)
                                              (begin (display "      asm: ") (display (expression->string a)) (newline))))
                              (dk-asms-of l)))
                  (dk-open-leaves))
        (error "ba-gm-iso: unfinished" name))))
(define (bzg-open?) (not (sequent-node-grounded? (proof-state-focus *ps*))))
(define (bzg-ass!) (if (and (bzg-open?) (dk-asm? (dk-goal))) (ass)))
(define (bzg-nth!) (let loop ((k 0)) (if (and (< k 12) (bzg-open?) (dk-contains? (dk-goal) 'NTH)) (begin (nth-r) (loop (+ k 1))))))
(define (bzg-def!)
  (dk-cite! 'cc-is-normed-field)
  (dk-cite! 'normed-field-as-commutative-ring-is-commutative-ring 'CC-NORMED-FIELD)
  (dk-cite! 'commutative-ring-is-ring '(NORMED-FIELD-AS-COMMUTATIVE-RING CC-NORMED-FIELD))
  (subst (dk-cite! 'cc-algebra-def)))

;;; ---- the read-offs of CC-ALGEBRA ----------------------------------------------------------------
(define (bzg-readoff! name acc rhs)
  (sp (make-wff (list '== (list acc 'CC-ALGEBRA) rhs)))
  (slot acc) (bzg-def!) (bzg-nth!)
  (if (bzg-open?) (qrfl))
  (bzg-qed! name))
(bzg-readoff! 'cc-algebra-vec 'VEC 'CC)
(bzg-readoff! 'cc-algebra-vzero 'VZERO 0)
(bzg-readoff! 'cc-algebra-vone 'VONE 1)

;;; the values of the operations
(define (bzg-value! name acc args rhs)
  (sp (make-wff (let wrap ((as args))
                  (if (null? as)
                      (list '= (cons (list acc 'CC-ALGEBRA) args) rhs)
                      (list 'FORALL (car as) (list 'IMPLIES (list 'IN (car as) 'CC) (wrap (cdr as))))))))
  (dk-peel!)
  (slot acc) (bzg-def!) (bzg-nth!)
  (if (bzg-open?) (dk-lam-b!))
  (cond ((dk-head-is? rhs 'magnitude) (dk-cite! 'cc-magnitude-closed (cadr rhs)))
        (#t (dk-cc-type! rhs)))
  (if (bzg-open?) (rfl))
  (bzg-qed! name))
(bzg-value! 'cc-algebra-vadd 'VADD '(bzu bzv) '(+ bzu bzv))
(bzg-value! 'cc-algebra-vneg 'VNEG '(bzu) '(- bzu))
(bzg-value! 'cc-algebra-act 'ACT '(bzu bzv) '(* bzu bzv))
(bzg-value! 'cc-algebra-vnrm 'VNRM '(bzu) '(magnitude bzu))
(bzg-value! 'cc-algebra-vmul 'VMUL '(bzu bzv) '(* bzu bzv))
(bzg-value! 'cc-algebra-vstar 'VSTAR '(bzu) '(conjugate bzu))

;;; ---- Theorem 1.10 ---------------------------------------------------------------------------------
(define bzg-F '(VNB-LAMBDA bzaz_ CC ((ACT a) bzaz_ (VONE a))))
(define bzg-field '(FORALL y (IMPLIES (IN y (VEC a)) (IMPLIES (NOT (= y (VZERO a))) (IS-INVERTIBLE-EL a y)))))
(define bzg-onto (list 'FORALL 'y (list 'IMPLIES '(IN y (VEC a))
  (list 'FORSOME 'z (list 'AND '(IN z CC) (list '= (list bzg-F 'z) 'y))))))
(define bzg-inj (list 'FORALL 'z (list 'IMPLIES '(IN z CC) (list 'FORALL 'w (list 'IMPLIES '(IN w CC)
  (list 'IMPLIES (list '= (list bzg-F 'z) (list bzg-F 'w)) '(= z w)))))))
(define (bzg-vars ls) (map cadr (filter (lambda (h) (and (dk-head-is? h 'IN) (equal? (caddr h) 'CC))) ls)))
(define (bzg-beta!) (let loop ((k 0)) (if (and (< k 6) (bzg-open?) (dk-contains? (dk-goal) bzg-F)) (begin (dk-lam-b!) (loop (+ k 1))))))
(define (bzg-norm!) (if (bzg-open?) (dk-alg-norm! 'kal-uba 'a)))

(sp (make-wff (list 'FORALL 'a (list 'IMPLIES '(IS-UNITAL-BANACH-ALGEBRA a) (list 'IMPLIES bzg-field
  (list 'AND (list 'IS-ALG-HOM 'CC-ALGEBRA 'a bzg-F) (list 'AND bzg-onto bzg-inj)))))))
(dk-peel!)
(dk-cite! 'kal-uba-vone-in 'a)
(dk-cite! 'cc-is-set)
(dk-conj-close!
  (lambda ()
    (let ((g (dk-goal)))
      (cond
        ((dk-head-is? g 'IS-ALG-HOM)
         (mac 'is-alg-hom)
         (for-each (lambda (p) (if (dk-contains? (dk-goal) (car p)) (subst (dk-cite! (cadr p)))))
                   '(((VEC CC-ALGEBRA) cc-algebra-vec) ((VONE CC-ALGEBRA) cc-algebra-vone)))
         (dk-conj-close!
           (lambda ()
             (let ((h (dk-goal)))
               (cond
                 ((dk-head-is? h 'IN)                         ; F in FUN(CC, VEC a)
                  (dk-lam-type! (lambda () (let ((z (dk-di-var!))) (dk-cite! 'kal-uba-act-in 'a z '(VONE a)) (bzg-ass!)))))
                 ((dk-head-is? h '=)                          ; F(1) = 1
                  (dk-cc-type! 1) (bzg-beta!) (bzg-norm!))
                 (#t
                  (let* ((ls (dk-peel!)) (vs (bzg-vars ls)) (g2 (dk-goal)) (arg (cadr (cadr g2))) (op (car arg)))
                    (let ((rw (cond ((equal? op '(VADD CC-ALGEBRA)) 'cc-algebra-vadd)
                                    ((equal? op '(ACT CC-ALGEBRA)) 'cc-algebra-act)
                                    ((equal? op '(VMUL CC-ALGEBRA)) 'cc-algebra-vmul)
                                    (#t (error "bzg: unknown hom clause" (expression->string g2))))))
                      (let ((e (apply dk-cite! rw (cdr arg))))
                        (dk-cc-type! (caddr e))
                        (subst e))
                      (bzg-beta!)
                      (bzg-norm!))))))))
         (bzg-ass!))
        ((dk-head-is? g 'FORALL)
         (if (dk-contains? (cadr (caddr g)) 'VEC)
             ;; onto
             (let* ((ls (dk-peel!)) (y (cadr (car ls)))
                    (gm (dk-cite! 'gelfand-mazur 'a))
                    (ex (dk-apply! (if (dk-head-is? gm 'IMPLIES) (detach-with! gm (lambda () (bzg-ass!))) gm) y))
                    (z (dk-skolem! ex)))
               (dk-split-all!)
               (ew z)
               (dk-conj-close!
                 (lambda ()
                   (if (dk-asm? (dk-goal)) (bzg-ass!)
                       (begin (bzg-beta!) (subst (list '= y (list '(ACT a) z '(VONE a)))) (if (bzg-open?) (rfl)))))))
             ;; injective
             (let* ((ls (dk-peel!)) (vs (bzg-vars ls))
                    (e (dk-pick (lambda (h) (and (dk-head-is? h '=) (dk-contains? h bzg-F))) "F z = F w")))
               (dk-lam-b-h! e)
               (let ((e2 (dk-pick (lambda (h) (and (dk-head-is? h '=) (dk-contains? h 'ACT) (not (dk-contains? h bzg-F)))) "z1 = w1")))
                 (dk-cite! 'scalar-embedding-injective 'a (car vs) (cadr vs))
                 (bzg-ass!)))))
        (#t (error "bzg: unknown conjunct" (expression->string g)))))))
(bzg-qed! 'gelfand-mazur-iso)
