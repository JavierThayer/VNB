;;; make-set-one.scm -- membership in a one-entry literal MAKE-SET: a in MAKE-SET(LIST a) (for a set a),
;;; and w in MAKE-SET(LIST a) => w = a.  Library: core.
;;; WIRE-1130, 2026-11-30.  cg-orth.scm (compact-groups) cited ms1-intro / ms1-cases of
;;; theorem-library/meta-core-laws.scm, which is in the META library, outside compact-groups' imports
;;; (library-gate).  The two proofs and the three helpers they use are COPIED from meta-core-laws.scm
;;; (unchanged text, under new theorem names) so that a core statement serves cg-orth.  Nothing asserted.
;;; 2026-12-01: this file loads just before meta-core-laws; ms1-intro / ms1-cases are retired there and
;;; META cites make-set-one-in / make-set-one-eq.  One name per statement.

;; ---- helpers copied from meta-core-laws.scm
(define (mc-ms-entry! a l)
  (mac 'make-set-membership)
  (dk-conj-close!
    (lambda ()
      (cond ((dk-asm? (dk-goal)) (ass))
            ((dk-head-is? (dk-goal) 'FORSOME)
             (let ((i (let loop ((k 1) (es (cdr l)))
                        (if (equal? (car es) a) k (loop (+ k 1) (cdr es))))))
               (ew i)
               (dk-conj-close!
                 (lambda ()
                   (let ((leaf (proof-state-focus *ps*)))   ; a reduction may close the leaf: no drift
                     (if (dk-contains? (dk-goal) 'NTH) (nth-r))
                     (if (and (not (sequent-node-grounded? leaf)) (dk-contains? (dk-goal) 'LENGTH)) (len-r))
                     (if (not (sequent-node-grounded? leaf))
                         (cond ((dk-asm? (dk-goal)) (ass))
                               ((and (dk-head-is? (dk-goal) '=) (equal? (cadr (dk-goal)) (caddr (dk-goal)))) (rfl))
                               (#t (arith)))))))))
            (#t (error "mc-ms-entry!: no route" (expression->string (dk-goal))))))))

;; (IN w (MAKE-SET L)) in context, L a literal list of N entries: land the index i, rewritten so
;; that (= (NTH i L) w) and i <= N are in context; return i.
(define (mc-ms-open! w l)
  (let* ((mem `(IN ,w (MAKE-SET ,l)))
         (iff (begin (fact 'make-set-membership w l) (iff-for mem)))
         (rhs (dk-meta-iff-r! iff))
         (parts (dk-split! rhs))
         (ex (find-first (lambda (f) (dk-head-is? f 'FORSOME)) parts))
         (i (dk-skolem! ex #t))
         (len `(LENGTH ,l)) (n (- (length l) 1)))
    (dk-have! `(= ,len ,n) (lambda () (len-r) (rfl)))
    (dk-rewrite-h! `(<= ,i ,len) len n)
    i))

;; with (= (NTH i L) w) in context and (= i j): land (= (NTH j L) w) reduced, i.e. (= e_j w)
(define (mc-ms-at! i j l w)
  (let ((f (dk-rewrite-h! `(= (NTH ,i ,l) ,w) i j)))
    (dk-nth-h! f)))

(sp (make-wff '(FORALL a (IMPLIES (IN a SET) (IN a (MAKE-SET (LIST a)))))))
(dk-peel!)
(mc-ms-entry! 'a '(LIST a))
(qed 'make-set-one-in)

(sp (make-wff '(FORALL a (FORALL w (IMPLIES (IN w (MAKE-SET (LIST a))) (= w a))))))
(dk-peel!)
(let ((i (mc-ms-open! 'w '(LIST a))))
  (dk-have! `(= ,i 1) (lambda () (dk-nn! `(<= 1 ,i) `(<= ,i 1))))
  (mc-ms-at! i 1 '(LIST a) 'w)
  (subst '(= w a)) (rfl))
(qed 'make-set-one-eq)
