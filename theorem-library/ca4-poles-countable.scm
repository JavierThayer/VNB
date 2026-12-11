;;; ca4-poles-countable.scm -- Proposition 4.11 of the complex-analysis notes, the countable half
;;; (CA-4, 2026-11-07).
;;;
;;; Statement (notes 4.11): if f in M(U), then for any compact K subset U, f has only finitely many
;;; poles in K; in particular a meromorphic function has only countably many poles.
;;;
;;; The finite half is meromorphic-poles-finite-in-compact (ch4b-mero.scm): for S subset U with f
;;; holomorphic on U \ S and meromorphic at each point of S, S n K is finite for each compact K
;;; subset U.  Here:
;;;   (1) meromorphic-singular-set-countable: the same hypotheses give S countable.  S is the union of
;;;       the finite sets S n CC-EXHAUST(U, k), k in NN (cc-exhaust-covers, cc-exhaust-compact,
;;;       cc-exhaust-subset), hence countable (finite-implies-countable, countable-union-nn).
;;;   (2) meromorphic-on-countable-singular-set: f in M(U) (MEROMORPHIC-ON) admits a COUNTABLE set S of
;;;       exceptional points: S subset U, f holomorphic on U \ S, each point of S a removable singularity or
;;;       a pole.  Every pole of f lies in S, so the poles are countably many.
;;;
;;; Load window: after ch4b-mero (meromorphic-poles-finite-in-compact), ca5-function-spaces (CC-EXHAUST)
;;; and the theorem-library file proving cc-exhaust-covers / -compact / -subset, and primitive-uniform-limit
;;; (countable-union-nn).  No citer.

(define c4p-nf '(NF-METRIC-SPACE CC-NORMED-FIELD))
(define c4p-fam '(VNB-LAMBDA c4pk_ NN (INTERSECTION c4ps_ (CC-EXHAUST u c4pk_))))
(define (c4p-piece k) (list 'INTERSECTION 'c4ps_ (list 'CC-EXHAUST 'u k)))

(sp (make-wff (list 'FORALL 'u (list 'IMPLIES (list 'IS-OPEN c4p-nf 'u)
  (list 'FORALL 'c4ps_ (list 'IMPLIES '(SUBSET c4ps_ u)
    (list 'FORALL 'f (list 'IMPLIES '(HOLOMORPHIC-ON (DIFFERENCE u c4ps_) f)
      (list 'IMPLIES '(FORALL c4pe_ (IMPLIES (IN c4pe_ c4ps_) (IS-MEROMORPHIC-AT f c4pe_)))
        '(IS-COUNTABLE c4ps_))))))))))
(dk-peel!)
(fact 'cc-is-set)
(fact 'nn-is-set)
(dk-cite! 'cc-open-subset-cc 'u)
(fact 'subset-trans 'c4ps_ 'u 'CC)
(fact 'subclass-of-set-is-set 'c4ps_ 'CC)
(let ((iff (dk-cite! 'cc-ms-open-iff 'u)))
  (dk-have! '(IS-OPEN CC-MS u) (lambda () (keep iff (list 'IS-OPEN c4p-nf 'u)) (prop))))
;; each piece S n K_k is finite, hence countable
(dk-have! (list 'FORALL 'c4pj_ (list 'IMPLIES '(IN c4pj_ NN) (list 'IS-COUNTABLE (list c4p-fam 'c4pj_))))
  (lambda ()
    (let* ((k (dk-di-var!)) (leaf (proof-state-focus *ps*)) (kk (list 'CC-EXHAUST 'u k)) (pc (c4p-piece k)))
      (dk-lam-b!)
      (dk-cite! 'cc-exhaust-subset 'u k)
      (dk-cite! 'cc-exhaust-compact 'u k)
      (dk-cite! 'meromorphic-poles-finite-in-compact 'u 'c4ps_ 'f kk)
      (dk-have! (list 'IN pc 'SET) (lambda () (dk-have! (list 'OR '(IN c4ps_ SET) (list 'IN kk 'SET)) (lambda () (oi-l) (ass)))
                                              (fact 'intersection-set-closure 'c4ps_ kk) (ass)))
      (dk-cite! 'finite-implies-countable pc)
      (if (not (sequent-node-grounded? leaf)) (ass)))))
;; every point of S lies in some piece
(dk-have! (list 'FORALL 'c4py_ (list 'IMPLIES '(IN c4py_ c4ps_)
            (list 'FORSOME 'c4pj_ (list 'AND '(IN c4pj_ NN) (list 'IN 'c4py_ (list c4p-fam 'c4pj_))))))
  (lambda ()
    (let* ((y (dk-di-var!)) (leaf (proof-state-focus *ps*)))
      (fact 'subset-mem-fwd 'c4ps_ 'u y)
      (let* ((n (dk-skolem! (dk-cite! 'cc-exhaust-covers 'u y))) (kk (list 'CC-EXHAUST 'u n)))
        (ew n)
        (dk-conj-close!
          (lambda ()
            (if (dk-asm? (dk-goal)) (ass)
                (let ((lf (proof-state-focus *ps*)))
                  (dk-lam-b!)
                  (if (not (sequent-node-grounded? lf))
                      (let ((iff (dk-cite! 'intersection-membership 'c4ps_ kk y)))
                        (keep iff (list 'IN y 'c4ps_) (list 'IN y kk))
                        (prop)))))))))))
(dk-cite! 'countable-union-nn c4p-fam 'c4ps_)
(if (pair? (dk-open-leaves)) (ass))
(qed 'meromorphic-singular-set-countable)

(sp (make-wff (list 'FORALL 'u (list 'FORALL 'f (list 'IMPLIES '(MEROMORPHIC-ON u f)
  (list 'FORSOME 'c4ps_ (list 'AND '(SUBSET c4ps_ u) (list 'AND '(IS-COUNTABLE c4ps_)
    (list 'AND '(HOLOMORPHIC-ON (DIFFERENCE u c4ps_) f)
      '(FORALL c4px_ (IMPLIES (IN c4px_ c4ps_) (OR (IS-REMOVABLE-SINGULARITY f c4px_) (FORSOME c4pn_ (IS-POLE f c4px_ c4pn_))))))))))))))
(dk-peel!)
(let* ((iff (dk-cite! 'meromorphic-on 'u 'f)) (rhs (caddr iff)))
  (dk-have! rhs (lambda () (keep iff '(MEROMORPHIC-ON u f)) (prop)))
  (dk-split-all! (list (dk-ctx-form rhs)))
  (let* ((s (dk-skolem! (dk-pick (lambda (fm) (dk-head-is? fm 'FORSOME)) "the exceptional set")))
         (sing (dk-pick (lambda (fm) (and (dk-head-is? fm 'FORALL) (dk-contains? fm 'IS-POLE) (dk-contains? fm s))) "the singular points")))
    (dk-have! (list 'FORALL 'c4pe_ (list 'IMPLIES (list 'IN 'c4pe_ s) '(IS-MEROMORPHIC-AT f c4pe_)))
      (lambda ()
        (let* ((x (dk-di-var!)) (leaf (proof-state-focus *ps*)) (o (dk-apply! sing x)))
          (dk-or-each! o
            (lambda (d)
              (if (dk-head-is? d 'IS-REMOVABLE-SINGULARITY)
                  (dk-cite! 'removable-is-meromorphic-at 'f x)
                  (let ((n (dk-skolem! d))) (dk-cite! 'pole-is-meromorphic-at 'f x n)))
              (if (not (sequent-node-grounded? (proof-state-focus *ps*))) (ass)))))))
    (dk-cite! 'meromorphic-singular-set-countable 'u s 'f)
    (ew s)
    (dk-conj-close! (lambda () (ass)))))
(if (pair? (dk-open-leaves)) (ass))
(qed 'meromorphic-on-countable-singular-set)
