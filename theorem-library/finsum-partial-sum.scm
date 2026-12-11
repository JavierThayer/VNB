;;; theorem-library/finsum-partial-sum.scm -- FINSUM over a finite subset of CC as a
;;; complex partial sum along an enumeration (CA-8P, 2026-11-08; Corollary 8.13, owed
;;; lemma (c) of REPORT-8N section 3).
;;;
;;;   finsum-enum-partial-sum
;;;     For n in NN and a set T with CARD(T) = n and T subset CC there is
;;;     s in FUN(NN, CC) such that
;;;       (i)   s(k) in T for k in NN, k < n;
;;;       (ii)  s(j) = s(k) => j = k for j, k in NN below n;
;;;       (iii) every t in T is s(k) for some k in NN, k < n;
;;;       (iv)  for every g with g(t) in CC for t in T,
;;;             FINSUM(NORMED-FIELD-ADDITIVE-AG(CC-NORMED-FIELD), g, T)
;;;               = CC-SERIES-PARTIAL-SUM(k |-> g(s(k)), n).
;;;
;;; THE WITNESS.  s = (k |-> IF k in ORD-SEGMENT(n) THEN FIN-ENUM(T)(k) ELSE 0), FIN-ENUM(T)
;;; being the enumeration that FINSUM's own definition chooses.  So (iv) needs no
;;; reindexing: FINSUM unfolds to SUM-AG along ENUM-FAM(.., FIN-ENUM(T), n), the partial
;;; sum unfolds to SUM-AG along k |-> g(s(k)), and the two families agree on ORD-SEGMENT(n)
;;; (sum-ag-segment-congruence).  (i)-(iii) are fin-enum-is-bijection read through
;;; seg-mem-lt.  No induction is needed.
;;;
;;; LOAD WINDOW.  Floor: theorem-library/ch4b-residues (rt-cc-additive-ag-carr); the other
;;; citations load earlier (cc-series, rake-finsum-welldef, rake-finsum-laws, rake-fin-enum,
;;; ord-segment-arith, bijection-derived, subset-lemmas, ord-segment-nn-subset-proof).
;;; Ceiling: its citer, the ca8 Corollary 8.13 file (ca8-elliptic-quotient).
;;; Library: complex-analysis (CC-SERIES-PARTIAL-SUM, CC-NORMED-FIELD).

(define fps-ag '(NORMED-FIELD-ADDITIVE-AG CC-NORMED-FIELD))

(define fps-stmt
  (list 'FORALL 'fpn_ (list 'IMPLIES '(IN fpn_ NN)
   (list 'FORALL 'fpt_ (list 'IMPLIES '(IN fpt_ SET)
    (list 'IMPLIES '(= (CARD fpt_) fpn_)
     (list 'IMPLIES '(SUBSET fpt_ CC)
      (list 'FORSOME 'fps_
       (list 'AND '(IN fps_ (FUN NN CC))
        (list 'AND
         '(FORALL fpk_ (IMPLIES (IN fpk_ NN) (IMPLIES (< fpk_ fpn_) (IN (fps_ fpk_) fpt_))))
         (list 'AND
          '(FORALL fpj_ (IMPLIES (IN fpj_ NN) (FORALL fpk_ (IMPLIES (IN fpk_ NN)
             (IMPLIES (< fpj_ fpn_) (IMPLIES (< fpk_ fpn_)
               (IMPLIES (= (fps_ fpj_) (fps_ fpk_)) (= fpj_ fpk_))))))))
          (list 'AND
           '(FORALL fpu_ (IMPLIES (IN fpu_ fpt_)
              (FORSOME fpk_ (AND (IN fpk_ NN) (AND (< fpk_ fpn_) (= (fps_ fpk_) fpu_))))))
           (list 'FORALL 'fpg_
            (list 'IMPLIES '(FORALL fpu_ (IMPLIES (IN fpu_ fpt_) (IN (fpg_ fpu_) CC)))
             (list '= (list 'FINSUM fps-ag 'fpg_ 'fpt_)
                      '(CC-SERIES-PARTIAL-SUM (VNB-LAMBDA fpk_ NN (fpg_ (fps_ fpk_))) fpn_))))))))))))))))

(define (fps-head? f h) (and (pair? f) (eq? (car f) h)))

;; split the AND goal at the focus; return (LEFT-LEAF . RIGHT-LEAF), discriminated on goal.
(define (fps-split-goal!)
  (let* ((g (dk-goal))
         (l (cadr g)) (r (caddr g))
         (opened (dk-opened (lambda () (di))))
         (find (lambda (x)
                 (let ((m (filter (lambda (lf) (equal? (dk-goal-of lf) x)) opened)))
                   (if (not (= (length m) 1))
                       (error "fps-split-goal!: conjunct leaf not found" (expression->string x)))
                   (car m)))))
    (if (not (fps-head? g 'AND)) (error "fps-split-goal!: not an AND goal" (expression->string g)))
    (cons (find l) (find r))))

(define (fps-check! name)
  (if (not (proof-done? *ps*))
      (begin
        (display ";; fps: OPEN LEAVES before qed ") (display name) (newline)
        (for-each (lambda (l) (display ";;   ") (display (expression->string (dk-goal-of l))) (newline))
                  (dk-open-leaves))
        (error "fps: proof not complete" name))))

(sp (make-wff fps-stmt))
(define fps-landed (dk-peel!))
(define fps-n (cadr (dk-pick (lambda (f) (and (fps-head? f 'IN) (eq? (caddr f) 'NN))) "n in NN")))
(define fps-t (cadr (dk-pick (lambda (f) (and (fps-head? f 'IN) (eq? (caddr f) 'SET))) "T in SET")))
(define fps-c (list 'CARD fps-t))
(define fps-e (list 'FIN-ENUM fps-t))
(define fps-seg (list 'ORD-SEGMENT fps-c))

;; the structure facts the macetes and instantiations need
(fact 'cc-is-normed-field)
(fact 'normed-field-additive-ag-is-abelian-group 'CC-NORMED-FIELD)
(fact 'rt-cc-additive-ag-carr)

;; CARD(T) in NN, then n := CARD(T) in the goal
(dk-rewrite-h! (list 'IN fps-n 'NN) fps-n fps-c)
(subst (list '= fps-n fps-c))

;; the enumeration and its three properties
(dk-fact! 'fin-enum-is-bijection fps-t)
(dk-project! (list 'IN fps-e (list 'FUN fps-seg fps-t))
             (lambda () (mac-h 'bijection-membership-iff (list 'IN fps-e (list 'BIJECTION fps-seg fps-t)))))
(define fps-surj
  (dk-project! (list 'FORALL 'fpw_ (list 'IMPLIES (list 'IN 'fpw_ fps-t)
                     (list 'FORSOME 'fpz_ (list 'AND (list 'IN 'fpz_ fps-seg) (list '= (list fps-e 'fpz_) 'fpw_)))))
               (lambda () (mac-h 'bijection-membership-iff (list 'IN fps-e (list 'BIJECTION fps-seg fps-t))))))

;; k in ORD-SEGMENT(CARD T) from k in NN and k < CARD T (and conversely), by seg-mem-lt
(define (fps-seg! k)
  (dk-have! (list 'IN k fps-seg)
            (lambda () (dk-cite! 'seg-mem-lt fps-c k) (prop))))
(define (fps-lt! k)
  (dk-have! (list '< k fps-c)
            (lambda () (dk-cite! 'seg-mem-lt fps-c k) (prop))))

;; the witness
(define fps-s (list 'VNB-LAMBDA 'fpw_ 'NN (list 'IF (list 'IN 'fpw_ fps-seg) (list fps-e 'fpw_) 0)))
(define (fps-ift k) (list 'IF (list 'IN k fps-seg) (list fps-e k) 0))

;; the value law below the bound: forall k in NN, k < CARD T => s(k) = FIN-ENUM(T)(k)
(define fps-val
  (list 'FORALL 'fpv_ (list 'IMPLIES '(IN fpv_ NN) (list 'IMPLIES (list '< 'fpv_ fps-c)
     (list '= (list fps-s 'fpv_) (list fps-e 'fpv_))))))
(dk-have! fps-val
  (lambda ()
    (dk-peel!)
    (let ((k (cadr (cadr (dk-goal)))))
      (fps-seg! k)
      (dk-lam-b!)
      (dk-if-branch! #t (fps-ift k) #f (lambda () (rfl))))))

(ew fps-s)

;; ---- (FUN NN CC)
(define fps-c1 (fps-split-goal!))
(dk-focus! (car fps-c1))
(dk-lam-type!
 (lambda ()
   (dk-peel!)                             ; lam-t posts forall([w in NN], body(w) in CC)
   (let* ((ift (cadr (dk-goal))) (k (cadr (cadr ift))))
     (dk-case-if! ift
       (lambda (true? v)
         (if true?
             (begin (dk-cite! 'fun-apply-type-c fps-e fps-seg fps-t k)
                    (dk-cite! 'subset-mem-fwd fps-t 'CC (list fps-e k))
                    (ass))
             (begin (fact 'cc-zero-in) (ass))))))))

;; ---- (i)
(dk-focus! (cdr fps-c1))
(define fps-c2 (fps-split-goal!))
(dk-focus! (car fps-c2))
(dk-peel!)
(let ((k (cadr (cadr (dk-goal)))))      ; goal (IN (s k) T)
  (dk-apply! fps-val k)
  (subst (list '= (list fps-s k) (list fps-e k)))
  (fps-seg! k)
  (dk-cite! 'fun-apply-type-c fps-e fps-seg fps-t k)
  (ass))

;; ---- (ii)
(dk-focus! (cdr fps-c2))
(define fps-c3 (fps-split-goal!))
(dk-focus! (car fps-c3))
(dk-peel!)
(let* ((g (dk-goal)) (j (cadr g)) (k (caddr g))
       (h0 (list '= (list fps-s j) (list fps-s k))))
  (dk-apply! fps-val j)
  (dk-apply! fps-val k)
  (let* ((h1 (dk-rewrite-h! h0 (list fps-s j) (list fps-e j)))
         (h2 (dk-rewrite-h! (list '= (list fps-e j) (list fps-s k)) (list fps-s k) (list fps-e k))))
    (fps-seg! j)
    (fps-seg! k)
    (dk-cite! 'fin-enum-is-bijection fps-t)
    (dk-cite! 'bijection-injective fps-seg fps-t fps-e j k)
    (ass)))

;; ---- (iii)
(dk-focus! (cdr fps-c3))
(define fps-c4 (fps-split-goal!))
(dk-focus! (car fps-c4))
(define fps-l4 (dk-peel!))
(let* ((u (cadr (car (filter (lambda (f) (and (fps-head? f 'IN) (eq? (caddr f) fps-t))) fps-l4))))
       (ex (dk-apply! fps-surj u))
       (z  (dk-skolem! ex)))
  (dk-cite! 'ord-segment-nn-subset fps-c z)
  (fps-lt! z)
  (dk-apply! fps-val z)
  (ew z)
  (dk-conj-close!
   (lambda ()
     (if (fps-head? (dk-goal) '=)
         (begin (subst (list '= (list fps-s z) (list fps-e z))) (ass))
         (ass)))))

;; ---- (iv)
(dk-focus! (cdr fps-c4))
(define fps-l5 (dk-peel!))
(define fps-g (caddr (cadr (dk-goal))))   ; goal (= (FINSUM ag g T) (CC-SERIES-PARTIAL-SUM h C))
(define fps-F (cadr (dk-goal)))
(define fps-h (cadr (caddr (dk-goal))))
(define fps-ef (list 'VNB-LAMBDA 'i 'NN (list 'IF (list 'IN 'i fps-seg) (list fps-g (list fps-e 'i)) (list 'IDEN fps-ag))))
(define fps-sef (list 'SUM-AG fps-ag fps-ef fps-c))
(define fps-sh (list 'SUM-AG fps-ag fps-h fps-c))

;; the pointwise typing of g, restated into CARR(ag)
(define fps-hc (dk-rewrite-h! (car (filter (lambda (f) (fps-head? f 'FORALL)) fps-l5)) 'CC (list 'CARR fps-ag)))
;; FINSUM(ag, g, T) == SUM-AG along the unfolded ENUM-FAM
(dk-have! (list '== fps-F fps-sef) (lambda () (mac 'FINSUM) (mac 'ENUM-FAM) (qrfl)))
;; the partial sum is SUM-AG along h
(dk-cite! 'cc-series-partial-sum-unfold fps-h fps-c)
;; the two families agree on the segment
(define fps-agree
  (list 'FORALL 'fpi_ (list 'IMPLIES (list 'IN 'fpi_ fps-seg)
     (list '== (list fps-ef 'fpi_) (list fps-h 'fpi_)))))
(dk-have! fps-agree
  (lambda ()
    (dk-peel!)
    (let ((i (cadr (cadr (dk-goal)))))
      (dk-cite! 'ord-segment-nn-subset fps-c i)
      (dk-lam-b!)
      (dk-if-branch! #t (list 'IF (list 'IN i fps-seg) (list fps-g (list fps-e i)) (list 'IDEN fps-ag)) #f
        (lambda ()
          (dk-if-branch! #t (fps-ift i) #f (lambda () (qrfl))))))))
(dk-cite! 'sum-ag-segment-congruence fps-c fps-ag fps-ef fps-h)

;; SUM-AG(ag, h, CARD T) in CARR(ag): FINSUM is never certified DEFINED by a typing, so the
;; closing reflexivity is taken on the SUM-AG side
(dk-have! (list 'FORALL 'fpi_ (list 'IMPLIES (list 'IN 'fpi_ fps-seg) (list 'IN (list fps-h 'fpi_) (list 'CARR fps-ag))))
  (lambda ()
    (dk-peel!)
    (let ((i (cadr (cadr (dk-goal)))))
      (dk-cite! 'ord-segment-nn-subset fps-c i)
      (dk-lam-b!)
      (dk-if-branch! #t (fps-ift i) #f
        (lambda ()
          (dk-cite! 'fun-apply-type-c fps-e fps-seg fps-t i)
          (dk-apply! fps-hc (list fps-e i))
          (ass))))))
(dk-cite! 'sum-ag-type-ptwise fps-c fps-ag fps-h)

(subst (list '= fps-F fps-sef))
(subst (list '= fps-sef fps-sh))
(subst (list '= (caddr (dk-goal)) fps-sh))
(rfl)

(fps-check! 'finsum-enum-partial-sum)
(qed 'finsum-enum-partial-sum)
(topic! 'finsum-enum-partial-sum 'analysis)
(alias! 'finsum-enum-partial-sum "a finite sum over a subset of CC is a partial sum along an enumeration")
