;;; partial-b2a-tvsa16.scm -- topological-vector-spaces Proposition A.16 (PARTIAL-B2a, 2026-12-12).
;;; All PROVEN modulo 0.
;;;
;;; The notes (topological-vector-spaces, Proposition A.16): if X is a locally compact metric
;;; space that is a countable union of compact sets, then C(X) with uniform convergence on
;;; compacta is metrizable.  The tree had it for X locally compact and SEPARABLE
;;; (ms-cc-cont-fns-frechet-exists, loc1-frechet.scm).  A sigma-compact metric space with a
;;; point is separable (sigma-compact-separable), which gives the notes' hypothesis:
;;;
;;;   ms-cc-cont-fns-frechet-sigma-compact -- X locally compact, sigma-compact, nonempty: some
;;;     compact exhaustion kk makes (C(X), the sup seminorms on the kk(n)) a Frechet space;
;;;   ms-cc-cont-fns-metrizable -- for that kk, FR-METRIC-SPACE of the seminorms is a metric
;;;     space on C(X) whose convergent sequences are exactly the sequences converging
;;;     uniformly on compacta (frm-converges-iff, cpt-sup-seminorms-conv-iff);
;;;   ms-rr-cont-fns-metrizable -- the same for the REAL-valued continuous functions, as the
;;;     subspace of that metric space (subspace-converges-to).
;;;
;;; C(X) is MS-CC-CONT-FNS(X), the continuous complex functions; the real-valued ones are the
;;; members of it with real values (continuity into CC-MS of a real-valued function is
;;; continuity into RR, the distances agreeing).  X NONEMPTY: separability in the tree asks for
;;; a dense SEQUENCE, so the empty space is not separable; for X empty, C(X) has one point.
;;;
;;; Helper prefix: pb2t-.  LOAD WINDOW: after theorem-library/loc1-frechet (and mbk-bridge,
;;; frechet-metric, which load earlier).  Library: complex-analysis (as loc1-frechet).

(define (pb2t-done?) (sequent-node-grounded? (proof-state-focus *ps*)))
(define (pb2t-ass!) (if (not (pb2t-done?)) (dk-ass!)))
(define (pb2t-qed! name)
  (if (not (proof-done? *ps*))
      (begin
        (display "\n*** partial-b2a-tvsa16: ") (display name) (display " did NOT close.  Open goals:\n")
        (for-each (lambda (l) (display "   GOAL: ") (display (expression->string (dk-goal-of l))) (newline))
                  (dk-open-leaves))))
  (qed name)
  (topic! name 'analysis))

(define pb2t-V '(MS-CC-CONT-FNS s))
(define pb2t-M '(CC-FN-MODULE (PTS s) (MS-CC-CONT-FNS s)))
(define pb2t-FAM '(CPT-SUP-SEMINORMS s kk))
(define pb2t-FRM (list 'FR-METRIC-SPACE pb2t-M pb2t-FAM))
(define pb2t-hyps '((IS-LOCALLY-COMPACT s) (IS-SIGMA-COMPACT s) (FORSOME pbx_ (IN pbx_ (PTS s)))))
(define (pb2t-stmt concl)
  (list 'FORALL 's (dk-curry pb2t-hyps concl)))

;;; ---- the Frechet structure --------------------------------------------------------------------
(sp (make-wff (pb2t-stmt (list 'FORSOME 'kk (list 'AND '(IS-COMPACT-EXHAUSTION s kk)
                  (list 'IS-FRECHET-STRUCTURE 'CC-NORMED-FIELD pb2t-M pb2t-FAM))))))
(dk-peel!)
(dk-cite! 'sigma-compact-separable 's)
(dk-cite! 'ms-cc-cont-fns-frechet-exists 's)
(pb2t-ass!)
(pb2t-qed! 'ms-cc-cont-fns-frechet-sigma-compact)

;;; ---- metrizable: the Frechet metric has the convergence of uniform convergence on compacta ----
(define pb2t-conv
  (list 'FORALL 'sq (list 'IMPLIES (list 'IN 'sq (list 'FUN 'NN pb2t-V))
    (list 'FORALL 'f (list 'IMPLIES (list 'IN 'f pb2t-V)
      (list 'IFF (list 'CONVERGES-TO pb2t-FRM 'sq 'f) '(MS-UNIF-ON-COMPACTA s CC-MS sq f)))))))
(sp (make-wff (pb2t-stmt (list 'FORSOME 'kk (list 'AND '(IS-COMPACT-EXHAUSTION s kk)
                  (list 'AND (list 'IS-FRECHET-STRUCTURE 'CC-NORMED-FIELD pb2t-M pb2t-FAM)
                    (list 'AND (list 'IS-METRIC-SPACE pb2t-FRM) pb2t-conv)))))))
(dk-peel!)
(let* ((kx (dk-skolem! (dk-cite! 'ms-cc-cont-fns-frechet-sigma-compact 's)))
       (fam (list 'CPT-SUP-SEMINORMS 's kx)))
  (dk-split-all!)
  (let ((fr (dk-pick (lambda (f) (dk-head-is? f 'IS-FRECHET-STRUCTURE)) "Frechet")))
    (dk-have! (list 'IS-SEMINORM-FAMILY 'CC-NORMED-FIELD pb2t-M fam)
      (lambda () (mac-h 'IS-FRECHET-STRUCTURE fr) (dk-split-all!) (pb2t-ass!))))
  (dk-cite! 'frm-metric-space-is-metric-space 'CC-NORMED-FIELD pb2t-M fam)
  (dk-have! '(IS-METRIC-SPACE s)
    (lambda () (mac-h 'IS-LOCALLY-COMPACT '(IS-LOCALLY-COMPACT s)) (dk-split-all!) (pb2t-ass!)))
  (dk-cite! 'ms-pts-is-set 's)
  (dk-cite! 'ms-cc-cont-fns-is-set 's)
  (dk-cite! 'cc-fn-module-vec '(PTS s) pb2t-V)
  (ew kx)
  (dk-conj-close!
    (lambda ()
      (cond ((pb2t-done?) #t)
            ((dk-head-is? (dk-goal) 'FORALL)
             (let* ((xs (map cadr (filter (lambda (f) (and (dk-head-is? f 'IN) (symbol? (cadr f)))) (dk-peel!))))
                    (sq (car xs)) (f (cadr xs)))
               (dk-have! (list 'IN sq (list 'FUN 'NN (list 'VEC pb2t-M)))
                 (lambda () (subst (list '== (list 'VEC pb2t-M) pb2t-V)) (pb2t-ass!)))
               (dk-have! (list 'IN f (list 'VEC pb2t-M))
                 (lambda () (subst (list '== (list 'VEC pb2t-M) pb2t-V)) (pb2t-ass!)))
               (let* ((i1 (dk-cite! 'frm-converges-iff 'CC-NORMED-FIELD pb2t-M fam sq f))
                      (i2 (dk-cite! 'cpt-sup-seminorms-conv-iff 's kx sq f)))
                 (dk-only! i1 i2)
                 (prop))))
            (#t (pb2t-ass!))))))
(pb2t-qed! 'ms-cc-cont-fns-metrizable)

;;; ---- the real-valued continuous functions, as a subspace ---------------------------------------
(define pb2t-RC '(SEP rcf_ (MS-CC-CONT-FNS s) (FORALL rcx_ (IMPLIES (IN rcx_ (PTS s)) (IN (rcf_ rcx_) RR)))))
(define (pb2t-SUB frm) (list 'SUBSPACE-MS frm pb2t-RC))
(sp (make-wff (pb2t-stmt (list 'FORSOME 'kk (list 'AND '(IS-COMPACT-EXHAUSTION s kk)
  (list 'AND (list 'IS-METRIC-SPACE (pb2t-SUB pb2t-FRM))
    (list 'FORALL 'sq (list 'IMPLIES (list 'IN 'sq (list 'FUN 'NN pb2t-RC))
      (list 'FORALL 'f (list 'IMPLIES (list 'IN 'f pb2t-RC)
        (list 'IFF (list 'CONVERGES-TO (pb2t-SUB pb2t-FRM) 'sq 'f) '(MS-UNIF-ON-COMPACTA s CC-MS sq f))))))))))))
(dk-peel!)
(let* ((kx (dk-skolem! (dk-cite! 'ms-cc-cont-fns-metrizable 's)))
       (fam (list 'CPT-SUP-SEMINORMS 's kx))
       (frm (list 'FR-METRIC-SPACE pb2t-M fam))
       (sub (pb2t-SUB frm)))
  (dk-split-all!)
  (let ((fr (dk-pick (lambda (f) (dk-head-is? f 'IS-FRECHET-STRUCTURE)) "Frechet")))
    (dk-have! (list 'IS-SEMINORM-FAMILY 'CC-NORMED-FIELD pb2t-M fam)
      (lambda () (mac-h 'IS-FRECHET-STRUCTURE fr) (dk-split-all!) (pb2t-ass!))))
  (dk-have! '(IS-METRIC-SPACE s)
    (lambda () (mac-h 'IS-LOCALLY-COMPACT '(IS-LOCALLY-COMPACT s)) (dk-split-all!) (pb2t-ass!)))
  (dk-cite! 'ms-pts-is-set 's)
  (dk-cite! 'ms-cc-cont-fns-is-set 's)
  (dk-cite! 'cc-fn-module-vec '(PTS s) pb2t-V)
  (dk-cite! 'frm-metric-space-pts 'CC-NORMED-FIELD pb2t-M fam)
  (dk-have! (list 'SUBSET pb2t-RC pb2t-V)
    (lambda () (mac 'subset-def) (di)
               (sep-me (dk-pick (lambda (z) (and (dk-head-is? z 'IN) (equal? (caddr z) pb2t-RC))) "member"))
               (pb2t-ass!)))
  (dk-have! (list 'SUBSET pb2t-RC (list 'PTS frm))
    (lambda () (subst (list '== (list 'PTS frm) (list 'VEC pb2t-M)))
               (subst (list '== (list 'VEC pb2t-M) pb2t-V))
               (pb2t-ass!)))
  (dk-cite! 'subspace-is-metric-space frm pb2t-RC)
  (let ((cl (dk-pick (lambda (f) (and (dk-head-is? f 'FORALL) (dk-contains? f 'MS-UNIF-ON-COMPACTA))) "conv clause")))
    (ew kx)
    (dk-conj-close!
      (lambda ()
        (cond ((pb2t-done?) #t)
              ((dk-head-is? (dk-goal) 'FORALL)
               (let* ((xs (map cadr (filter (lambda (f) (and (dk-head-is? f 'IN) (symbol? (cadr f)))) (dk-peel!))))
                      (sq (car xs)) (f (cadr xs)))
                 (dk-cite! 'fun-codomain-superset sq 'NN pb2t-RC pb2t-V)
                 (dk-cite! 'subset-mem-fwd pb2t-RC pb2t-V f)
                 (let* ((i1 (dk-cite! 'subspace-converges-to frm pb2t-RC sq f))
                        (i2 (dk-apply! cl sq f)))
                   (dk-only! i1 i2)
                   (prop))))
              (#t (pb2t-ass!)))))))
(pb2t-qed! 'ms-rr-cont-fns-metrizable)
