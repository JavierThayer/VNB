;;; mhb-constructor.scm -- MEASURABLE HILBERT BUNDLES: THE CONSTRUCTOR.  A sequence of sections d of a family
;;; hh of Hilbert spaces over a measurable space (om, A), with measurable Gram functions <d_i | d_j> and total
;;; at every point, GENERATES a measurable Hilbert bundle: [om, A, hh, GEN-SECTIONS(om, A, hh, d)] satisfies
;;; Def. 10.1, and d is a generating sequence of it (Thayer, "Operadores", docs/th-main.pdf, ch. 10, s.10.1;
;;; PLAN-B B-3, first item).
;;; Agent CH10-W3A, 2026-12-22.  Library: operator-algebras.  Helper prefix cb5- (defines and binders).
;;;
;;; THE RESULTS
;;;   mhb-list-pts / -sigma / -fibre / -msect   the slots of a literal instance [om, A, hh, gam] (all four
;;;                                components sets) read off: PTS = om, SIGMA = A, FIBRE = hh, MSECT = gam;
;;;   gen-sections-generating-seq  (family level) d generates GEN-SECTIONS(om, A, hh, d): IS-GENERATING-SEQ;
;;;   mhb-of-generating-seq        THE CONSTRUCTOR: the instance [om, A, hh, GEN-SECTIONS(om, A, hh, d)] is a
;;;                                measurable Hilbert bundle;
;;;   mhb-of-generating-seq-pts / -sigma / -fibre / -msect   its four slots read off;
;;;   mhb-of-generating-seq-generating   d is a generating sequence of it (stated on its accessors).
;;;
;;; THE HYPOTHESES (family level, as CH10-B3's gen-sections-ip-measurable states them, plus the typing of the
;;; family): IS-SIGMA-ALGEBRA(om, A); hh in FUN(om, SET) (the FIBRE slot's typing: without it the tuple is
;;; not an instance); every hh(x), x in om, a Hilbert space; d in FUN(NN, FAMILY-SECTIONS(om, hh)); every
;;; SECT-IP(om, hh, d_i, d_j) complex measurable; d total at every point (IS-TOTAL-AT).
;;;
;;; THE PROOF.  The instance is unfolded by the structure's definition (the vocabulary's declare-structure:
;;; a LIST of the four slots, PTS SIGMA FIBRE MSECT); the slots are read off; then each conjunct:
;;; the typings (om, A, hh, Gamma sets; A in POWER(POWER om); hh in FUN(om, SET)); the carrier law
;;; Gamma within FAMILY-SECTIONS (gen-sections-membership); the sigma-algebra and Hilbert laws (hypotheses);
;;; the vector-space laws (CH10-B1's gen-sections-zero / -add / -cscale); law (i) (CH10-B3's
;;; gen-sections-ip-measurable); law (ii) (d itself, by gen-sections-generating-seq); the tuple in SET
;;; (dk-list-in-set!).
;;;
;;; NO MEASURE: measurability is with respect to A alone.  Cites the tree, CH10-B1 (mhb-basics,
;;; mhb-sections) and CH10-B3 (mhb-dimension); no theorem of library compact-groups.  No new vocabulary.

;;; ---------------------------------------------------------------------------------------------
;;; helpers (no proof step)

(define (cb5-st vars hyps body) (make-wff (dk-foralls vars (dk-curry hyps body))))
(define (cb5-all v dom body) (list 'FORALL v (list 'IMPLIES (list 'IN v dom) body)))
(define (cb5-show! tag)
  (display "\n--- CB5 ") (display tag) (display " GOAL: ") (display (expression->string (dk-goal))) (newline)
  (for-each (lambda (a) (display "      asm: ") (display (expression->string a)) (newline))
            (list-head (dk-asms) (min 40 (length (dk-asms))))))
(define (cb5-done! name)
  (if (not (proof-done? *ps*))
      (begin
        (display ";; cb5: OPEN LEAVES before qed ") (display name) (newline)
        (for-each (lambda (l)
                    (display ";;   GOAL ") (display (expression->string (dk-goal-of l))) (newline)
                    (for-each (lambda (a) (display ";;     | ") (display (expression->string a)) (newline))
                              (list-head (dk-asms-of l) (min 40 (length (dk-asms-of l))))))
                  (dk-open-leaves))))
  (qed name))
(define (cb5-open?) (not (sequent-node-grounded? (proof-state-focus *ps*))))
(define (cb5-close!)
  (cond ((not (cb5-open?)) #t)
        ((dk-asm? (dk-goal)) (ass))
        ((dk-head-is? (dk-goal) '==) (qrfl))
        ((and (dk-head-is? (dk-goal) '=) (equal? (cadr (dk-goal)) (caddr (dk-goal)))) (rfl))
        (#t (cb5-show! "close failed") (error "cb5-close!: cannot close" (expression->string (dk-goal))))))
(define (cb5-ass!) (if (cb5-open?) (cb5-close!)))
;;; the eigenvariables a peel landed with typing (IN v DOM)
(define (cb5-vars-of landed dom)
  (map cadr (filter (lambda (f) (and (dk-head-is? f 'IN) (symbol? (cadr f)) (equal? (caddr f) dom))) landed)))
;;; land f(x) in cod from f in FUN(dom, cod) and x in dom
(define (cb5-app! f dom cod x)
  (let ((t (list 'IN (list f x) cod)))
    (if (not (dk-asm? t)) (dk-cite! 'fun-apply-type-c f dom cod x))
    t))
;;; prove the conjunction CJ (its conjuncts by CLOSER) and land it, unless it is in context
(define (cb5-and-have! cj closer)
  (if (not (dk-asm? cj)) (dk-have! cj (lambda () (dk-conj-close! closer))))
  cj)

;;; ---------------------------------------------------------------------------------------------
;;; the terms and the hypotheses
(define cb5-FS '(FAMILY-SECTIONS cb5om_ cb5hh_))
(define cb5-G '(GEN-SECTIONS cb5om_ cb5ca_ cb5hh_ cb5d_))
(define cb5-inst (list 'LIST 'cb5om_ 'cb5ca_ 'cb5hh_ cb5-G))
(define cb5-hf (cb5-all 'cb5t_ 'cb5om_ '(IS-HILBERT-SPACE (cb5hh_ cb5t_))))
(define cb5-ddm (cb5-all 'cb5i_ 'NN (cb5-all 'cb5j_ 'NN
                  '(IS-COMPLEX-MEASURABLE-FN cb5om_ cb5ca_ (SECT-IP cb5om_ cb5hh_ (cb5d_ cb5i_) (cb5d_ cb5j_))))))
(define cb5-tot (cb5-all 'cb5x_ 'cb5om_ '(IS-TOTAL-AT cb5hh_ cb5d_ cb5x_)))
(define cb5-fam-hyps (list '(IS-SIGMA-ALGEBRA cb5om_ cb5ca_) '(IN cb5hh_ (FUN cb5om_ SET)) cb5-hf))
(define cb5-hyps (append cb5-fam-hyps (list (list 'IN 'cb5d_ (list 'FUN 'NN cb5-FS)) cb5-ddm cb5-tot)))
(define cb5-vars '(cb5om_ cb5ca_ cb5hh_ cb5d_))
(define cb5-dh (cb5-all 'cb5k_ 'NN (list 'IN '(cb5d_ cb5k_) cb5-FS)))

;;; om, A, hh in SET from the family hypotheses
(define (cb5-fam-sets!)
  (dk-cite! 'sigma-algebra-ambient-set 'cb5om_ 'cb5ca_)
  (dk-cite! 'sigma-algebra-in-power-power 'cb5om_ 'cb5ca_)
  (dk-cite! 'membership-implies-sethood 'cb5ca_ '(POWER (POWER cb5om_)))
  (dk-cite! 'membership-implies-sethood 'cb5hh_ '(FUN cb5om_ SET)))
;;; the above, Gamma in SET, and DH (every d_k a section)
(define (cb5-base!)
  (cb5-fam-sets!)
  (dk-cite! 'gen-sections-set 'cb5om_ 'cb5ca_ 'cb5hh_ 'cb5d_)
  (dk-have! cb5-dh
    (lambda () (let ((k (dk-di-var!))) (cb5-app! 'cb5d_ 'NN cb5-FS k) (cb5-ass!)))))

;;; =============================================================================================
;;; 1. THE SLOTS OF A LITERAL INSTANCE [om, A, hh, gam] (each component a set: the list doctrine)
(define cb5-lst '(LIST cb5om_ cb5ca_ cb5hh_ cb5gm_))
(define (cb5-list-readoff! name acc rhs)
  (sp (cb5-st '(cb5om_ cb5ca_ cb5hh_ cb5gm_) '((IN cb5om_ SET) (IN cb5ca_ SET) (IN cb5hh_ SET) (IN cb5gm_ SET))
              (list '== (list acc cb5-lst) rhs)))
  (dk-peel!)
  (slot acc)
  (if (cb5-open?) (nth-r))
  (cb5-ass!)
  (cb5-done! name))
(cb5-list-readoff! 'mhb-list-pts 'PTS 'cb5om_)
(cb5-list-readoff! 'mhb-list-sigma 'SIGMA 'cb5ca_)
(cb5-list-readoff! 'mhb-list-fibre 'FIBRE 'cb5hh_)
(cb5-list-readoff! 'mhb-list-msect 'MSECT 'cb5gm_)

;;; =============================================================================================
;;; 2. THE GENERATED SECTIONS ARE GENERATED BY d (family level)
(sp (cb5-st cb5-vars cb5-hyps (list 'IS-GENERATING-SEQ 'cb5om_ 'cb5ca_ 'cb5hh_ cb5-G 'cb5d_)))
(dk-peel!)
(cb5-base!)
;; d : NN -> Gamma
(dk-have! (list 'IN 'cb5d_ (list 'FUN 'NN cb5-G))
  (lambda ()
    (dk-iff-fwd! (dk-cite! 'fun-codomain-iff 'NN cb5-FS 'cb5d_))
    (let ((rng (cb5-all 'cb5k_ 'NN (list 'IN '(cb5d_ cb5k_) cb5-G))))
      (dk-have! rng
        (lambda ()
          (let* ((k (dk-di-var!)) (dk (list 'cb5d_ k))
                 (mc (cb5-all 'cb5j_ 'NN (list 'IS-COMPLEX-MEASURABLE-FN 'cb5om_ 'cb5ca_
                                               (list 'SECT-IP 'cb5om_ 'cb5hh_ dk '(cb5d_ cb5j_))))))
            (cb5-app! 'cb5d_ 'NN cb5-FS k)
            (dk-have! mc (lambda () (let ((j (dk-di-var!))) (dk-apply! cb5-ddm k j) (cb5-ass!))))
            (dk-have-and! (list 'IN dk cb5-FS) mc)
            (dk-iff-bwd! (dk-cite! 'gen-sections-membership 'cb5om_ 'cb5ca_ 'cb5hh_ 'cb5d_ dk))
            (cb5-ass!))))
      (dk-have-and! '(IN cb5d_ (FUN NN)) rng)
      (dk-iff-bwd! (dk-cite! 'fun-codomain-iff 'NN cb5-G 'cb5d_))
      (cb5-ass!))))
(let ((iff (dk-cite! 'is-generating-seq 'cb5om_ 'cb5ca_ 'cb5hh_ cb5-G 'cb5d_)))
  (cb5-and-have! (caddr iff) (lambda () (cb5-ass!)))
  (dk-iff-bwd! iff)
  (cb5-ass!))
(cb5-done! 'gen-sections-generating-seq)

;;; =============================================================================================
;;; 3. THE CONSTRUCTOR
(define (cb5-mhb-conj!)
  (let ((g (dk-goal)))
    (cond
      ((not (cb5-open?)) #t)
      ((dk-asm? g) (ass))
      ((and (dk-head-is? g '=) (dk-head-is? (cadr g) 'LENGTH))
       (len-r) (if (cb5-open?) (arith)))
      ((and (dk-head-is? g 'IN) (equal? (caddr g) 'SET) (dk-head-is? (cadr g) 'LIST))
       (dk-list-in-set!))
      ((and (dk-head-is? g 'IN) (equal? g (list 'IN cb5-G (list 'POWER cb5-FS))))
       (let ((iff (dk-cite! 'power-set-membership cb5-FS cb5-G)))
         (dk-have! (caddr iff)
           (lambda ()
             (dk-conj-close!
               (lambda ()
                 (if (dk-head-is? (dk-goal) 'FORALL)
                     (let ((z (dk-di-var!)))
                       (dk-cite! 'gen-sections-section 'cb5om_ 'cb5ca_ 'cb5hh_ 'cb5d_ z)
                       (cb5-ass!))
                     (cb5-ass!))))))
         (dk-iff-bwd! iff)
         (cb5-ass!)))
      ((and (dk-head-is? g 'IN) (dk-head-is? (cadr g) 'SECT-ZERO))
       (dk-cite! 'gen-sections-zero 'cb5om_ 'cb5ca_ 'cb5hh_ 'cb5d_) (cb5-ass!))
      ((and (dk-head-is? g 'FORSOME))
       (ew 'cb5d_)
       (dk-conj-close! cb5-mhb-conj!))
      ((dk-head-is? g 'FORALL)
       (let* ((pl (dk-peel!)) (g2 (dk-goal)) (zs (cb5-vars-of pl cb5-G)) (cs (cb5-vars-of pl 'CC)))
         (cond
           ((dk-asm? g2) (ass))
           ((dk-contains? g2 'SECT-ADD)
            (dk-cite! 'gen-sections-add 'cb5om_ 'cb5ca_ 'cb5hh_ 'cb5d_ (car zs) (cadr zs)) (cb5-ass!))
           ((dk-contains? g2 'SECT-CSCALE)
            (dk-cite! 'gen-sections-cscale 'cb5om_ 'cb5ca_ 'cb5hh_ 'cb5d_ (car cs) (car zs)) (cb5-ass!))
           ((dk-head-is? g2 'IS-COMPLEX-MEASURABLE-FN)
            (dk-cite! 'gen-sections-ip-measurable 'cb5om_ 'cb5ca_ 'cb5hh_ 'cb5d_ (car zs) (cadr zs)) (cb5-ass!))
           (#t (cb5-show! "unexpected universal conjunct") (error "cb5-mhb-conj!: unexpected" (expression->string g2))))))
      (#t (cb5-show! "unexpected conjunct") (error "cb5-mhb-conj!: unexpected" (expression->string g))))))

(sp (cb5-st cb5-vars cb5-hyps (list 'IS-MEASURABLE-HILBERT-BUNDLE cb5-inst)))
(dk-peel!)
(cb5-base!)
(dk-cite! 'sigma-algebra-in-power-power 'cb5om_ 'cb5ca_)
(dk-cite! 'gen-sections-generating-seq 'cb5om_ 'cb5ca_ 'cb5hh_ 'cb5d_)
(dk-cite! 'generating-seq-fun 'cb5om_ 'cb5ca_ 'cb5hh_ cb5-G 'cb5d_)
(mac 'IS-MEASURABLE-HILBERT-BUNDLE)
(for-each (lambda (thm)
            (let ((e (dk-cite! thm 'cb5om_ 'cb5ca_ 'cb5hh_ cb5-G)))
              (subst (list '= (cadr e) (caddr e)))))
          '(mhb-list-pts mhb-list-sigma mhb-list-fibre mhb-list-msect))
(dk-conj-close! cb5-mhb-conj!)
(cb5-done! 'mhb-of-generating-seq)

;;; its four slots, under the family hypotheses only
(define (cb5-gen-readoff! name thm rhs)
  (sp (cb5-st cb5-vars cb5-fam-hyps (list '== (list (cadr (assq thm '((mhb-list-pts PTS) (mhb-list-sigma SIGMA)
                                                                         (mhb-list-fibre FIBRE) (mhb-list-msect MSECT))))
                                                    cb5-inst)
                                         rhs)))
  (dk-peel!)
  (cb5-fam-sets!)
  (dk-cite! 'gen-sections-set 'cb5om_ 'cb5ca_ 'cb5hh_ 'cb5d_)
  (dk-cite! thm 'cb5om_ 'cb5ca_ 'cb5hh_ cb5-G)
  (cb5-ass!)
  (cb5-done! name))
(cb5-gen-readoff! 'mhb-of-generating-seq-pts 'mhb-list-pts 'cb5om_)
(cb5-gen-readoff! 'mhb-of-generating-seq-sigma 'mhb-list-sigma 'cb5ca_)
(cb5-gen-readoff! 'mhb-of-generating-seq-fibre 'mhb-list-fibre 'cb5hh_)
(cb5-gen-readoff! 'mhb-of-generating-seq-msect 'mhb-list-msect cb5-G)

;;; d generates it, on its accessors
(sp (cb5-st cb5-vars cb5-hyps
      (list 'IS-GENERATING-SEQ (list 'PTS cb5-inst) (list 'SIGMA cb5-inst) (list 'FIBRE cb5-inst) (list 'MSECT cb5-inst) 'cb5d_)))
(dk-peel!)
(for-each (lambda (thm)
            (let ((e (dk-cite! thm 'cb5om_ 'cb5ca_ 'cb5hh_ 'cb5d_)))
              (subst (list '= (cadr e) (caddr e)))))
          '(mhb-of-generating-seq-pts mhb-of-generating-seq-sigma mhb-of-generating-seq-fibre mhb-of-generating-seq-msect))
(dk-cite! 'gen-sections-generating-seq 'cb5om_ 'cb5ca_ 'cb5hh_ 'cb5d_)
(cb5-ass!)
(cb5-done! 'mhb-of-generating-seq-generating)
