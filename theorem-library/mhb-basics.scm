;;; mhb-basics.scm -- MEASURABLE HILBERT BUNDLES, the basics: Thayer, "Operadores" (docs/th-main.pdf),
;;; section 10.1, Def. 10.1, Obs. 10.2, the easy items of Ex. 10.5.  Phase B, bundle B-1
;;; (scratchpad/ch10-1221/PLAN-B.md).  Agent CH10-B1, 2026-12-21.  Every theorem proven modulo 0.
;;; Library: operator-algebras.  Vocabulary: structure-library/mhb-vocab.scm.
;;; Helper prefix mb1- (top-level defines); bound names mb1*_.
;;;
;;; NO MEASURE (the user, 2026-12-21): section 10.1 lives on a measurable space (X, A) only.  Sections are
;;; equal when equal at every point; measurability is IS-COMPLEX-MEASURABLE-FN(X, A, f).
;;;
;;; WHAT IS HERE.
;;;   1. value and unfold lemmas of the functoids (mac-h cannot open a functoid by name);
;;;   2. projections of the structure, of a generating sequence, of the frames, of a homomorphism;
;;;   3. sethood: FAMILY-SECTIONS and GEN-SECTIONS over a set are sets; the fibres of CANON-FAMILY and
;;;      MHB-DSUM-FAMILY are Hilbert spaces; the components of CANON-BUNDLE and MHB-DSUM are sets, and their
;;;      PTS / SIGMA / FIBRE / MSECT slots read off (Ex. 10.3, Ex. 10.5).
;;; The section algebra, Obs. 10.2 and the homomorphism items of Ex. 10.5 are in theorem-library/mhb-sections.
;;;
;;; LOAD WINDOW: at the end of the theorem-library list (after coulomb-potential), as the brief places it:
;;; mhb-sections, which follows this file, cites complex-measurable-add / -mul / -const-fn, which load late.
;;; Flushes the view typing at its head (MHB-BASE, queued by structure-library/mhb-vocab); harmless when
;;; an earlier file (hilbert-dim) has flushed it already.

(view-typing-flush!)

;;; ==================================================================================================
;;; HELPERS
(define (mb1-done?) (sequent-node-grounded? (proof-state-focus *ps*)))
(define (mb1-show-open name)
  (display "\n*** mhb-basics: ") (display name) (display " did NOT close.  Open goals:\n")
  (for-each (lambda (l)
              (display "   GOAL: ") (display (expression->string (dk-goal-of l))) (newline)
              (for-each (lambda (a) (display "      asm: ") (display (expression->string a)) (newline))
                        (list-head (dk-asms-of l) (min 30 (length (dk-asms-of l))))))
            (dk-open-leaves)))
(define (mb1-qed! name)
  (if (not (proof-done? *ps*)) (mb1-show-open name))
  (qed name))
(define (mb1-close!)
  (cond ((mb1-done?) #t)
        ((dk-head-is? (dk-goal) '==) (if (dk-ctx-form (dk-goal)) (ass) (qrfl)))
        ((and (dk-head-is? (dk-goal) '=) (not (dk-ctx-form (dk-goal)))) (rfl))
        (#t (ass))))
(define (mb1-ctx f) (or (dk-ctx-form f) (error "mb1-ctx: not in context" (expression->string f))))
(define (mb1-sp vars hyps concl) (sp (make-wff (dk-foralls vars (dk-curry hyps concl)))))
(define (mb1-all v dom body) (list 'FORALL v (list 'IMPLIES (list 'IN v dom) body)))
;;; the assumption satisfying PRED, or an error naming TAG
(define (mb1-asm tag pred)
  (or (find-first pred (dk-asms)) (error "mb1-asm: nothing in context for" tag)))
;;; the universal in context whose body contains every term of TERMS
(define (mb1-forall-with . terms)
  (mb1-asm terms (lambda (f) (and (dk-head-is? f 'FORALL) (every (lambda (t) (dk-contains? f t)) terms)))))

;;; ==================================================================================================
;;; 1. VALUE AND UNFOLD LEMMAS.  Each is the functoid's definition read at a point (beta at a typed
;;; argument) or as an equation, so that it can be cited and fired by `subst' / `mac-h'.

;;; <xi | eta>_{H(*)} at x
(mb1-sp '(mb1om_ mb1hh_ mb1xi_ mb1et_ mb1x_) '((IN mb1x_ mb1om_))
  '(== ((SECT-IP mb1om_ mb1hh_ mb1xi_ mb1et_) mb1x_) ((IP (mb1hh_ mb1x_)) (mb1xi_ mb1x_) (mb1et_ mb1x_))))
(dk-peel!) (mac 'SECT-IP) (dk-lam-b!) (mb1-close!)
(mb1-qed! 'sect-ip-value)

(mb1-sp '(mb1om_ mb1hh_ mb1x_) '((IN mb1x_ mb1om_))
  '(== ((SECT-ZERO mb1om_ mb1hh_) mb1x_) (VZERO (mb1hh_ mb1x_))))
(dk-peel!) (mac 'SECT-ZERO) (dk-lam-b!) (mb1-close!)
(mb1-qed! 'sect-zero-value)

(mb1-sp '(mb1om_ mb1hh_ mb1xi_ mb1et_ mb1x_) '((IN mb1x_ mb1om_))
  '(== ((SECT-ADD mb1om_ mb1hh_ mb1xi_ mb1et_) mb1x_) ((VADD (mb1hh_ mb1x_)) (mb1xi_ mb1x_) (mb1et_ mb1x_))))
(dk-peel!) (mac 'SECT-ADD) (dk-lam-b!) (mb1-close!)
(mb1-qed! 'sect-add-value)

(mb1-sp '(mb1om_ mb1hh_ mb1c_ mb1xi_ mb1x_) '((IN mb1x_ mb1om_))
  '(== ((SECT-CSCALE mb1om_ mb1hh_ mb1c_ mb1xi_) mb1x_) ((ACT (mb1hh_ mb1x_)) mb1c_ (mb1xi_ mb1x_))))
(dk-peel!) (mac 'SECT-CSCALE) (dk-lam-b!) (mb1-close!)
(mb1-qed! 'sect-cscale-value)

(mb1-sp '(mb1om_ mb1hh_ mb1f_ mb1xi_ mb1x_) '((IN mb1x_ mb1om_))
  '(== ((SECT-SCALE mb1om_ mb1hh_ mb1f_ mb1xi_) mb1x_) ((ACT (mb1hh_ mb1x_)) (mb1f_ mb1x_) (mb1xi_ mb1x_))))
(dk-peel!) (mac 'SECT-SCALE) (dk-lam-b!) (mb1-close!)
(mb1-qed! 'sect-scale-value)

(mb1-sp '(mb1om_ mb1tt_ mb1xi_ mb1x_) '((IN mb1x_ mb1om_))
  '(== ((SECT-APPLY mb1om_ mb1tt_ mb1xi_) mb1x_) ((mb1tt_ mb1x_) (mb1xi_ mb1x_))))
(dk-peel!) (mac 'SECT-APPLY) (dk-lam-b!) (mb1-close!)
(mb1-qed! 'sect-apply-value)

;;; (e_k(x))_k at k
(mb1-sp '(mb1e_ mb1x_ mb1k_) '((IN mb1k_ NN))
  '(== ((FRAME-AT mb1e_ mb1x_) mb1k_) ((mb1e_ mb1k_) mb1x_)))
(dk-peel!) (mac 'FRAME-AT) (dk-lam-b!) (mb1-close!)
(mb1-qed! 'frame-at-value)

;;; f(*) at x, and applied to a vector of H(x)
(mb1-sp '(mb1om_ mb1hh_ mb1f_ mb1x_) '((IN mb1x_ mb1om_))
  '(== ((MULT-FAMILY mb1om_ mb1hh_ mb1f_) mb1x_)
       (VNB-LAMBDA mb1v_ (VEC (mb1hh_ mb1x_)) ((ACT (mb1hh_ mb1x_)) (mb1f_ mb1x_) mb1v_))))
(dk-peel!) (mac 'MULT-FAMILY) (dk-lam-b!) (mb1-close!)
(mb1-qed! 'mult-family-value)

(mb1-sp '(mb1om_ mb1hh_ mb1f_ mb1x_ mb1v_) '((IN mb1x_ mb1om_) (IN mb1v_ (VEC (mb1hh_ mb1x_))))
  '(== (((MULT-FAMILY mb1om_ mb1hh_ mb1f_) mb1x_) mb1v_) ((ACT (mb1hh_ mb1x_)) (mb1f_ mb1x_) mb1v_)))
(dk-peel!) (mac 'MULT-FAMILY) (dk-lam-b!) (mb1-close!)
(mb1-qed! 'mult-family-apply)

;;; the canonical family at a point (the frame's values are B-5's: beta at k owes the sethood of the inner lambda)
(mb1-sp '(mb1om_ mb1dm_ mb1x_) '((IN mb1x_ mb1om_))
  '(== ((CANON-FAMILY mb1om_ mb1dm_) mb1x_) (ELL2 (mb1dm_ mb1x_))))
(dk-peel!) (mac 'CANON-FAMILY) (dk-lam-b!) (mb1-close!)
(mb1-qed! 'canon-family-value)


;;; membership in the sections and in the generated sections
(law! 'family-sections-membership
  '(FORALL mb1om_ (FORALL mb1hh_ (FORALL mb1z_
     (IFF (IN mb1z_ (FAMILY-SECTIONS mb1om_ mb1hh_))
          (AND (IN mb1z_ (FUN mb1om_ (HSD-UNION mb1om_ mb1hh_)))
               (FORALL mb1s_ (IMPLIES (IN mb1s_ mb1om_) (IN (mb1z_ mb1s_) (VEC (mb1hh_ mb1s_))))))))))
  (lambda () (law-sep! 'FAMILY-SECTIONS)))

(law! 'gen-sections-membership
  '(FORALL mb1om_ (FORALL mb1ca_ (FORALL mb1hh_ (FORALL mb1d_ (FORALL mb1z_
     (IFF (IN mb1z_ (GEN-SECTIONS mb1om_ mb1ca_ mb1hh_ mb1d_))
          (AND (IN mb1z_ (FAMILY-SECTIONS mb1om_ mb1hh_))
               (FORALL mb1k_ (IMPLIES (IN mb1k_ NN)
                 (IS-COMPLEX-MEASURABLE-FN mb1om_ mb1ca_ (SECT-IP mb1om_ mb1hh_ mb1z_ (mb1d_ mb1k_))))))))))))
  (lambda () (law-sep! 'GEN-SECTIONS)))

;;; unfolds, for mac-h
(mb1-sp '(mb1om_ mb1hh_ mb1xi_ mb1et_) '()
  '(== (SECT-IP mb1om_ mb1hh_ mb1xi_ mb1et_) (VNB-LAMBDA mb1x_ mb1om_ ((IP (mb1hh_ mb1x_)) (mb1xi_ mb1x_) (mb1et_ mb1x_)))))
(dk-peel!) (mac 'SECT-IP) (mb1-close!)
(mb1-qed! 'sect-ip-unfold)

(mb1-sp '(mb1h_) '() '(== (MHB-BASE mb1h_) (LIST (PTS mb1h_) (SIGMA mb1h_))))
(dk-peel!) (mac 'MHB-BASE) (mb1-close!)
(mb1-qed! 'mhb-base-unfold)

(mb1-sp '(mb1om_ mb1ca_ mb1dm_) '()
  '(== (CANON-BUNDLE mb1om_ mb1ca_ mb1dm_)
       (LIST mb1om_ mb1ca_ (CANON-FAMILY mb1om_ mb1dm_)
             (GEN-SECTIONS mb1om_ mb1ca_ (CANON-FAMILY mb1om_ mb1dm_) (CANON-FRAME mb1om_ mb1dm_)))))
(dk-peel!) (mac 'CANON-BUNDLE) (mb1-close!)
(mb1-qed! 'canon-bundle-unfold)

(mb1-sp '(mb1h_ mb1y_) '()
  '(== (MHB-RESTRICT mb1h_ mb1y_)
       (LIST (PTS mb1h_) (SIGMA mb1h_)
             (VNB-LAMBDA mb1x_ (PTS mb1h_)
               (IF (IN mb1x_ mb1y_)
                   ((FIBRE mb1h_) mb1x_)
                   (SUB-CIPS ((FIBRE mb1h_) mb1x_) (SINGLETON (VZERO ((FIBRE mb1h_) mb1x_))))))
             (SEP mb1z_ (MSECT mb1h_)
               (FORALL mb1x_ (IMPLIES (IN mb1x_ (PTS mb1h_))
                 (IMPLIES (NOT (IN mb1x_ mb1y_)) (= (mb1z_ mb1x_) (VZERO ((FIBRE mb1h_) mb1x_))))))))))
(dk-peel!) (mac 'MHB-RESTRICT) (mb1-close!)
(mb1-qed! 'mhb-restrict-unfold)

(mb1-sp '(mb1om_ mb1ca_ mb1ix_ mb1bs_) '()
  '(== (MHB-DSUM mb1om_ mb1ca_ mb1ix_ mb1bs_)
       (LIST mb1om_ mb1ca_ (MHB-DSUM-FAMILY mb1om_ mb1ix_ mb1bs_)
             (SEP mb1z_ (FAMILY-SECTIONS mb1om_ (MHB-DSUM-FAMILY mb1om_ mb1ix_ mb1bs_))
               (FORALL mb1i_ (IMPLIES (IN mb1i_ mb1ix_)
                 (IN (VNB-LAMBDA mb1x_ mb1om_ ((mb1z_ mb1x_) mb1i_)) (MSECT (mb1bs_ mb1i_)))))))))
(dk-peel!) (mac 'MHB-DSUM) (mb1-close!)
(mb1-qed! 'mhb-dsum-unfold)

;;; ==================================================================================================
;;; 2. PROJECTIONS.  The structure predicate's laws (Def. 10.1), one theorem each.
(define mb1-hyp-h '((is-measurable-hilbert-bundle (IS-MEASURABLE-HILBERT-BUNDLE mb1h_))))

(law! 'mhb-sigma-algebra
  '(FORALL mb1h_ (IMPLIES (IS-MEASURABLE-HILBERT-BUNDLE mb1h_) (IS-SIGMA-ALGEBRA (PTS mb1h_) (SIGMA mb1h_))))
  (lambda () (law-project! mb1-hyp-h '())))

(law! 'mhb-fibre-hilbert
  '(FORALL mb1h_ (IMPLIES (IS-MEASURABLE-HILBERT-BUNDLE mb1h_)
     (FORALL mb1x_ (IMPLIES (IN mb1x_ (PTS mb1h_)) (IS-HILBERT-SPACE ((FIBRE mb1h_) mb1x_))))))
  (lambda () (law-project! mb1-hyp-h '(mb1x_))))

(law! 'mhb-fibre-fun
  '(FORALL mb1h_ (IMPLIES (IS-MEASURABLE-HILBERT-BUNDLE mb1h_) (IN (FIBRE mb1h_) (FUN (PTS mb1h_) SET))))
  (lambda () (law-project! mb1-hyp-h '())))

(law! 'mhb-pts-set
  '(FORALL mb1h_ (IMPLIES (IS-MEASURABLE-HILBERT-BUNDLE mb1h_) (IN (PTS mb1h_) SET)))
  (lambda () (law-project! mb1-hyp-h '())))

;;; the carrier's typing: Gamma is a set
(law! 'mhb-msect-set
  '(FORALL mb1h_ (IMPLIES (IS-MEASURABLE-HILBERT-BUNDLE mb1h_) (IN (MSECT mb1h_) SET)))
  (lambda () (law-project! mb1-hyp-h '())))

(law! 'mhb-msect-power
  '(FORALL mb1h_ (IMPLIES (IS-MEASURABLE-HILBERT-BUNDLE mb1h_)
     (IN (MSECT mb1h_) (POWER (FAMILY-SECTIONS (PTS mb1h_) (FIBRE mb1h_))))))
  (lambda () (law-project! mb1-hyp-h '())))

(law! 'mhb-sect-zero-in
  '(FORALL mb1h_ (IMPLIES (IS-MEASURABLE-HILBERT-BUNDLE mb1h_) (IN (SECT-ZERO (PTS mb1h_) (FIBRE mb1h_)) (MSECT mb1h_))))
  (lambda () (law-project! mb1-hyp-h '())))

(law! 'mhb-sect-add-closed
  '(FORALL mb1h_ (IMPLIES (IS-MEASURABLE-HILBERT-BUNDLE mb1h_)
     (FORALL mb1a_ (IMPLIES (IN mb1a_ (MSECT mb1h_)) (FORALL mb1b_ (IMPLIES (IN mb1b_ (MSECT mb1h_))
       (IN (SECT-ADD (PTS mb1h_) (FIBRE mb1h_) mb1a_ mb1b_) (MSECT mb1h_))))))))
  (lambda () (law-project! mb1-hyp-h '(mb1a_ mb1b_))))

(law! 'mhb-sect-cscale-closed
  '(FORALL mb1h_ (IMPLIES (IS-MEASURABLE-HILBERT-BUNDLE mb1h_)
     (FORALL mb1c_ (IMPLIES (IN mb1c_ CC) (FORALL mb1a_ (IMPLIES (IN mb1a_ (MSECT mb1h_))
       (IN (SECT-CSCALE (PTS mb1h_) (FIBRE mb1h_) mb1c_ mb1a_) (MSECT mb1h_))))))))
  (lambda () (law-project! mb1-hyp-h '(mb1c_ mb1a_))))

;;; Def. 10.1 (i) = Obs. 10.2 (a), first half: <xi | eta>_{H(*)} is measurable for xi, eta in Gamma
(law! 'mhb-msect-ip-measurable
  '(FORALL mb1h_ (IMPLIES (IS-MEASURABLE-HILBERT-BUNDLE mb1h_)
     (FORALL mb1a_ (IMPLIES (IN mb1a_ (MSECT mb1h_)) (FORALL mb1b_ (IMPLIES (IN mb1b_ (MSECT mb1h_))
       (IS-COMPLEX-MEASURABLE-FN (PTS mb1h_) (SIGMA mb1h_) (SECT-IP (PTS mb1h_) (FIBRE mb1h_) mb1a_ mb1b_))))))))
  (lambda () (law-project! mb1-hyp-h '(mb1a_ mb1b_))))

;;; Def. 10.1 (ii)
(law! 'mhb-generating-seq-exists
  '(FORALL mb1h_ (IMPLIES (IS-MEASURABLE-HILBERT-BUNDLE mb1h_)
     (FORSOME mb1d_ (AND (IN mb1d_ (FUN NN (MSECT mb1h_)))
       (IS-GENERATING-SEQ (PTS mb1h_) (SIGMA mb1h_) (FIBRE mb1h_) (MSECT mb1h_) mb1d_)))))
  (lambda () (law-project! mb1-hyp-h '())))

;;; every measurable section is a section
(mb1-sp '(mb1h_) '((IS-MEASURABLE-HILBERT-BUNDLE mb1h_))
  '(FORALL mb1z_ (IMPLIES (IN mb1z_ (MSECT mb1h_)) (IN mb1z_ (FAMILY-SECTIONS (PTS mb1h_) (FIBRE mb1h_))))))
(dk-peel!)
(dk-cite! 'mhb-msect-power 'mb1h_)
(dk-iff-fwd! (dk-cite! 'power-set-membership '(FAMILY-SECTIONS (PTS mb1h_) (FIBRE mb1h_)) '(MSECT mb1h_)))
(dk-apply! (mb1-forall-with '(MSECT mb1h_) 'FAMILY-SECTIONS) 'mb1z_)
(mb1-close!)
(mb1-qed! 'mhb-msect-section)

;;; a generating sequence: its three parts
(define mb1-gen-hyp '((is-generating-seq (IS-GENERATING-SEQ mb1om_ mb1ca_ mb1hh_ mb1ga_ mb1d_))))
(law! 'generating-seq-fun
  '(FORALL mb1om_ (FORALL mb1ca_ (FORALL mb1hh_ (FORALL mb1ga_ (FORALL mb1d_
     (IMPLIES (IS-GENERATING-SEQ mb1om_ mb1ca_ mb1hh_ mb1ga_ mb1d_) (IN mb1d_ (FUN NN mb1ga_))))))))
  (lambda () (law-project! mb1-gen-hyp '())))

(law! 'generating-seq-eq
  '(FORALL mb1om_ (FORALL mb1ca_ (FORALL mb1hh_ (FORALL mb1ga_ (FORALL mb1d_
     (IMPLIES (IS-GENERATING-SEQ mb1om_ mb1ca_ mb1hh_ mb1ga_ mb1d_) (= mb1ga_ (GEN-SECTIONS mb1om_ mb1ca_ mb1hh_ mb1d_))))))))
  (lambda () (law-project! mb1-gen-hyp '())))

(law! 'generating-seq-total
  '(FORALL mb1om_ (FORALL mb1ca_ (FORALL mb1hh_ (FORALL mb1ga_ (FORALL mb1d_
     (IMPLIES (IS-GENERATING-SEQ mb1om_ mb1ca_ mb1hh_ mb1ga_ mb1d_)
       (FORALL mb1x_ (IMPLIES (IN mb1x_ mb1om_) (IS-TOTAL-AT mb1hh_ mb1d_ mb1x_)))))))))
  (lambda () (law-project! mb1-gen-hyp '(mb1x_))))

;;; the frames: the user's clauses (i), (ii), (iii), and an orthoframe is a pre-orthoframe
(define mb1-pof-hyp '((is-pre-orthoframe (IS-PRE-ORTHOFRAME mb1h_ mb1e_))))
(law! 'pre-orthoframe-fun
  '(FORALL mb1h_ (FORALL mb1e_ (IMPLIES (IS-PRE-ORTHOFRAME mb1h_ mb1e_) (IN mb1e_ (FUN NN (MSECT mb1h_))))))
  (lambda () (law-project! mb1-pof-hyp '())))

(law! 'pre-orthoframe-norm
  '(FORALL mb1h_ (FORALL mb1e_ (IMPLIES (IS-PRE-ORTHOFRAME mb1h_ mb1e_)
     (FORALL mb1x_ (IMPLIES (IN mb1x_ (PTS mb1h_)) (FORALL mb1k_ (IMPLIES (IN mb1k_ NN)
       (OR (= ((IP ((FIBRE mb1h_) mb1x_)) ((mb1e_ mb1k_) mb1x_) ((mb1e_ mb1k_) mb1x_)) 0)
           (= ((IP ((FIBRE mb1h_) mb1x_)) ((mb1e_ mb1k_) mb1x_) ((mb1e_ mb1k_) mb1x_)) 1)))))))))
  (lambda () (law-project! mb1-pof-hyp '(mb1x_ mb1k_))))

(law! 'pre-orthoframe-orthogonal
  '(FORALL mb1h_ (FORALL mb1e_ (IMPLIES (IS-PRE-ORTHOFRAME mb1h_ mb1e_)
     (FORALL mb1x_ (IMPLIES (IN mb1x_ (PTS mb1h_))
       (FORALL mb1i_ (IMPLIES (IN mb1i_ NN) (FORALL mb1j_ (IMPLIES (IN mb1j_ NN)
         (IMPLIES (NOT (= mb1i_ mb1j_))
           (= ((IP ((FIBRE mb1h_) mb1x_)) ((mb1e_ mb1i_) mb1x_) ((mb1e_ mb1j_) mb1x_)) 0)))))))))))
  (lambda () (law-project! mb1-pof-hyp '(mb1x_ mb1i_ mb1j_))))

(law! 'pre-orthoframe-generating
  '(FORALL mb1h_ (FORALL mb1e_ (IMPLIES (IS-PRE-ORTHOFRAME mb1h_ mb1e_)
     (IS-GENERATING-SEQ (PTS mb1h_) (SIGMA mb1h_) (FIBRE mb1h_) (MSECT mb1h_) mb1e_))))
  (lambda () (law-project! mb1-pof-hyp '())))

(law! 'orthoframe-is-pre-orthoframe
  '(FORALL mb1h_ (FORALL mb1e_ (IMPLIES (IS-ORTHOFRAME mb1h_ mb1e_) (IS-PRE-ORTHOFRAME mb1h_ mb1e_))))
  (lambda () (law-project! '((is-orthoframe (IS-ORTHOFRAME mb1h_ mb1e_))) '())))

(law! 'orthoframe-zeros-last
  '(FORALL mb1h_ (FORALL mb1e_ (IMPLIES (IS-ORTHOFRAME mb1h_ mb1e_)
     (FORALL mb1k_ (IMPLIES (IN mb1k_ NN) (FORALL mb1x_ (IMPLIES (IN mb1x_ (PTS mb1h_))
       (IMPLIES (= ((mb1e_ mb1k_) mb1x_) (VZERO ((FIBRE mb1h_) mb1x_)))
         (FORALL mb1j_ (IMPLIES (IN mb1j_ NN) (IMPLIES (< mb1k_ mb1j_)
           (= ((mb1e_ mb1j_) mb1x_) (VZERO ((FIBRE mb1h_) mb1x_))))))))))))))
  (lambda () (law-project! '((is-orthoframe (IS-ORTHOFRAME mb1h_ mb1e_))) '(mb1k_ mb1x_ mb1j_))))

;;; a homomorphism: both ends bundles, the same base, the fibre operators bounded, Gamma into Gamma
(define mb1-hom-hyp '((is-mhb-hom (IS-MHB-HOM mb1h_ mb1kb_ mb1tt_))))
(law! 'mhb-hom-source
  '(FORALL mb1h_ (FORALL mb1kb_ (FORALL mb1tt_ (IMPLIES (IS-MHB-HOM mb1h_ mb1kb_ mb1tt_) (IS-MEASURABLE-HILBERT-BUNDLE mb1h_)))))
  (lambda () (law-project! mb1-hom-hyp '())))
(law! 'mhb-hom-target
  '(FORALL mb1h_ (FORALL mb1kb_ (FORALL mb1tt_ (IMPLIES (IS-MHB-HOM mb1h_ mb1kb_ mb1tt_) (IS-MEASURABLE-HILBERT-BUNDLE mb1kb_)))))
  (lambda () (law-project! mb1-hom-hyp '())))
(law! 'mhb-hom-same-pts
  '(FORALL mb1h_ (FORALL mb1kb_ (FORALL mb1tt_ (IMPLIES (IS-MHB-HOM mb1h_ mb1kb_ mb1tt_) (= (PTS mb1h_) (PTS mb1kb_))))))
  (lambda () (law-project! mb1-hom-hyp '())))
(law! 'mhb-hom-same-sigma
  '(FORALL mb1h_ (FORALL mb1kb_ (FORALL mb1tt_ (IMPLIES (IS-MHB-HOM mb1h_ mb1kb_ mb1tt_) (= (SIGMA mb1h_) (SIGMA mb1kb_))))))
  (lambda () (law-project! mb1-hom-hyp '())))
(law! 'mhb-hom-fun
  '(FORALL mb1h_ (FORALL mb1kb_ (FORALL mb1tt_ (IMPLIES (IS-MHB-HOM mb1h_ mb1kb_ mb1tt_) (IN mb1tt_ (FUN (PTS mb1h_) SET))))))
  (lambda () (law-project! mb1-hom-hyp '())))
(law! 'mhb-hom-bounded
  '(FORALL mb1h_ (FORALL mb1kb_ (FORALL mb1tt_ (IMPLIES (IS-MHB-HOM mb1h_ mb1kb_ mb1tt_)
     (FORALL mb1x_ (IMPLIES (IN mb1x_ (PTS mb1h_))
       (IN (mb1tt_ mb1x_) (BOUNDED-OPS ((FIBRE mb1h_) mb1x_) ((FIBRE mb1kb_) mb1x_)))))))))
  (lambda () (law-project! mb1-hom-hyp '(mb1x_))))
(law! 'mhb-hom-msect
  '(FORALL mb1h_ (FORALL mb1kb_ (FORALL mb1tt_ (IMPLIES (IS-MHB-HOM mb1h_ mb1kb_ mb1tt_)
     (FORALL mb1z_ (IMPLIES (IN mb1z_ (MSECT mb1h_)) (IN (SECT-APPLY (PTS mb1h_) mb1tt_ mb1z_) (MSECT mb1kb_))))))))
  (lambda () (law-project! mb1-hom-hyp '(mb1z_))))

;;; ==================================================================================================
;;; 3. SETHOOD, AND THE SLOT READ-OFFS OF THE TWO CONSTRUCTED BUNDLES (Ex. 10.3, Ex. 10.5).  A slot read
;;; off a literal LIST owes that every component is a set (the list doctrine): the components are typed
;;; first, then `law-slot!'.
(define (mb1-hf-of om hh) (list 'FORALL 'mb1t_ (list 'IMPLIES (list 'IN 'mb1t_ om) (list 'IS-HILBERT-SPACE (list hh 'mb1t_)))))

;;; the sections of a family of Hilbert spaces over a set form a set; so do the generated sections
(mb1-sp '(mb1om_ mb1hh_) (list '(IN mb1om_ SET) (mb1-hf-of 'mb1om_ 'mb1hh_)) '(IN (FAMILY-SECTIONS mb1om_ mb1hh_) SET))
(dk-peel!)
(dk-cite! 'hsd-union-set 'mb1om_ 'mb1hh_)
(dk-set-if! 'fun-set-iff 'mb1om_ '(HSD-UNION mb1om_ mb1hh_))
(mac 'FAMILY-SECTIONS)
(for-each (lambda (l) (dk-focus! l) (mb1-close!)) (dk-opened (lambda () (sep-set))))
(mb1-qed! 'family-sections-set)

(mb1-sp '(mb1om_ mb1ca_ mb1hh_ mb1d_) (list '(IN mb1om_ SET) (mb1-hf-of 'mb1om_ 'mb1hh_))
  '(IN (GEN-SECTIONS mb1om_ mb1ca_ mb1hh_ mb1d_) SET))
(dk-peel!)
(dk-cite! 'family-sections-set 'mb1om_ 'mb1hh_)
(mac 'GEN-SECTIONS)
(for-each (lambda (l) (dk-focus! l) (mb1-close!)) (dk-opened (lambda () (sep-set))))
(mb1-qed! 'gen-sections-set)

;;; THE CANONICAL BUNDLE (Ex. 10.3).  Every fibre l2(DIM-INDEX(dm(x))) is a Hilbert space, whatever dm is.
;;; on the goal (P (L2-CIPS (SEP ..))) after unfolding ELL2 and DIM-INDEX: land the index set's sethood
;;; and l2's Hilbert law; return the index set
(define (mb1-ell2! ix)
  (dk-have! (list 'IN ix 'SET) (lambda () (dk-sethood! ix)))
  (dk-cite! 'l2-is-hilbert-space ix))
(mb1-sp '(mb1om_ mb1dm_ mb1x_) '((IN mb1x_ mb1om_)) '(IS-HILBERT-SPACE ((CANON-FAMILY mb1om_ mb1dm_) mb1x_)))
(dk-peel!)
(let ((e (dk-cite! 'canon-family-value 'mb1om_ 'mb1dm_ 'mb1x_))) (subst (list '= (cadr e) (caddr e))))
(mac 'ELL2) (mac 'DIM-INDEX)
(mb1-ell2! (cadr (cadr (dk-goal))))
(mb1-close!)
(mb1-qed! 'canon-family-hilbert)

(mb1-sp '(mb1om_ mb1dm_) '((IN mb1om_ SET)) '(IN (CANON-FAMILY mb1om_ mb1dm_) (FUN mb1om_ SET)))
(dk-peel!)
(mac 'CANON-FAMILY)
(dk-lam-type!
  (lambda ()
    (dk-di-var!)
    (mac 'ELL2) (mac 'DIM-INDEX)
    (let* ((l2 (cadr (dk-goal))) (ix (cadr l2)))
      (mb1-ell2! ix)
      (dk-cite! 'hilbert-space-is-cips l2)
      (dk-cite! 'is-complex-inner-product-space-is-set l2)
      (mb1-close!)))
  (lambda () (dk-ass!)))
(mb1-qed! 'canon-family-fun)

(define mb1-cfam '(CANON-FAMILY mb1om_ mb1dm_))
(define mb1-cgen '(GEN-SECTIONS mb1om_ mb1ca_ (CANON-FAMILY mb1om_ mb1dm_) (CANON-FRAME mb1om_ mb1dm_)))
;;; IS-SIGMA-ALGEBRA(om, ca) in context: land om, ca, the canonical family and its generated sections in SET
(define (mb1-canon-sets!)
  (dk-cite! 'sigma-algebra-ambient-set 'mb1om_ 'mb1ca_)
  (dk-cite! 'sigma-algebra-in-power-power 'mb1om_ 'mb1ca_)
  (dk-cite! 'membership-implies-sethood 'mb1ca_ '(POWER (POWER mb1om_)))
  (dk-cite! 'canon-family-fun 'mb1om_ 'mb1dm_)
  (dk-have-and! (list 'IN mb1-cfam '(FUN mb1om_ SET)) '(IN mb1om_ SET))
  (dk-cite! 'fun-elements-are-sets 'mb1om_ 'SET mb1-cfam)
  (dk-have! (mb1-hf-of 'mb1om_ mb1-cfam)
    (lambda () (let ((t (dk-di-var!))) (dk-cite! 'canon-family-hilbert 'mb1om_ 'mb1dm_ t) (mb1-close!))))
  (dk-cite! 'gen-sections-set 'mb1om_ 'mb1ca_ mb1-cfam '(CANON-FRAME mb1om_ mb1dm_)))

(mb1-sp '(mb1om_ mb1ca_ mb1dm_) '((IS-SIGMA-ALGEBRA mb1om_ mb1ca_))
  (list 'AND '(IN mb1om_ SET) (list 'AND '(IN mb1ca_ SET) (list 'AND (list 'IN mb1-cfam 'SET) (list 'IN mb1-cgen 'SET)))))
(dk-peel!)
(mb1-canon-sets!)
(dk-conj-close! (lambda () (mb1-close!)))
(mb1-qed! 'canon-bundle-components-are-sets)

;;; one theorem per call, opened and closed by dk-sp-qed! (a helper never calls bare sp / qed)
(define (mb1-canon-readoff! name acc rhs)
  (dk-sp-qed!
    (make-wff (dk-foralls '(mb1om_ mb1ca_ mb1dm_)
                (dk-curry '((IS-SIGMA-ALGEBRA mb1om_ mb1ca_)) (list '== (list acc '(CANON-BUNDLE mb1om_ mb1ca_ mb1dm_)) rhs))))
    (lambda () (dk-peel!) (mb1-canon-sets!) (law-slot! 'CANON-BUNDLE acc))
    name))
(mb1-canon-readoff! 'canon-bundle-pts 'PTS 'mb1om_)
(mb1-canon-readoff! 'canon-bundle-sigma 'SIGMA 'mb1ca_)
(mb1-canon-readoff! 'canon-bundle-fibre 'FIBRE mb1-cfam)
(mb1-canon-readoff! 'canon-bundle-msect 'MSECT mb1-cgen)

;;; THE DIRECT SUM (Ex. 10.5) of bundles hbs(i), i in a set ix, over one base om.
(define mb1-dsum-hyps
  '((IN mb1ix_ SET)
    (FORALL mb1i_ (IMPLIES (IN mb1i_ mb1ix_) (IS-MEASURABLE-HILBERT-BUNDLE (mb1bs_ mb1i_))))
    (FORALL mb1i_ (IMPLIES (IN mb1i_ mb1ix_) (= (PTS (mb1bs_ mb1i_)) mb1om_)))))
(define mb1-dfam '(MHB-DSUM-FAMILY mb1om_ mb1ix_ mb1bs_))

(mb1-sp '(mb1om_ mb1ix_ mb1bs_ mb1x_) '((IN mb1x_ mb1om_))
  (list '== (list mb1-dfam 'mb1x_) '(HILBERT-DSUM mb1ix_ (VNB-LAMBDA mb1i_ mb1ix_ ((FIBRE (mb1bs_ mb1i_)) mb1x_)))))
(dk-peel!) (mac 'MHB-DSUM-FAMILY) (dk-lam-b!) (mb1-close!)
(mb1-qed! 'mhb-dsum-family-value)

(mb1-sp '(mb1om_ mb1ix_ mb1bs_ mb1x_) (append mb1-dsum-hyps '((IN mb1x_ mb1om_)))
  (list 'IS-HILBERT-SPACE (list mb1-dfam 'mb1x_)))
(dk-peel!)
(let* ((e (dk-cite! 'mhb-dsum-family-value 'mb1om_ 'mb1ix_ 'mb1bs_ 'mb1x_))
       (hh (caddr (caddr e))))
  (subst (list '= (cadr e) (caddr e)))
  (dk-have! (list 'FORALL 'mb1q_ (list 'IMPLIES '(IN mb1q_ mb1ix_) (list 'IS-HILBERT-SPACE (list hh 'mb1q_))))
    (lambda ()
      (let ((i (dk-di-var!)))
        (dk-lam-b!)
        (dk-apply! (mb1-ctx (cadr mb1-dsum-hyps)) i)
        (dk-apply! (mb1-ctx (caddr mb1-dsum-hyps)) i)
        (dk-rewrite-h! '(IN mb1x_ mb1om_) 'mb1om_ (list 'PTS (list 'mb1bs_ i)))
        (dk-apply! (dk-cite! 'mhb-fibre-hilbert (list 'mb1bs_ i)) 'mb1x_)
        (mb1-close!))))
  (dk-cite! 'hilbert-dsum-is-hilbert 'mb1ix_ hh)
  (mb1-close!))
(mb1-qed! 'mhb-dsum-family-hilbert)

(define mb1-dmsect
  '(SEP mhbz_ (FAMILY-SECTIONS mb1om_ (MHB-DSUM-FAMILY mb1om_ mb1ix_ mb1bs_))
     (FORALL mhbi_ (IMPLIES (IN mhbi_ mb1ix_)
       (IN (VNB-LAMBDA mhbx_ mb1om_ ((mhbz_ mhbx_) mhbi_)) (MSECT (mb1bs_ mhbi_)))))))
;;; IS-SIGMA-ALGEBRA(om, ca) and the direct-sum hypotheses in context: the four components in SET
(define (mb1-dsum-sets!)
  (dk-cite! 'sigma-algebra-ambient-set 'mb1om_ 'mb1ca_)
  (dk-cite! 'sigma-algebra-in-power-power 'mb1om_ 'mb1ca_)
  (dk-cite! 'membership-implies-sethood 'mb1ca_ '(POWER (POWER mb1om_)))
  (dk-have! (mb1-hf-of 'mb1om_ mb1-dfam)
    (lambda () (let ((t (dk-di-var!))) (dk-cite! 'mhb-dsum-family-hilbert 'mb1om_ 'mb1ix_ 'mb1bs_ t) (mb1-close!))))
  (dk-have! (list 'IN mb1-dfam '(FUN mb1om_ SET))
    (lambda ()
      (mac 'MHB-DSUM-FAMILY)
      (dk-lam-type!
        (lambda ()
          (let* ((t (dk-di-var!)) (body (cadr (dk-goal)))
                 (h (dk-cite! 'mhb-dsum-family-hilbert 'mb1om_ 'mb1ix_ 'mb1bs_ t)))
            (dk-cite! 'mhb-dsum-family-value 'mb1om_ 'mb1ix_ 'mb1bs_ t)
            (dk-rewrite-h! h (list mb1-dfam t) body)
            (dk-cite! 'hilbert-space-is-cips body)
            (dk-cite! 'is-complex-inner-product-space-is-set body)
            (mb1-close!)))
        (lambda () (dk-ass!)))))
  (dk-have-and! (list 'IN mb1-dfam '(FUN mb1om_ SET)) '(IN mb1om_ SET))
  (dk-cite! 'fun-elements-are-sets 'mb1om_ 'SET mb1-dfam)
  (dk-cite! 'family-sections-set 'mb1om_ mb1-dfam)
  (dk-have! (list 'IN mb1-dmsect 'SET)
    (lambda () (for-each (lambda (l) (dk-focus! l) (mb1-close!)) (dk-opened (lambda () (sep-set)))))))

(mb1-sp '(mb1om_ mb1ca_ mb1ix_ mb1bs_) (cons '(IS-SIGMA-ALGEBRA mb1om_ mb1ca_) mb1-dsum-hyps)
  (list 'AND '(IN mb1om_ SET) (list 'AND '(IN mb1ca_ SET) (list 'AND (list 'IN mb1-dfam 'SET) (list 'IN mb1-dmsect 'SET)))))
(dk-peel!)
(mb1-dsum-sets!)
(dk-conj-close! (lambda () (mb1-close!)))
(mb1-qed! 'mhb-dsum-components-are-sets)

(define (mb1-dsum-readoff! name acc rhs)
  (dk-sp-qed!
    (make-wff (dk-foralls '(mb1om_ mb1ca_ mb1ix_ mb1bs_)
                (dk-curry (cons '(IS-SIGMA-ALGEBRA mb1om_ mb1ca_) mb1-dsum-hyps)
                          (list '== (list acc '(MHB-DSUM mb1om_ mb1ca_ mb1ix_ mb1bs_)) rhs))))
    (lambda () (dk-peel!) (mb1-dsum-sets!) (law-slot! 'MHB-DSUM acc))
    name))
(mb1-dsum-readoff! 'mhb-dsum-pts 'PTS 'mb1om_)
(mb1-dsum-readoff! 'mhb-dsum-sigma 'SIGMA 'mb1ca_)
(mb1-dsum-readoff! 'mhb-dsum-fibre 'FIBRE mb1-dfam)
(mb1-dsum-readoff! 'mhb-dsum-msect 'MSECT mb1-dmsect)

