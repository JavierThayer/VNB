;;; ba-cc-algebra-vocab.scm -- the complex field as a unital C*-algebra (a 10-tuple of the
;;; UNITAL-INVOLUTIVE-BANACH-ALGEBRA slot layout of ba-vocab.scm), for Theorem 1.10 (Gelfand-Mazur)
;;; of F. J. Thayer, "Banach Algebras and Applications", ch. 1: "A is algebraically isomorphic to C".
;;; DEFINITIONS ONLY.  Agent BA-1125-A, wave 2026-11-25.  Destination: structure-library/ba-cc-algebra-vocab.scm.
;;; Library: operator-algebras.  Load window: after ba-vocab.scm (the slot layout), structure-library/complex.
;;;
;;;   CC-ALGEBRA = [CC ring view, CC, +, 0, -, scalar multiplication, |.|, *, 1, conjugation]
;;;
;;; Binders bzau_ bzav_, used by no other file.

;;; WITNESS (2026-12-15): a constant denotes, so its right side must.  Proved before the definition, without the constant.
(sp (make-wff (let ((t '(LIST (NORMED-FIELD-AS-COMMUTATIVE-RING CC-NORMED-FIELD) CC
                   (VNB-LAMBDA (LIST bzau_ bzav_) (CARTESIAN CC CC) (+ bzau_ bzav_))
                   0
                   (VNB-LAMBDA bzau_ CC (- bzau_))
                   (VNB-LAMBDA (LIST bzau_ bzav_) (CARTESIAN CC CC) (* bzau_ bzav_))
                   (VNB-LAMBDA bzau_ CC (magnitude bzau_))
                   (VNB-LAMBDA (LIST bzau_ bzav_) (CARTESIAN CC CC) (* bzau_ bzav_))
                   1
                   (VNB-LAMBDA bzau_ CC (conjugate bzau_))))) (list '= t t))))
(fact 'cc-is-set)
(fact 'cc-is-normed-field)
(dk-cite! 'normed-field-as-commutative-ring-is-commutative-ring 'CC-NORMED-FIELD)
(rfl)
(qed 'cc-algebra-denotes)
(definition-witness! 'CC-ALGEBRA 'cc-algebra-denotes)
(def-constant 'CC-ALGEBRA
  (list 'cc-algebra-def
        '(== CC-ALGEBRA
             (LIST (NORMED-FIELD-AS-COMMUTATIVE-RING CC-NORMED-FIELD) CC
                   (VNB-LAMBDA (LIST bzau_ bzav_) (CARTESIAN CC CC) (+ bzau_ bzav_))
                   0
                   (VNB-LAMBDA bzau_ CC (- bzau_))
                   (VNB-LAMBDA (LIST bzau_ bzav_) (CARTESIAN CC CC) (* bzau_ bzav_))
                   (VNB-LAMBDA bzau_ CC (magnitude bzau_))
                   (VNB-LAMBDA (LIST bzau_ bzav_) (CARTESIAN CC CC) (* bzau_ bzav_))
                   1
                   (VNB-LAMBDA bzau_ CC (conjugate bzau_))))))

(notation! 'CC-ALGEBRA 'kind 'constant 'arity 0 'english "the complex numbers as a C*-algebra" 'tex "\\mathbb{C}")
