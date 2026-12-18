;;; rr-pos-star-monoid.scm -- [0,+inf] under the extended addition, as a commutative monoid.
;;; The definition stood in extended-reals-pos.scm until 2026-12-15.  It loads here, after rake-eplus-defined, because
;;; a defined constant must denote and the proof needs that RR-POS-STAR and eplus are sets.

;;; WITNESS (2026-12-15): a constant denotes, so its right side must.  Proved before the definition, without the constant.
(sp (make-wff (let ((t '(LIST RR-POS-STAR eplus 0))) (list '= t t))))
(fact 'rr-pos-star-is-set)
(fact 'eplus-in-fun)
(rfl)
(qed 'rr-pos-star-add-monoid-denotes)
(definition-witness! 'RR-POS-STAR-ADD-MONOID 'rr-pos-star-add-monoid-denotes)
(declare-instance! 'RR-POS-STAR-ADD-MONOID 'COMM-MONOID 'rr-pos-star-add-monoid-def
  '(RR-POS-STAR eplus 0))
