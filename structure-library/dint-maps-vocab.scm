;;; dint-maps-vocab.scm -- THE PARTITION MAP OF A DIRECT INTEGRAL (Prop. 10.11 of Thayer, "Operadores",
;;; docs/th-main.pdf, ch. 10, section 10.2; the book's Exemplo 10.11; design block 14 of
;;; scratchpad/ch10-e/e1/DESIGN-10-2.md).  Agent CH10-D3 (bundle D-3, item 2), 2026-12-24.  DEFINITIONS ONLY: no
;;; proof, no support, no axiom.  Library: operator-algebras.  Load window: after structure-library/dint-vocab
;;; (DINT-AE-SETOID, DINT-SECT, DINT-CLASS), mhb-vocab (MHB-RESTRICT, SECT-SCALE), setoid (DESCEND), integral
;;; (INDICATOR).  Nothing is cited.
;;;
;;;   DINT-PARTITION-MAP(h, mu, ix, yy)   [psi] |-> ([1_{yy(i)} psi])_{i in ix}: for a family yy of measurable
;;;                                       sets indexed by ix, the class of psi in L^2_mu(H(*)) goes to the family
;;;                                       whose i-th entry is the class of 1_{yy(i)} psi in L^2_mu(1_{yy(i)} H(*)),
;;;                                       the direct integral of the restriction MHB-RESTRICT(h, yy(i)) (the book's
;;;                                       1_Y H(*), decision 3: no restricted measure).  For a countable measurable
;;;                                       partition yy of X the book identifies L^2_mu(H(*)) with the direct sum of
;;;                                       those spaces (HILBERT-DSUM); this is the identifying map.
;;;
;;; THE FORM.  As DINT-OP (dint-vocab.scm, block 10): DESCEND of the map on representatives, choice-free.  The map on
;;; representatives sends s in DINT-SECT(h, mu) to the family i |-> DINT-CLASS(MHB-RESTRICT(h, yy(i)), mu, 1_{yy(i)} s);
;;; DESCEND is an IOTA, defined when the family depends on the class of s alone (theorem: dint-partition-map-value).
;;;
;;; BINDERS: dq3v?_ (dq3vh_ a bundle, dq3vm_ a measure, dq3vi_ an index set, dq3vy_ a family of sets, dq3vs_ a
;;; section, dq3vj_ an index), used by no other file except theorem-library/dint-partition.scm, whose statements
;;; repeat this body literally (dint-partition-map-unfold, -rep-map-type, -rep-map-respects, -value).

(def-functoid 'DINT-PARTITION-MAP '(dq3vh_ dq3vm_ dq3vi_ dq3vy_)
  '(DESCEND (DINT-AE-SETOID dq3vh_ dq3vm_)
     (VNB-LAMBDA dq3vs_ (DINT-SECT dq3vh_ dq3vm_)
       (VNB-LAMBDA dq3vj_ dq3vi_
         (DINT-CLASS (MHB-RESTRICT dq3vh_ (dq3vy_ dq3vj_)) dq3vm_
           (SECT-SCALE (PTS dq3vh_) (FIBRE dq3vh_) (INDICATOR (PTS dq3vh_) (dq3vy_ dq3vj_)) dq3vs_))))))

(notation! 'DINT-PARTITION-MAP 'kind 'functoid 'arity 4
           'english "the map of the direct integral of $1 with respect to $2 to the family over $3 of the direct integrals of the restrictions of $1 to the sets $4"
           'tex "((1_{{$4}(i)}\\,\\cdot)_{i \\in {$3}})_{\\mathbf{L}^{2}_{$2}({$1}) \\to \\bigoplus_{i} \\mathbf{L}^{2}_{$2}(1_{{$4}(i)}{$1})}")
