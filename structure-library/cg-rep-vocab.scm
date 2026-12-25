;;; cg-rep-vocab.scm -- UNITARY REPRESENTATIONS of a compact metric group: the unitary group U(H) as a
;;; GROUP instance, unitary strongly continuous representations, invariant subspaces, irreducibility,
;;; subrepresentations, intertwiners, the two equivalences, matrix coefficients, characters, and the
;;; constructions of ch. 3 s.1 (direct sum, HS product, conjugate, tensor product, trivial).
;;; Agent CG-REP, 2026-11-29 (scratchpad/triage/CG-REP.md; the map CG-MAP-REPORT.md s.4.2).
;;; DEFINITIONS ONLY: no proof, no support, no axiom.
;;; Destination: structure-library/cg-rep-vocab.scm.  Library: compact-groups.
;;; Load window: after structure-library/cg-fd-vocab (CONJ-CIPS, HS-CIPS), ba-ops-vocab (BOUNDED-OPS,
;;; BOP-COMP, BOP-ID, OP-ADJOINT, HSUM), ba-unitary-equiv-vocab (IS-UNITARY-OP), ba-amp-vocab
;;; (HSUM-DIAG), th3-vocab (OP-TRACE, HS-OPS), isom2-vocab (METRIC-GROUP), group (GROUP).
;;;
;;; Source: F. J. Thayer, "Compact Groups and their Representations", ch. 3 (intro, s.1, Def. 3.6).
;;; The user's decisions of 2026-11-29: D2, representations are UNITARY and STRONGLY CONTINUOUS on
;;; COMPLEX Hilbert spaces; D3, characters are for FINITE-DIMENSIONAL representations, and algebraic
;;; and unitary equivalence are both defined.  Groups are compact METRIC groups (2026-11-28), but
;;; compactness is not part of IS-UREP: the statements that need it say so.
;;;
;;;   UNITARY-OPS(v)          the unitary operators on v (bounded, IS-UNITARY-OP); MOVED 2026-12-23 (E0, D-0)
;;;                           with its notation! line to structure-library/unitary-ops-vocab.scm (operator-algebras)
;;;   UG-OPR(v), UG-INV(v)    composition and adjoint, as functions on UNITARY-OPS(v)
;;;   UNITARY-GROUP(v)        U(v) = [UNITARY-OPS v, UG-OPR v, BOP-ID v, UG-INV v], a GROUP 4-tuple
;;;   IS-UREP(g, v, p)        p is a unitary strongly continuous representation of g on v: a group
;;;                           homomorphism METRIC-GROUP-GROUP(g) -> UNITARY-GROUP(v), with
;;;                           a |-> p(a)(xi) continuous into IP-METRIC-SPACE(v) for every xi
;;;   UREP-INVARIANT(g, v, p, k)   k is a closed subspace invariant under every p(a)
;;;   IS-IRREDUCIBLE-UREP(g, v, p) v /= {0} and the only invariant closed subspaces are {0} and v
;;;   UREP-RESTRICT(g, v, p, k)    the subrepresentation a |-> p(a) restricted to k, on SUB-CIPS(v, k)
;;;   UREP-INTERTWINERS(g, v, p, w, q)   L_G(p, q): the bounded S : v -> w with S p(a) = q(a) S
;;;   IS-UREP-EQUIVALENT(g, v, p, w, q)  an invertible bounded intertwiner exists (algebraic equivalence)
;;;   IS-UREP-UNITARILY-EQUIVALENT(g, v, p, w, q)   a unitary intertwiner exists
;;;   UREP-COEFF(g, v, p, xi, eta) the matrix coefficient a |-> <p(a) xi | eta>
;;;   UREP-CHAR(g, v, p)      the character a |-> tr p(a) (Def. 3.6).  The functoid is total, as OP-TRACE
;;;                           is; every theorem about it carries IS-FINITE-DIM-CIPS(v) (decision D3)
;;;   UREP-SUM(g, v, p, w, q) p (+) q on HSUM(v, w)
;;;   UREP-HSPROD(g, v, p, w, q)   p (.) q on HS-CIPS(v, w): R |-> q(a) R p(a^-1)
;;;   UREP-CONJ(g, v, p)      the conjugate representation on CONJ-CIPS(v): the same operators
;;;   UREP-TENSOR(g, v, p, w, q)   p (x) q := conj(p) (.) q on HS-CIPS(CONJ-CIPS v, w)
;;;   UREP-TRIVIAL(g, v)      the trivial representation a |-> 1 on v (the notes' 1_G is v one-dimensional)
;;;
;;; A group element is a point of PTS(METRIC-GROUP-MS g) (== CARR g, mg-ms-pts), as in the haar files.
;;; Binders cgr*_, used by no other file.

;;; ---- UNITARY-OPS: MOVED (cut) by E0 (D-0), 2026-12-23, to structure-library/unitary-ops-vocab.scm (with its notation! line)

(def-functoid 'UG-OPR '(cgrv_)
  '(VNB-LAMBDA (LIST cgrs_ cgrt_) (CARTESIAN (UNITARY-OPS cgrv_) (UNITARY-OPS cgrv_))
     (BOP-COMP cgrv_ cgrs_ cgrt_)))

(def-functoid 'UG-INV '(cgrv_)
  '(VNB-LAMBDA cgrt_ (UNITARY-OPS cgrv_) (OP-ADJOINT cgrv_ cgrv_ cgrt_)))

(def-functoid 'UNITARY-GROUP '(cgrv_)
  '(LIST (UNITARY-OPS cgrv_) (UG-OPR cgrv_) (BOP-ID cgrv_) (UG-INV cgrv_)))

(def-predicate 'IS-UREP '(cgrg_ cgrv_ cgrp_)
  '(AND (IS-METRIC-GROUP cgrg_)
   (AND (IS-HILBERT-SPACE cgrv_)
   (AND (IS-HOM-GROUP (METRIC-GROUP-GROUP cgrg_) (UNITARY-GROUP cgrv_) cgrp_)
        (FORALL cgrx_ (IMPLIES (IN cgrx_ (VEC cgrv_))
          (IS-CONTINUOUS (METRIC-GROUP-MS cgrg_) (IP-METRIC-SPACE cgrv_)
            (VNB-LAMBDA cgra_ (PTS (METRIC-GROUP-MS cgrg_)) ((cgrp_ cgra_) cgrx_)))))))))

(def-predicate 'UREP-INVARIANT '(cgrg_ cgrv_ cgrp_ cgrk_)
  '(AND (IS-SUBMODULE cgrv_ cgrk_)
   (AND (IS-CLOSED (IP-METRIC-SPACE cgrv_) cgrk_)
        (FORALL cgra_ (IMPLIES (IN cgra_ (PTS (METRIC-GROUP-MS cgrg_)))
          (FORALL cgrx_ (IMPLIES (IN cgrx_ cgrk_) (IN ((cgrp_ cgra_) cgrx_) cgrk_))))))))

(def-predicate 'IS-IRREDUCIBLE-UREP '(cgrg_ cgrv_ cgrp_)
  '(AND (IS-UREP cgrg_ cgrv_ cgrp_)
   (AND (NOT (= (VEC cgrv_) (MAKE-SET (LIST (VZERO cgrv_)))))
        (FORALL cgrk_ (IMPLIES (UREP-INVARIANT cgrg_ cgrv_ cgrp_ cgrk_)
          (OR (= cgrk_ (MAKE-SET (LIST (VZERO cgrv_)))) (= cgrk_ (VEC cgrv_))))))))

(def-functoid 'UREP-RESTRICT '(cgrg_ cgrv_ cgrp_ cgrk_)
  '(VNB-LAMBDA cgra_ (PTS (METRIC-GROUP-MS cgrg_)) (RESTRICT (cgrp_ cgra_) cgrk_)))

(def-functoid 'UREP-INTERTWINERS '(cgrg_ cgrv_ cgrp_ cgrw_ cgrq_)
  '(SEP cgrs_ (BOUNDED-OPS cgrv_ cgrw_)
     (FORALL cgra_ (IMPLIES (IN cgra_ (PTS (METRIC-GROUP-MS cgrg_)))
       (= (BOP-COMP cgrv_ cgrs_ (cgrp_ cgra_)) (BOP-COMP cgrv_ (cgrq_ cgra_) cgrs_))))))

(def-predicate 'IS-UREP-EQUIVALENT '(cgrg_ cgrv_ cgrp_ cgrw_ cgrq_)
  '(AND (IS-UREP cgrg_ cgrv_ cgrp_)
   (AND (IS-UREP cgrg_ cgrw_ cgrq_)
        (FORSOME cgrs_ (AND (IN cgrs_ (UREP-INTERTWINERS cgrg_ cgrv_ cgrp_ cgrw_ cgrq_))
          (FORSOME cgrr_ (AND (IN cgrr_ (BOUNDED-OPS cgrw_ cgrv_))
            (AND (= (BOP-COMP cgrv_ cgrr_ cgrs_) (BOP-ID cgrv_))
                 (= (BOP-COMP cgrw_ cgrs_ cgrr_) (BOP-ID cgrw_))))))))))

(def-predicate 'IS-UREP-UNITARILY-EQUIVALENT '(cgrg_ cgrv_ cgrp_ cgrw_ cgrq_)
  '(AND (IS-UREP cgrg_ cgrv_ cgrp_)
   (AND (IS-UREP cgrg_ cgrw_ cgrq_)
        (FORSOME cgru_ (AND (IN cgru_ (UREP-INTERTWINERS cgrg_ cgrv_ cgrp_ cgrw_ cgrq_))
                            (IS-UNITARY-OP cgrv_ cgrw_ cgru_))))))

(def-functoid 'UREP-COEFF '(cgrg_ cgrv_ cgrp_ cgrx_ cgry_)
  '(VNB-LAMBDA cgra_ (PTS (METRIC-GROUP-MS cgrg_)) ((IP cgrv_) ((cgrp_ cgra_) cgrx_) cgry_)))

(def-functoid 'UREP-CHAR '(cgrg_ cgrv_ cgrp_)
  '(VNB-LAMBDA cgra_ (PTS (METRIC-GROUP-MS cgrg_)) (OP-TRACE cgrv_ (cgrp_ cgra_))))

(def-functoid 'UREP-SUM '(cgrg_ cgrv_ cgrp_ cgrw_ cgrq_)
  '(VNB-LAMBDA cgra_ (PTS (METRIC-GROUP-MS cgrg_)) (HSUM-DIAG cgrv_ cgrw_ (cgrp_ cgra_) (cgrq_ cgra_))))

(def-functoid 'UREP-HSPROD '(cgrg_ cgrv_ cgrp_ cgrw_ cgrq_)
  '(VNB-LAMBDA cgra_ (PTS (METRIC-GROUP-MS cgrg_))
     (VNB-LAMBDA cgrr_ (HS-OPS cgrv_ cgrw_)
       (BOP-COMP cgrv_ (cgrq_ cgra_) (BOP-COMP cgrv_ cgrr_ (cgrp_ ((INV cgrg_) cgra_)))))))

(def-functoid 'UREP-CONJ '(cgrg_ cgrv_ cgrp_)
  '(VNB-LAMBDA cgra_ (PTS (METRIC-GROUP-MS cgrg_)) (cgrp_ cgra_)))

(def-functoid 'UREP-TENSOR '(cgrg_ cgrv_ cgrp_ cgrw_ cgrq_)
  '(UREP-HSPROD cgrg_ (CONJ-CIPS cgrv_) (UREP-CONJ cgrg_ cgrv_ cgrp_) cgrw_ cgrq_))

(def-functoid 'UREP-TRIVIAL '(cgrg_ cgrv_)
  '(VNB-LAMBDA cgra_ (PTS (METRIC-GROUP-MS cgrg_)) (BOP-ID cgrv_)))

;;; Notation -- read by wff->english / the proof reader (operators.scm).
(notation! 'UG-OPR 'kind 'functoid 'arity 1 'english "composition on the unitary operators of $1")
(notation! 'UG-INV 'kind 'functoid 'arity 1 'english "the adjoint on the unitary operators of $1")
(notation! 'UNITARY-GROUP 'kind 'functoid 'arity 1 'english "the unitary group of $1" 'tex "U({$1})")
(notation! 'IS-UREP 'kind 'predicate 'arity 3
           'english "$3 is a unitary representation of $1 on $2")
(notation! 'UREP-INVARIANT 'kind 'predicate 'arity 4
           'english "$4 is a closed subspace invariant under the representation $3")
(notation! 'IS-IRREDUCIBLE-UREP 'kind 'predicate 'arity 3
           'english "$3 is an irreducible unitary representation of $1 on $2")
(notation! 'UREP-RESTRICT 'kind 'functoid 'arity 4 'english "the restriction of $3 to $4")
(notation! 'UREP-INTERTWINERS 'kind 'functoid 'arity 5 'english "the intertwiners of $3 and $5"
           'tex "L_{G}({$3}, {$5})")
(notation! 'IS-UREP-EQUIVALENT 'kind 'predicate 'arity 5
           'english "the representations $3 and $5 are equivalent")
(notation! 'IS-UREP-UNITARILY-EQUIVALENT 'kind 'predicate 'arity 5
           'english "the representations $3 and $5 are unitarily equivalent")
(notation! 'UREP-COEFF 'kind 'functoid 'arity 5 'english "the matrix coefficient of $3 at $4 and $5")
(notation! 'UREP-CHAR 'kind 'functoid 'arity 3 'english "the character of $3" 'tex "\\mathrm{char}_{$3}")
(notation! 'UREP-SUM 'kind 'functoid 'arity 5 'english "the direct sum of $3 and $5" 'tex "{$3} \\oplus {$5}")
(notation! 'UREP-HSPROD 'kind 'functoid 'arity 5 'english "the Hilbert-Schmidt product of $3 and $5"
           'tex "{$3} \\odot {$5}")
(notation! 'UREP-CONJ 'kind 'functoid 'arity 3 'english "the conjugate of $3" 'tex "\\overline{$3}")
(notation! 'UREP-TENSOR 'kind 'functoid 'arity 5 'english "the tensor product of $3 and $5"
           'tex "{$3} \\otimes {$5}")
(notation! 'UREP-TRIVIAL 'kind 'functoid 'arity 2 'english "the trivial representation of $1 on $2")
