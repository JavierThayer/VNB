;;; ccm-vocab.scm -- CC-MULT (wave FT1, 2026-12-06): the vocabulary of th-main ch. 5 that the road to
;;; th-main 7.4 needs beside ba-unbdd-vocab: the notes' essential self-adjointness (Def 5.27(b)), cores
;;; (Def 5.27(c), Obs 5.29), the restriction of a graph to a subspace of its domain, the conjugate of a graph by
;;; a unitary, and the resolvent set and spectrum of a graph (Def 5.35).  The multiplication operator is in
;;; ccm-mult-vocab.scm (library compact-groups, where CL2D lives).
;;; DEFINITIONS ONLY: no proof, no support, no axiom.  Agent CC-MULT.
;;; DESTINATION: structure-library/ccm-vocab.scm.  Library: operator-algebras.
;;; Load window: after structure-library/ba-unbdd-vocab (IS-SELF-ADJOINT-GRAPH, IS-ESS-SELF-ADJOINT-GRAPH,
;;; GRAPH-DOM) and structure-library/ba-ops-vocab (BOUNDED-OPS).  Nothing is cited.
;;;
;;;   HAS-UNIQUE-SA-EXTENSION(v, g)   th-main Def 5.27(b) literally: g has exactly one self-adjoint extension.
;;;                                   (The tree's IS-ESS-SELF-ADJOINT-GRAPH is "the closure is self-adjoint";
;;;                                   the bridge theorem relates the two.)
;;;   GRAPH-RESTRICT(v, g, dd)        T restricted to V: the pairs of g whose first entry lies in dd.
;;;   IS-CORE(v, g, dd)               Def 5.27(c): dd is a subspace of dom g and g restricted to dd is
;;;                                   essentially self-adjoint (the closure of the restriction is self-adjoint).
;;;   UNITARY-CONJ-GRAPH(w, r, g)     the graph of u T u^-1 for a unitary u : v -> w with inverse r: the pairs
;;;                                   (a, b) of w x w with (r a, r b) in g.  This is the image of g under u x u,
;;;                                   written as a preimage so that no image term is needed (as GRAPH-J is).
;;;   GRAPH-RESOLVENT-SET(v, g)       Def 5.35: the l in CC for which a bounded S on H has ran S in dom T,
;;;                                   (T - l) S eta = eta for every eta, and S (T - l) xi = xi on dom T.
;;;                                   For a graph: [S eta, eta + l S eta] in g for every eta, and
;;;                                   S(y - l x) = x for every [x, y] in g.
;;;   GRAPH-SPECTRUM(v, g)            Sp T, the complement in CC of the resolvent set.
;;;
;;; Binders cqm*_ (cqmp_ cqmq_ cqms_ cqmr_ cqmx_ cqmy_ cqml_ cqmg_), used by no other file.

(def-predicate 'HAS-UNIQUE-SA-EXTENSION '(v g)
  '(FORSOME cqms_ (AND (IS-SELF-ADJOINT-GRAPH v cqms_)
                  (AND (SUBSET g cqms_)
                       (FORALL cqmr_ (IMPLIES (IS-SELF-ADJOINT-GRAPH v cqmr_)
                                       (IMPLIES (SUBSET g cqmr_) (= cqmr_ cqms_))))))))
(notation! 'HAS-UNIQUE-SA-EXTENSION 'kind 'predicate 'arity 2
           'english "$2 has exactly one self-adjoint extension")

(def-functoid 'GRAPH-RESTRICT '(v g dd)
  '(SEP cqmp_ g (IN (NTH 1 cqmp_) dd)))
(notation! 'GRAPH-RESTRICT 'kind 'functoid 'arity 3 'english "the restriction of the graph $2 to $3"
           'tex "{$2}\\restriction_{$3}")

(def-predicate 'IS-CORE '(v g dd)
  '(AND (IS-SUBMODULE v dd)
   (AND (SUBSET dd (GRAPH-DOM v g))
        (IS-ESS-SELF-ADJOINT-GRAPH v (GRAPH-RESTRICT v g dd)))))
(notation! 'IS-CORE 'kind 'predicate 'arity 3 'english "$3 is a core for the graph $2")

(def-functoid 'UNITARY-CONJ-GRAPH '(w r g)
  '(SEP cqmp_ (CARTESIAN (VEC w) (VEC w)) (IN (LIST (r (NTH 1 cqmp_)) (r (NTH 2 cqmp_))) g)))
(notation! 'UNITARY-CONJ-GRAPH 'kind 'functoid 'arity 3
           'english "the conjugate of the graph $3 by the unitary with inverse $2" 'tex "U{$3}U^{-1}")

(def-functoid 'GRAPH-RESOLVENT-SET '(v g)
  '(SEP cqml_ CC
     (FORSOME cqms_ (AND (IN cqms_ (BOUNDED-OPS v v))
       (AND (FORALL cqmx_ (IMPLIES (IN cqmx_ (VEC v))
              (IN (LIST (cqms_ cqmx_) ((VADD v) cqmx_ ((ACT v) cqml_ (cqms_ cqmx_)))) g)))
            (FORALL cqmq_ (IMPLIES (IN cqmq_ g)
              (= (cqms_ ((VADD v) (NTH 2 cqmq_) ((VNEG v) ((ACT v) cqml_ (NTH 1 cqmq_))))) (NTH 1 cqmq_)))))))))
(notation! 'GRAPH-RESOLVENT-SET 'kind 'functoid 'arity 2 'english "the resolvent set of the graph $2"
           'tex "\\rho({$2})")

(def-functoid 'GRAPH-SPECTRUM '(v g)
  '(SEP cqml_ CC (NOT (IN cqml_ (GRAPH-RESOLVENT-SET v g)))))
(notation! 'GRAPH-SPECTRUM 'kind 'functoid 'arity 2 'english "the spectrum of the graph $2"
           'tex "\\mathrm{Sp}\\,{$2}")
