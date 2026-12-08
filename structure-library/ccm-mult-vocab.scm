;;; ccm-mult-vocab.scm -- CC-MULT (wave FT1, 2026-12-06): the multiplication operator M(g) on the direct
;;; complex L^2 as a graph (th-main Ex 5.1, Ex 5.2).
;;; DEFINITIONS ONLY: no proof, no support, no axiom.  Agent CC-MULT.
;;; DESTINATION: structure-library/ccm-mult-vocab.scm.  Library: compact-groups (CL2D-HILBERT, CL2D-SET and
;;; CL2D-CLASS are assigned there).
;;; Load window: after structure-library/cl2-direct-vocab.  Nothing is cited.
;;;
;;;   MULT-GRAPH(omega, cA, mu, f)    Ex 5.1: the graph of M(f) on CL2D-HILBERT(omega, cA, mu):
;;;                                   dom M(f) = { psi in L^2 : f psi in L^2 }, M(f) psi = f psi, as classes:
;;;                                   the pairs [class(g), class(f g)] with g and f g square integrable.
;;;
;;; Binders cqmp_ cqmg_ cqmx_ (shared with ccm-vocab.scm, used by no other file).

(def-functoid 'MULT-GRAPH '(omega cA mu f)
  '(SEP cqmp_ (CARTESIAN (VEC (CL2D-HILBERT omega cA mu)) (VEC (CL2D-HILBERT omega cA mu)))
     (FORSOME cqmg_ (AND (IN cqmg_ (CL2D-SET omega cA mu))
       (AND (= (NTH 1 cqmp_) (CL2D-CLASS omega cA mu cqmg_))
       (AND (IN (VNB-LAMBDA cqmx_ omega (* (f cqmx_) (cqmg_ cqmx_))) (CL2D-SET omega cA mu))
            (= (NTH 2 cqmp_) (CL2D-CLASS omega cA mu (VNB-LAMBDA cqmx_ omega (* (f cqmx_) (cqmg_ cqmx_)))))))))))
(notation! 'MULT-GRAPH 'kind 'functoid 'arity 4
           'english "the graph of the multiplication operator by $4 on L^2 of $3" 'tex "M({$4})")
