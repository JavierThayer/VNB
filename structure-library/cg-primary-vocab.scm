;;; cg-primary-vocab.scm -- IRREDUCIBLE SUBSPACES and PRIMARY COMPONENTS of a unitary representation.
;;; Bundle B28, 2026-12-14.  DEFINITIONS ONLY: no proof, no support, no axiom.
;;; Destination: structure-library/cg-primary-vocab.scm.  Library: compact-groups.
;;; Load window: after cg-rep-vocab (UREP-INVARIANT, UREP-RESTRICT, UREP-CHAR) and cg-fd-vocab (FAMILY-SPAN).
;;;
;;; Source: F. J. Thayer, "Compact Groups and their Representations", Def. 3.37.
;;;
;;;   IRREDUCIBLE-SUBSPACES(g, v, p, f)  the closed invariant subspaces k of v with p|k irreducible of character f
;;;   PRIMARY-COMPONENT(g, v, p, f)      Prim_f(p): the closed linear span of these subspaces
;;;
;;; Irreducibility is written out, as in DUAL-OBJECT, because a separation condition has its binders confined to
;;; sets; irreducible-subspaces-membership states it with IS-IRREDUCIBLE-UREP.

(def-functoid 'IRREDUCIBLE-SUBSPACES '(cgrg_ cgrv_ cgrp_ cgrf_)
  '(SEP cgrk_ (POWER (VEC cgrv_))
     (AND (UREP-INVARIANT cgrg_ cgrv_ cgrp_ cgrk_)
     (AND (NOT (= (VEC (SUB-CIPS cgrv_ cgrk_)) (MAKE-SET (LIST (VZERO (SUB-CIPS cgrv_ cgrk_))))))
     (AND (FORALL cgrj_ (IMPLIES (IN cgrj_ (POWER (VEC (SUB-CIPS cgrv_ cgrk_))))
            (IMPLIES (UREP-INVARIANT cgrg_ (SUB-CIPS cgrv_ cgrk_) (UREP-RESTRICT cgrg_ cgrv_ cgrp_ cgrk_) cgrj_)
              (OR (= cgrj_ (MAKE-SET (LIST (VZERO (SUB-CIPS cgrv_ cgrk_))))) (= cgrj_ (VEC (SUB-CIPS cgrv_ cgrk_)))))))
          (= (UREP-CHAR cgrg_ (SUB-CIPS cgrv_ cgrk_) (UREP-RESTRICT cgrg_ cgrv_ cgrp_ cgrk_)) cgrf_))))))

(def-functoid 'PRIMARY-COMPONENT '(cgrg_ cgrv_ cgrp_ cgrf_)
  '(CLOSURE (IP-METRIC-SPACE cgrv_)
     (FAMILY-SPAN cgrv_ (IRREDUCIBLE-SUBSPACES cgrg_ cgrv_ cgrp_ cgrf_)
       (VNB-LAMBDA cgrk_ (IRREDUCIBLE-SUBSPACES cgrg_ cgrv_ cgrp_ cgrf_) cgrk_))))

(notation! 'IRREDUCIBLE-SUBSPACES 'kind 'functoid 'arity 4 'english "the irreducible invariant subspaces for $3 with character $4")
(notation! 'PRIMARY-COMPONENT 'kind 'functoid 'arity 4 'english "the primary component of $3 of character $4" 'tex "\\mathrm{Prim}_{$4}($3)")
