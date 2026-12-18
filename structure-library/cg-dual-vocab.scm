;;; cg-dual-vocab.scm -- CHARACTER FUNCTIONS and the DUAL OBJECT of a compact group.
;;; Bundle B24, 2026-12-13.  DEFINITIONS ONLY: no proof, no support, no axiom.
;;; Destination: structure-library/cg-dual-vocab.scm.  Library: compact-groups.
;;; Load window: after structure-library/cg-rep-vocab (IS-UREP, IS-IRREDUCIBLE-UREP, UREP-CHAR).
;;;
;;; Source: F. J. Thayer, "Compact Groups and their Representations", ch. 3: Def. 3.6, Corollary 3.8, Def. 3.33.
;;;
;;;   CHARACTER-FUNCTIONS(g)   the characters of the finite-dimensional unitary representations of g
;;;   DUAL-OBJECT(g)           G^: the characters of the irreducible unitary representations of g
;;;
;;; Both are separated from the set FUN(G, CC), so they are sets: the representations themselves form a
;;; proper class, their character functions do not.  In DUAL-OBJECT irreducibility is written with the invariant
;;; subspaces ranging over the subsets of H_pi, because a separation condition has its binders confined to sets;
;;; dual-object-membership states it with IS-IRREDUCIBLE-UREP.  G a compact METRIC-GROUP in every use.

(def-functoid 'CHARACTER-FUNCTIONS '(cgrg_)
  '(SEP cgrf_ (FUN (PTS (METRIC-GROUP-MS cgrg_)) CC)
     (FORSOME cgrv_ (FORSOME cgrp_
       (AND (IS-UREP cgrg_ cgrv_ cgrp_)
       (AND (IS-FINITE-DIM-CIPS cgrv_)
            (= cgrf_ (UREP-CHAR cgrg_ cgrv_ cgrp_))))))))

(def-functoid 'DUAL-OBJECT '(cgrg_)
  '(SEP cgrf_ (FUN (PTS (METRIC-GROUP-MS cgrg_)) CC)
     (FORSOME cgrv_ (FORSOME cgrp_
       (AND (IS-UREP cgrg_ cgrv_ cgrp_)
       (AND (NOT (= (VEC cgrv_) (MAKE-SET (LIST (VZERO cgrv_)))))
       (AND (FORALL cgrk_ (IMPLIES (IN cgrk_ (POWER (VEC cgrv_)))
              (IMPLIES (UREP-INVARIANT cgrg_ cgrv_ cgrp_ cgrk_)
                (OR (= cgrk_ (MAKE-SET (LIST (VZERO cgrv_)))) (= cgrk_ (VEC cgrv_))))))
            (= cgrf_ (UREP-CHAR cgrg_ cgrv_ cgrp_)))))))))

(notation! 'CHARACTER-FUNCTIONS 'kind 'functoid 'arity 1 'english "the character functions of $1")
(notation! 'DUAL-OBJECT 'kind 'functoid 'arity 1 'english "the dual object of $1" 'tex "\\widehat{$1}")
