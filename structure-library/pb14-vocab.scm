;;; pb14-vocab.scm -- F-SPACES, MEAGER SUBSETS, BOUNDED AND EQUICONTINUOUS SETS IN A TOPOLOGICAL VECTOR SPACE
;;; (topological-vector-space.pdf Thm 4.7, 4.9, Def 4.10, 4.12, Thm 4.15, Def A.1).  DEFINITIONS ONLY.
;;; Library: compact-groups, with its user theorem-library/partial-b14-fspaces.  Load window: after
;;; structure-library/tvs-vocab (IS-TVS), metric-completeness (IS-COMPLETE) and ba-optop-vocab (TOP-CLOSURE).
;;;
;;;   IS-F-SPACE(fld, m, t)         a topological vector space whose topology is defined by a complete
;;;                                 translation-invariant metric (no local convexity)
;;;   IS-TOP-NOWHERE-DENSE(t, a)    the closure of a has no nonempty open subset
;;;   IS-TOP-MEAGER(t, a)           a is contained in a countable union of nowhere dense sets (Def A.1; the
;;;                                 metric-space notion is IS-MEAGER)
;;;   IS-TVS-BOUNDED(m, t, b)       Def 4.12: b is inside r . V, some scalar r, for every neighbourhood V of 0
;;;   IS-TVS-EQUICONTINUOUS(m, t, p, s, ss)   Def 4.10: ss a set of linear maps from (m, t) to (p, s)
;;;   PRODUCT2-TOP(s, t)            the product topology of two spaces
;;; Binders p4d_ p4x_ p4y_ p4z_ p4u_ p4v_ p4w_ p4n_ p4e_ p4b_ p4r_ p4t_ p4p_ are used by nothing else.

(def-predicate 'IS-F-SPACE '(fld m t)
  (conjuncts->and
    (list
      '(IS-TVS fld m t)
      (list 'FORSOME 'p4d_
        (conjuncts->and
          (list
            '(IN p4d_ SET)
            '(IS-COMPLETE p4d_)
            '(= (PTS p4d_) (VEC m))
            (forall-guarded '(p4x_ p4y_ p4z_)
              '((IN p4x_ (VEC m)) (IN p4y_ (VEC m)) (IN p4z_ (VEC m)))
              '(= ((DIST p4d_) ((VADD m) p4x_ p4z_) ((VADD m) p4y_ p4z_)) ((DIST p4d_) p4x_ p4y_)))
            '(= (OPENS (METRIC-TOP p4d_)) (OPENS t))))))))
(notation! 'IS-F-SPACE 'kind 'predicate 'arity 3
           'english "($2, $3) is an F-space over $1")

(def-predicate 'IS-TOP-NOWHERE-DENSE '(t a)
  '(AND (IS-TOP-SPACE t) (AND (SUBSET a (PTS t))
     (FORALL p4u_ (IMPLIES (IN p4u_ (OPENS t)) (IMPLIES (SUBSET p4u_ (TOP-CLOSURE t a)) (= p4u_ EMPTY-SET)))))))
(notation! 'IS-TOP-NOWHERE-DENSE 'kind 'predicate 'arity 2 'english "$2 is nowhere dense in $1")

(def-predicate 'IS-TOP-MEAGER '(t a)
  '(AND (IS-TOP-SPACE t) (AND (SUBSET a (PTS t))
     (FORSOME p4e_ (AND (IN p4e_ (FUN NN (POWER (PTS t))))
       (AND (FORALL p4n_ (IMPLIES (IN p4n_ NN) (IS-TOP-NOWHERE-DENSE t (p4e_ p4n_))))
            (FORALL p4x_ (IMPLIES (IN p4x_ a) (FORSOME p4n_ (AND (IN p4n_ NN) (IN p4x_ (p4e_ p4n_))))))))))))
(notation! 'IS-TOP-MEAGER 'kind 'predicate 'arity 2 'english "$2 is meager in $1")

(def-predicate 'IS-TVS-BOUNDED '(m t b)
  '(AND (SUBSET b (VEC m))
     (FORALL p4v_ (IMPLIES (IN p4v_ (OPENS t)) (IMPLIES (IN (VZERO m) p4v_)
       (FORSOME p4r_ (AND (IN p4r_ (CARR (SCAL m)))
         (FORALL p4b_ (IMPLIES (IN p4b_ b) (FORSOME p4x_ (AND (IN p4x_ p4v_) (= p4b_ ((ACT m) p4r_ p4x_)))))))))))))
(notation! 'IS-TVS-BOUNDED 'kind 'predicate 'arity 3 'english "$3 is bounded in the topological vector space ($1, $2)")

(def-predicate 'IS-TVS-EQUICONTINUOUS '(m t p s ss)
  '(AND (FORALL p4t_ (IMPLIES (IN p4t_ ss) (IS-LINEAR-MAP m p p4t_)))
     (FORALL p4w_ (IMPLIES (IN p4w_ (OPENS s)) (IMPLIES (IN (VZERO p) p4w_)
       (FORSOME p4v_ (AND (IN p4v_ (OPENS t)) (AND (IN (VZERO m) p4v_)
         (FORALL p4t_ (IMPLIES (IN p4t_ ss) (FORALL p4x_ (IMPLIES (IN p4x_ p4v_) (IN (p4t_ p4x_) p4w_)))))))))))))
(notation! 'IS-TVS-EQUICONTINUOUS 'kind 'predicate 'arity 5
           'english "$5 is an equicontinuous set of linear maps from ($1, $2) to ($3, $4)")

(def-functoid 'PRODUCT2-TOP '(s t)
  '(LIST (CARTESIAN (PTS s) (PTS t))
         (SEP p4u_ (POWER (CARTESIAN (PTS s) (PTS t)))
           (FORALL p4p_ (IMPLIES (IN p4p_ p4u_)
             (FORSOME p4v_ (AND (IN p4v_ (OPENS s)) (AND (IN (NTH 1 p4p_) p4v_)
               (FORSOME p4w_ (AND (IN p4w_ (OPENS t)) (AND (IN (NTH 2 p4p_) p4w_)
                 (SUBSET (CARTESIAN p4v_ p4w_) p4u_))))))))))))
(notation! 'PRODUCT2-TOP 'kind 'functoid 'arity 2 'english "the product topology of $1 and $2")
