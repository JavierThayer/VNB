;;; ordered-geometry.scm -- ORDERED-GEOMETRY: a set of points with a ternary betweenness
;;; relation, and the surface vocabulary of the Sylvester-Gallai port (betweenness,
;;; collinearity, collinear sets, the line through two points, the two definitions of a line).
;;;
;;; Source: the IMPS theories geometry-1 .. geometry-5 of ~/imps/geometry/presentation.t
;;; (axioms, `coll', `coll_set', `le', `line').  Port plan: scratchpad/sylvester/MAP.md,
;;; sections 1.1-1.3.  Definitions only: every proof is in theorem-library/og-*.scm.
;;;
;;; THE LAWS ARE HYPOTHESES OF THE STRUCTURE.  The eleven IMPS axioms are ONE def-predicate
;;; on loose data, `is-ordered-betweenness(bt, pp)', folded into IS-ORDERED-GEOMETRY by the
;;; `property' clause, as `is-metric' is folded into IS-METRIC-SPACE.  Each axiom is then a
;;; THEOREM projected out of IS-ORDERED-GEOMETRY (og-at-least-two-points .. og-weak-pasch,
;;; theorem-library/og-foundations.scm), modulo 0.  Nothing here is asserted.
;;;
;;; Accessor indices: PTS -> 1 (shared with METRIC-SPACE, SETOID, TOP-SPACE), BTW -> 2.
;;; BTW(g) is a set of TRIPLES (LIST x y z) of points: the n-ary relation slot kind
;;; (structures.scm, 2026-12-06, gap G1), typed by IS-ORDERED-GEOMETRY as
;;; BTW(g) in POWER(CARTESIAN(PTS g, PTS g, PTS g)).  The generated arrow
;;; IS-HOM-ORDERED-GEOMETRY(a, b, f) says that f maps betweenness triples to betweenness
;;; triples; its category laws are proven in theorem-library/hom-kinds.scm.

;;; =======================================================================
;;; Collinearity on loose data, and the eleven laws.
;;; =======================================================================

;; bt-coll(bt, x, y, z): one of the three betweenness triples that do not differ by
;; symmetry holds.  The IMPS `coll' (presentation.t), on a loose relation `bt'.
(def-predicate 'BT-COLL '(bt x y z)
  '(OR (IN (LIST x y z) bt) (OR (IN (LIST y x z) bt) (IN (LIST x z y) bt))))

;; is-ordered-betweenness(bt, pp): the eleven axioms of IMPS geometry-1, -2, -4, -5 on the
;; points pp and the triples bt.  Every universal is guarded in pp; the conjunction and
;; every disjunction are nested binary.  In order (IMPS axiom names):
;;   A1  at-least-two-points          A7  existence-middle
;;   A2  distinctness-1-2             A8  switching
;;   A3  distinctness-1-3             A9  a-point-separates-a-line-or
;;   A4  symmetry-of-betweeness       A10 a-point-separates-a-line-not-both
;;   A5  anti-cyclic                  A11 weak-pasch
;;   A6  existence-left
;; In A11 the IMPS `f in le(d, e)' is written out as the membership condition of the line
;; through d and e (MAP.md 1.1: IMPS's le(d, e) is undefined at d = e, but d = e contradicts
;; the hypotheses, so the inline form is equivalent).
(def-predicate 'IS-ORDERED-BETWEENNESS '(bt pp)
  '(AND
    ;; A1
    (FORSOME oa_ (AND (IN oa_ pp) (FORSOME ob_ (AND (IN ob_ pp) (NOT (= oa_ ob_))))))
    (AND
     ;; A2
     (FORALL ox_ (IMPLIES (IN ox_ pp) (FORALL oy_ (IMPLIES (IN oy_ pp) (FORALL oz_ (IMPLIES (IN oz_ pp)
       (IMPLIES (IN (LIST ox_ oy_ oz_) bt) (NOT (= ox_ oy_)))))))))
     (AND
      ;; A3
      (FORALL ox_ (IMPLIES (IN ox_ pp) (FORALL oy_ (IMPLIES (IN oy_ pp) (FORALL oz_ (IMPLIES (IN oz_ pp)
        (IMPLIES (IN (LIST ox_ oy_ oz_) bt) (NOT (= ox_ oz_)))))))))
      (AND
       ;; A4
       (FORALL ox_ (IMPLIES (IN ox_ pp) (FORALL oy_ (IMPLIES (IN oy_ pp) (FORALL oz_ (IMPLIES (IN oz_ pp)
         (IFF (IN (LIST ox_ oy_ oz_) bt) (IN (LIST oz_ oy_ ox_) bt))))))))
       (AND
        ;; A5
        (FORALL ox_ (IMPLIES (IN ox_ pp) (FORALL oy_ (IMPLIES (IN oy_ pp) (FORALL oz_ (IMPLIES (IN oz_ pp)
          (IMPLIES (IN (LIST ox_ oy_ oz_) bt) (NOT (IN (LIST oy_ ox_ oz_) bt)))))))))
        (AND
         ;; A6
         (FORALL ox_ (IMPLIES (IN ox_ pp) (FORALL oy_ (IMPLIES (IN oy_ pp)
           (IMPLIES (NOT (= ox_ oy_)) (FORSOME ob_ (AND (IN ob_ pp) (IN (LIST ob_ ox_ oy_) bt))))))))
         (AND
          ;; A7
          (FORALL ox_ (IMPLIES (IN ox_ pp) (FORALL oy_ (IMPLIES (IN oy_ pp)
            (IMPLIES (NOT (= ox_ oy_)) (FORSOME oa_ (AND (IN oa_ pp) (IN (LIST ox_ oa_ oy_) bt))))))))
          (AND
           ;; A8
           (FORALL ox_ (IMPLIES (IN ox_ pp) (FORALL oy_ (IMPLIES (IN oy_ pp)
             (FORALL oa_ (IMPLIES (IN oa_ pp) (FORALL ob_ (IMPLIES (IN ob_ pp)
               (IMPLIES (NOT (= oa_ ob_))
                 (IMPLIES (BT-COLL bt ox_ oy_ oa_)
                   (IMPLIES (BT-COLL bt ox_ oy_ ob_) (BT-COLL bt oa_ ob_ ox_))))))))))))
           (AND
            ;; A9
            (FORALL oa_ (IMPLIES (IN oa_ pp) (FORALL ob_ (IMPLIES (IN ob_ pp)
              (FORALL om_ (IMPLIES (IN om_ pp) (FORALL op_ (IMPLIES (IN op_ pp)
                (IMPLIES (IN (LIST oa_ om_ ob_) bt)
                  (IMPLIES (BT-COLL bt oa_ ob_ op_)
                    (IMPLIES (NOT (= op_ om_))
                      (OR (IN (LIST oa_ om_ op_) bt) (IN (LIST op_ om_ ob_) bt)))))))))))))
            (AND
             ;; A10
             (FORALL oa_ (IMPLIES (IN oa_ pp) (FORALL ob_ (IMPLIES (IN ob_ pp)
               (FORALL om_ (IMPLIES (IN om_ pp) (FORALL op_ (IMPLIES (IN op_ pp)
                 (IMPLIES (IN (LIST oa_ om_ ob_) bt)
                   (IMPLIES (BT-COLL bt oa_ ob_ op_)
                     (IMPLIES (IN (LIST oa_ om_ op_) bt)
                       (NOT (IN (LIST op_ om_ ob_) bt)))))))))))))
             ;; A11
             (FORALL oa_ (IMPLIES (IN oa_ pp) (FORALL ob_ (IMPLIES (IN ob_ pp)
               (FORALL oc_ (IMPLIES (IN oc_ pp) (FORALL od_ (IMPLIES (IN od_ pp)
                 (FORALL oe_ (IMPLIES (IN oe_ pp)
                   (IMPLIES (NOT (BT-COLL bt oa_ ob_ oc_))
                     (IMPLIES (NOT (= oa_ ob_))
                       (IMPLIES (IN (LIST ob_ oc_ od_) bt)
                         (IMPLIES (IN (LIST oa_ oe_ oc_) bt)
                           (FORSOME of_ (AND (IN of_ pp)
                             (AND (OR (= of_ od_) (OR (= of_ oe_) (BT-COLL bt od_ oe_ of_)))
                                  (IN (LIST oa_ of_ ob_) bt)))))))))))))))))))))))))))))

;;; =======================================================================
;;; The structure.
;;; =======================================================================

(declare-structure ORDERED-GEOMETRY
  (carriers PTS)
  (relation BTW PTS PTS PTS)
  (property is-ordered-betweenness BTW PTS))

;;; =======================================================================
;;; Surface vocabulary (MAP.md 1.2).  Each is a def-predicate, so `mac-h' unfolds it in a
;;; hypothesis, except LINE-THROUGH, a def-functoid whose unfold equation and membership
;;; iff are proven theorems (og-line-through-unfold, og-line-through-mem).
;;; =======================================================================

;; is-between(g, a, b, c): b lies between a and c.  IMPS bet(a, b, c).
(def-predicate 'IS-BETWEEN '(g a b c)
  '(IN (LIST a b c) (BTW g)))

;; is-collinear(g, a, b, c): IMPS coll(a, b, c).
(def-predicate 'IS-COLLINEAR '(g a b c)
  '(BT-COLL (BTW g) a b c))

;; is-collinear-set(g, s): any three pairwise distinct members of s are collinear.
;; IMPS coll_set.
(def-predicate 'IS-COLLINEAR-SET '(g s)
  '(FORALL ocx_ (IMPLIES (IN ocx_ s) (FORALL ocy_ (IMPLIES (IN ocy_ s) (FORALL ocz_ (IMPLIES (IN ocz_ s)
     (IMPLIES (NOT (= ocx_ ocy_)) (IMPLIES (NOT (= ocx_ ocz_)) (IMPLIES (NOT (= ocy_ ocz_))
       (IS-COLLINEAR g ocx_ ocy_ ocz_)))))))))))

;; line-through(g, a, b): the points equal to a or to b or collinear with them.  IMPS le(a, b).
;; IMPS leaves le(a, a) undefined; here it is TOTAL and equals {a} (coll(a, a, p) is false),
;; so the theorems that IMPS guards by definedness hold unguarded or carry `not(a = b)'
;; where the definedness had content (MAP.md 1.3).
(def-functoid 'LINE-THROUGH '(g a b)
  '(SEP ltx_ (PTS g) (OR (= ltx_ a) (OR (= ltx_ b) (IS-COLLINEAR g a b ltx_)))))

;; is-line(g, l): l is the line through two distinct points.  The PRIMARY notion of a line
;; (the IMPS sort `lines', and lines-are-le read as a definition).
(def-predicate 'IS-LINE '(g l)
  '(FORSOME ila_ (AND (IN ila_ (PTS g)) (FORSOME ilb_ (AND (IN ilb_ (PTS g))
     (AND (NOT (= ila_ ilb_)) (= l (LINE-THROUGH g ila_ ilb_))))))))

;; is-maximal-collinear-set(g, l): l is a collinear set of points contained in no larger
;; collinear set of points.  The SECOND definition of a line, IMPS `line'; the two are
;; equivalent (og-line-iff-maximal-collinear).
(def-predicate 'IS-MAXIMAL-COLLINEAR-SET '(g l)
  '(AND (SUBSET l (PTS g))
        (AND (IS-COLLINEAR-SET g l)
             (FORALL mcs_ (IMPLIES (IN mcs_ (POWER (PTS g)))
               (IMPLIES (IS-COLLINEAR-SET g mcs_) (IMPLIES (SUBSET l mcs_) (= l mcs_))))))))

;;; -----------------------------------------------------------------------
;;; Notation -- read by wff->english / the proof reader (operators.scm).
(notation! 'IS-ORDERED-GEOMETRY 'noun "ordered geometry" 'article "an")
(notation! 'BT-COLL 'kind 'predicate 'arity 4
           'english "$2, $3, $4 are collinear for the betweenness relation $1")
(notation! 'IS-ORDERED-BETWEENNESS 'kind 'predicate 'arity 2
           'english "$1 is an ordered betweenness relation on $2")
(notation! 'IS-BETWEEN 'kind 'predicate 'arity 4 'english "$3 lies between $2 and $4 in $1")
(notation! 'IS-COLLINEAR 'kind 'predicate 'arity 4 'english "$2, $3, $4 are collinear in $1")
(notation! 'IS-COLLINEAR-SET 'kind 'predicate 'arity 2 'english "$2 is a collinear set of $1")
(notation! 'LINE-THROUGH 'kind 'functoid 'arity 3 'english "the line through $2 and $3 in $1")
(notation! 'IS-LINE 'kind 'predicate 'arity 2 'english "$2 is a line of $1")
(notation! 'IS-MAXIMAL-COLLINEAR-SET 'kind 'predicate 'arity 2
           'english "$2 is a maximal collinear set of $1")
(notation! 'IS-HOM-ORDERED-GEOMETRY 'kind 'predicate 'arity 3
           'english "$3 is an ordered-geometry morphism from $1 to $2")

;;; =======================================================================
;;; Connecting lines (MAP.md 1.2; Sylvester-Gallai port, batch C).  IMPS connecting%lines,
;;; on%connecting%line, connecting%lines%through, on%connecting%line%through
;;; (~/imps/geometry/cardinality.t).  Each is a def-functoid; its membership iff is a
;;; proven theorem (og-connecting-lines-mem, og-on-connecting-line-mem,
;;; og-connecting-lines-through-mem, og-on-connecting-line-through-mem,
;;; theorem-library/og-connecting.scm), which is what `mac-h'-style reasoning cites.
;;; =======================================================================

;; connecting-lines(g, s): the lines of g that meet s in at least two points.  A SEP over
;; POWER(PTS g), hence a set.  The guard card(...) in nn beside 2 <= card(...) is needed:
;; for an infinite intersection 2 <= card compares an ordinal outside RR (MAP.md 1.2).
;; IMPS: connecting%lines(s) = indic{ll, line(ll) and 2 <= f_card{s inters ll}}.
(def-functoid 'CONNECTING-LINES '(g s)
  '(SEP clm_ (POWER (PTS g))
     (AND (IS-LINE g clm_)
          (AND (IN (CARD (INTERSECTION s clm_)) NN) (<= 2 (CARD (INTERSECTION s clm_)))))))

;; on-connecting-line(g, s): the points of g on some connecting line of s.
(def-functoid 'ON-CONNECTING-LINE '(g s)
  '(SEP oclx_ (PTS g) (FORSOME oclm_ (AND (IN oclm_ (CONNECTING-LINES g s)) (IN oclx_ oclm_)))))

;; connecting-lines-through(g, s, p): the connecting lines of s through the point p.
(def-functoid 'CONNECTING-LINES-THROUGH '(g s p)
  '(SEP cltm_ (CONNECTING-LINES g s) (IN p cltm_)))

;; on-connecting-line-through(g, s, p): the points of g on some connecting line of s through p.
(def-functoid 'ON-CONNECTING-LINE-THROUGH '(g s p)
  '(SEP ocltx_ (PTS g)
     (FORSOME ocltm_ (AND (IN ocltm_ (CONNECTING-LINES-THROUGH g s p)) (IN ocltx_ ocltm_)))))

(notation! 'CONNECTING-LINES 'kind 'functoid 'arity 2
           'english "the lines of $1 meeting $2 in at least two points")
(notation! 'ON-CONNECTING-LINE 'kind 'functoid 'arity 2
           'english "the points of $1 on a line meeting $2 in at least two points")
(notation! 'CONNECTING-LINES-THROUGH 'kind 'functoid 'arity 3
           'english "the lines of $1 through $3 meeting $2 in at least two points")
(notation! 'ON-CONNECTING-LINE-THROUGH 'kind 'functoid 'arity 3
           'english "the points of $1 on a line through $3 meeting $2 in at least two points")
