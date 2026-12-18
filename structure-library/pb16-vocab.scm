;;; pb16-vocab.scm -- RIEMANN SURFACES AND HOLOMORPHIC MAPS BETWEEN THEM (complex-analysis.pdf section 10.1:
;;; charts, Definitions 10.1, 10.3 and 10.4).  DEFINITIONS ONLY.
;;; Library: complex-analysis, with its user theorem-library/partial-b16-riemann-surfaces.  USES a structure
;;; declaration: never compile this file.
;;;
;;; A Riemann surface is a connected, Hausdorff, second-countable topological space with a holomorphic atlas.
;;; A chart c on the topological space s is a pair [U, phi], U open in s, phi a homeomorphism of U onto an open
;;; subset of CC.
;;;
;;;   IS-HOMEOMORPHISM-T(s, t, f)  f is a homeomorphism of the topological space s onto t (the topological
;;;                                counterpart of the metric IS-HOMEOMORPHISM)
;;;   IS-SECOND-COUNTABLE(s)       s has a countable base of open sets
;;;   CHART-DOM(c), CHART-MAP(c)   the two components U, phi of c
;;;   CHART-IMAGE(c)               phi(U)
;;;   CHART-INV(c)                 the inverse phi^-1 : phi(U) -> U
;;;   IS-CHART(s, c)               c is a chart on s
;;;   ARE-HOLOMORPHICALLY-RELATED(c, d)    Definition 10.1: phi_c o phi_d^-1 is holomorphic on phi_d(U_c n U_d)
;;;   IS-HOLOMORPHIC-ATLAS(s, A)   A is a set of charts on s which covers s and any two members of which are
;;;                                holomorphically related (Definition 10.3 (1), (2)).  Maximality,
;;;                                Definition 10.3 (3), is not required: a maximal atlas is an atlas.
;;;   HOLOMORPHIC-SPACE            [PTS, OPENS, ATLAS]: a topological space with a holomorphic atlas (the surfaces
;;;                                of Definition 10.3); PTS and OPENS are TOP-SPACE's slots 1 and 2
;;;   HS-TOP(m)                    the underlying topological space [PTS m, OPENS m]
;;;   RIEMANN-SURFACE              a HOLOMORPHIC-SPACE which is connected, Hausdorff and second countable
;;;   CHART-EXPR-SET(c, d, u, f)         U_c n u n f^-1(U_d)
;;;   CHART-EXPR-DOM(c, d, u, f)         phi_c(U_c n u n f^-1(U_d))
;;;   CHART-EXPR(c, d, u, f)       the function phi_d o f o phi_c^-1 on CHART-EXPR-DOM(c, d, u, f): display (289)
;;;   IS-HOM-HOLOMORPHIC-SPACE(m, n, f)    Definition 10.4: f : m -> n is holomorphic, i.e. continuous, and
;;;                                phi_d o f o phi_c^-1 is holomorphic for every chart c of m and d of n
;;;   IS-HOM-RIEMANN-SURFACE(m, n, f)      the same between Riemann surfaces
;;;   CC-SURFACE                   the plane CC with the one chart [CC, ID-FUN(CC)]
;;;   HOLOMORPHIC-MAP-ON(m, n, u, f)       the same for f : u -> n, u an open subset of m: the charts of u are the
;;;                                restrictions to u of the charts of m
;;; BINDERS: rsa_ rsb_ rsc_ rsd_ rse_ rsf_ rsg_ rsm_ rsn_ rso_ rsp_ rsq_ rss_ rst_ rsu_ rsw_ rsy_.

(def-predicate 'IS-HOMEOMORPHISM-T '(rss_ rst_ rsf_)
  '(AND (IN rsf_ (BIJECTION (PTS rss_) (PTS rst_)))
   (AND (IS-HOM-TOP-SPACE rss_ rst_ rsf_)
        (IS-HOM-TOP-SPACE rst_ rss_ (INVERSE-BIJ rsf_ (PTS rss_) (PTS rst_))))))
(notation! 'IS-HOMEOMORPHISM-T 'kind 'predicate 'arity 3
           'english "$3 is a homeomorphism from the topological space $1 onto $2")

(def-predicate 'IS-SECOND-COUNTABLE '(rss_)
  '(AND (IS-TOP-SPACE rss_)
        (FORSOME rsb_ (AND (IS-COUNTABLE rsb_)
                      (AND (SUBSET rsb_ (OPENS rss_))
          (FORALL rso_ (IMPLIES (IN rso_ (OPENS rss_)) (FORALL rsp_ (IMPLIES (IN rsp_ rso_)
            (FORSOME rsw_ (AND (IN rsw_ rsb_) (AND (IN rsp_ rsw_) (SUBSET rsw_ rso_)))))))))))))
(notation! 'IS-SECOND-COUNTABLE 'kind 'predicate 'arity 1 'english "$1 is second countable")

(def-functoid 'CHART-DOM '(rsc_) '(NTH 1 rsc_))
(notation! 'CHART-DOM 'kind 'functoid 'arity 1 'english "the domain of the chart $1")
(def-functoid 'CHART-MAP '(rsc_) '(NTH 2 rsc_))
(notation! 'CHART-MAP 'kind 'functoid 'arity 1 'english "the map of the chart $1")
(def-functoid 'CHART-IMAGE '(rsc_) '(IMAGE (CHART-MAP rsc_) (CHART-DOM rsc_)))
(notation! 'CHART-IMAGE 'kind 'functoid 'arity 1 'english "the image of the chart $1")
(def-functoid 'CHART-INV '(rsc_) '(INVERSE-BIJ (CHART-MAP rsc_) (CHART-DOM rsc_) (CHART-IMAGE rsc_)))
(notation! 'CHART-INV 'kind 'functoid 'arity 1 'english "the inverse of the chart $1")

(def-predicate 'IS-CHART '(rss_ rsc_)
  '(AND (IS-TOP-SPACE rss_)
   (AND (= rsc_ (LIST (CHART-DOM rsc_) (CHART-MAP rsc_)))
   (AND (IN (CHART-DOM rsc_) (OPENS rss_))
   (AND (IS-OPEN CC-MS (CHART-IMAGE rsc_))
        (IS-HOMEOMORPHISM-T (SUBSPACE-TOP rss_ (CHART-DOM rsc_))
                            (SUBSPACE-TOP (METRIC-TOP CC-MS) (CHART-IMAGE rsc_))
                            (CHART-MAP rsc_)))))))
(notation! 'IS-CHART 'kind 'predicate 'arity 2 'english "$2 is a chart on $1")

(def-predicate 'ARE-HOLOMORPHICALLY-RELATED '(rsc_ rsd_)
  '(HOLOMORPHIC-ON (IMAGE (CHART-MAP rsd_) (INTERSECTION (CHART-DOM rsc_) (CHART-DOM rsd_)))
     (VNB-LAMBDA rsw_ (IMAGE (CHART-MAP rsd_) (INTERSECTION (CHART-DOM rsc_) (CHART-DOM rsd_)))
       ((CHART-MAP rsc_) ((CHART-INV rsd_) rsw_)))))
(notation! 'ARE-HOLOMORPHICALLY-RELATED 'kind 'predicate 'arity 2
           'english "the charts $1 and $2 are holomorphically related")

(def-predicate 'IS-HOLOMORPHIC-ATLAS '(rss_ rsa_)
  '(AND (IN rsa_ SET)
   (AND (FORALL rsc_ (IMPLIES (IN rsc_ rsa_) (IS-CHART rss_ rsc_)))
   (AND (FORALL rsp_ (IMPLIES (IN rsp_ (PTS rss_))
          (FORSOME rsc_ (AND (IN rsc_ rsa_) (IN rsp_ (CHART-DOM rsc_))))))
        (FORALL rsc_ (IMPLIES (IN rsc_ rsa_) (FORALL rsd_ (IMPLIES (IN rsd_ rsa_)
          (ARE-HOLOMORPHICALLY-RELATED rsc_ rsd_)))))))))
(notation! 'IS-HOLOMORPHIC-ATLAS 'kind 'predicate 'arity 2
           'english "$2 is a holomorphic atlas on the topological space $1")

;;; The laws name the underlying space by its tuple: HS-TOP is declared below.
(declare-structure HOLOMORPHIC-SPACE
  (instance-var s)
  (own-hom)                                  ; declare-hom!, below
  (carriers PTS)
  (family OPENS PTS)
  (constant ATLAS SET)
  (law (IS-TOP-SPACE (LIST (PTS s) (OPENS s))))
  (law (IS-HOLOMORPHIC-ATLAS (LIST (PTS s) (OPENS s)) (ATLAS s))))
(notation! 'IS-HOLOMORPHIC-SPACE 'noun "topological space with a holomorphic atlas" 'article "a")
(notation! 'ATLAS 'kind 'accessor 'arity 1 'english "the atlas of $1")

(def-functoid 'CHART-EXPR-SET '(rsc_ rsd_ rsu_ rsf_)
  '(SEP rsp_ (INTERSECTION (CHART-DOM rsc_) rsu_) (IN (rsf_ rsp_) (CHART-DOM rsd_))))
(notation! 'CHART-EXPR-SET 'kind 'functoid 'arity 4
           'english "the points of $3 in the domain of the chart $1 that $4 maps into the domain of the chart $2")
(def-functoid 'CHART-EXPR-DOM '(rsc_ rsd_ rsu_ rsf_)
  '(IMAGE (CHART-MAP rsc_) (CHART-EXPR-SET rsc_ rsd_ rsu_ rsf_)))
(notation! 'CHART-EXPR-DOM 'kind 'functoid 'arity 4
           'english "the domain of $4, on $3, in the charts $1 and $2")
(def-functoid 'CHART-EXPR '(rsc_ rsd_ rsu_ rsf_)
  '(VNB-LAMBDA rsw_ (CHART-EXPR-DOM rsc_ rsd_ rsu_ rsf_)
     ((CHART-MAP rsd_) (rsf_ ((CHART-INV rsc_) rsw_)))))
(notation! 'CHART-EXPR 'kind 'functoid 'arity 4
           'english "the expression of $4, on $3, in the charts $1 and $2")

;;; Definition 10.4.  IS-HOLOMORPHIC-SPACE of both and f in FUN(PTS rsm_, PTS rsn_) are supplied by declare-hom!.
(declare-hom! 'HOLOMORPHIC-SPACE '(rsm_ rsn_ rsf_)
  '(AND (IS-HOM-TOP-SPACE (LIST (PTS rsm_) (OPENS rsm_)) (LIST (PTS rsn_) (OPENS rsn_)) rsf_)
        (FORALL rsc_ (IMPLIES (IN rsc_ (ATLAS rsm_)) (FORALL rsd_ (IMPLIES (IN rsd_ (ATLAS rsn_))
          (HOLOMORPHIC-ON (CHART-EXPR-DOM rsc_ rsd_ (PTS rsm_) rsf_) (CHART-EXPR rsc_ rsd_ (PTS rsm_) rsf_))))))))
(notation! 'IS-HOM-HOLOMORPHIC-SPACE 'kind 'predicate 'arity 3
           'english "$3 is a holomorphic map from $1 to $2")

(def-constructed-functor 'HS-TOP 'HOLOMORPHIC-SPACE 'TOP-SPACE '(rsm_)
  '(LIST (PTS rsm_) (OPENS rsm_)))
(notation! 'HS-TOP 'kind 'functoid 'arity 1 'english "the topological space of $1")

(def-predicate 'HOLOMORPHIC-MAP-ON '(rsm_ rsn_ rsu_ rsf_)
  '(AND (IS-HOLOMORPHIC-SPACE rsm_)
   (AND (IS-HOLOMORPHIC-SPACE rsn_)
   (AND (IN rsu_ (OPENS rsm_))
   (AND (IS-HOM-TOP-SPACE (SUBSPACE-TOP (HS-TOP rsm_) rsu_) (HS-TOP rsn_) rsf_)
        (FORALL rsc_ (IMPLIES (IN rsc_ (ATLAS rsm_)) (FORALL rsd_ (IMPLIES (IN rsd_ (ATLAS rsn_))
          (HOLOMORPHIC-ON (CHART-EXPR-DOM rsc_ rsd_ rsu_ rsf_) (CHART-EXPR rsc_ rsd_ rsu_ rsf_)))))))))))
(notation! 'HOLOMORPHIC-MAP-ON 'kind 'predicate 'arity 4
           'english "$4 is a holomorphic map from the open subset $3 of $1 to $2")

;;; -----------------------------------------------------------------------
;;; The Riemann surfaces.  Their generated arrows are the arrows of HOLOMORPHIC-SPACE: the holomorphic maps.
(declare-structure RIEMANN-SURFACE
  (instance-var s)
  (same-shape-as HOLOMORPHIC-SPACE)
  (law (IS-HAUSDORFF (LIST (PTS s) (OPENS s))))
  (law (IS-SECOND-COUNTABLE (LIST (PTS s) (OPENS s))))
  (law (IS-CONNECTED-T (LIST (PTS s) (OPENS s)) (PTS s))))
(notation! 'IS-RIEMANN-SURFACE 'noun "Riemann surface" 'article "a")
(notation! 'IS-HOM-RIEMANN-SURFACE 'kind 'predicate 'arity 3
           'english "$3 is a holomorphic map from the Riemann surface $1 to the Riemann surface $2")

;;; -----------------------------------------------------------------------
;;; The complex plane as a Riemann surface: the topology of CC-MS and the one chart [CC, the identity].
;;; WITNESS (2026-12-15): a constant denotes, so its right side must.  Proved before the definition, without the constant.
(sp (make-wff (let ((t '(LIST CC (OPENS (METRIC-TOP CC-MS)) (SINGLETON (LIST CC (ID-FUN CC)))))) (list '= t t))))
(fact 'cc-is-set)
(fact 'cc-is-metric-space)
(dk-cite! 'metric-top-is-top-space 'CC-MS)
(rfl)
(qed 'cc-surface-denotes)
(definition-witness! 'CC-SURFACE 'cc-surface-denotes)
(def-constant 'CC-SURFACE
  (list 'cc-surface-def
        '(== CC-SURFACE (LIST CC (OPENS (METRIC-TOP CC-MS)) (SINGLETON (LIST CC (ID-FUN CC)))))))
(notation! 'CC-SURFACE 'kind 'constant 'arity 0 'english "the Riemann surface CC")
