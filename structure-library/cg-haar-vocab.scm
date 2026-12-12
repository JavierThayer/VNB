;;; cg-haar-vocab.scm -- the Haar MEASURE of a compact metric group, its L^2 space, and the complex L^2 vector
;;; of a complex function (compact-groups notes, Def. 1.7, Remark 1.8, Theorem 1.9, Corollary 1.10; th-main
;;; Teorema 3.56, Prop. 3.58).  DEFINITIONS ONLY.  Agent CG-1, 2026-11-28 (new definitions, the user's to confirm).
;;; DESTINATION: structure-library/cg-haar-vocab.scm.  Library: compact-groups.
;;; Load window: after structure-library/hc3-vocab (HAAR-INTEGRAL), isom2-vocab (METRIC-GROUP-MS), measure
;;; (IS-MEASURE), metric-borel (BOREL-SETS), l2c-vocab (CL2-HILBERT) and l2-space vocabulary (L2-CLASS).
;;; Nothing is cited.
;;;
;;; G is a compact METRIC-GROUP (decision D1 of the map, the user's 2026-11-28); its points are
;;; PTS(METRIC-GROUP-MS G) (= CARR G, mg-ms-pts), the notation of the Haar-integral files.  In a metric space
;;; the Baire sets are the Borel sets (baire-borel-metric, the notes' Remark 1.8), so the notes' Baire measure
;;; is a measure on BOREL-SETS(METRIC-GROUP-MS G).
;;;
;;;   LEFT-TRANSLATE(G, a, E)    the set aE = {a x : x in E} (the notes' g^-1 A with g^-1 = a).
;;;   RIGHT-TRANSLATE(G, E, b)   the set Eb = {x b : x in E}.
;;;   IS-HAAR-MEASURE(G, nu)     the notes' Def. 1.7, normalised: G a compact metric group, nu a (countably
;;;                              additive, non-negative) measure on the Borel sets of G, nu(G) = 1, and
;;;                              nu(aE) = nu(E) for every a in G and Borel E.
;;;   HAAR-MEASURE(G)            the unique such nu (IOTA; unique by haar-measure-unique, exists by
;;;                              haar-measure-exists: the notes' Theorem 1.9).
;;;   HAAR-L2(G)                 the complex Hilbert space L^2(G, HAAR-MEASURE G): CL2-HILBERT of the Borel
;;;                              sets and the Haar measure (the user's SIP design of 10-18; no new space).
;;;   (CL2-VEC, the complex L^2 vector of a complex function, is generic: cl2-vec-vocab.scm, library
;;;   measure.)
;;;
;;; BINDERS: ltg_ lta_ lte_ lty_ ltx_ rtg_ rte_ rtb_ rty_ rtx_ hmsg_ hmsn_ hmsa_ hmse_ hmsm_ hlg_
;;; Used by nothing else in the tree.

(def-functoid 'LEFT-TRANSLATE '(ltg_ lta_ lte_)
  '(SEP lty_ (PTS (METRIC-GROUP-MS ltg_))
        (FORSOME ltx_ (AND (IN ltx_ lte_) (= lty_ ((OPR ltg_) lta_ ltx_))))))
(notation! 'LEFT-TRANSLATE 'kind 'functoid 'arity 3 'english "the left translate by $2 of the set $3 in $1"
           'tex "{$2}{$3}")

(def-functoid 'RIGHT-TRANSLATE '(rtg_ rte_ rtb_)
  '(SEP rty_ (PTS (METRIC-GROUP-MS rtg_))
        (FORSOME rtx_ (AND (IN rtx_ rte_) (= rty_ ((OPR rtg_) rtx_ rtb_))))))
(notation! 'RIGHT-TRANSLATE 'kind 'functoid 'arity 3 'english "the right translate by $3 of the set $2 in $1"
           'tex "{$2}{$3}")

(def-predicate 'IS-HAAR-MEASURE '(hmsg_ hmsn_)
  '(AND (IS-METRIC-GROUP hmsg_)
     (AND (IS-COMPACT (METRIC-GROUP-MS hmsg_))
       (AND (IS-MEASURE (PTS (METRIC-GROUP-MS hmsg_)) (BOREL-SETS (METRIC-GROUP-MS hmsg_)) hmsn_)
         (AND (= (hmsn_ (PTS (METRIC-GROUP-MS hmsg_))) 1)
              (FORALL hmsa_ (IMPLIES (IN hmsa_ (PTS (METRIC-GROUP-MS hmsg_)))
                (FORALL hmse_ (IMPLIES (IN hmse_ (BOREL-SETS (METRIC-GROUP-MS hmsg_)))
                  (= (hmsn_ (LEFT-TRANSLATE hmsg_ hmsa_ hmse_)) (hmsn_ hmse_)))))))))))
(notation! 'IS-HAAR-MEASURE 'kind 'predicate 'arity 2 'english "$2 is a Haar probability measure of $1")

(def-functoid 'HAAR-MEASURE '(hlg_)
  '(IOTA hmsm_ (IS-HAAR-MEASURE hlg_ hmsm_)))
(notation! 'HAAR-MEASURE 'kind 'functoid 'arity 1 'english "the Haar measure of $1" 'tex "\\mu_{$1}")

(def-functoid 'HAAR-L2 '(hlg_)
  '(CL2-HILBERT (PTS (METRIC-GROUP-MS hlg_)) (BOREL-SETS (METRIC-GROUP-MS hlg_)) (HAAR-MEASURE hlg_)))
(notation! 'HAAR-L2 'kind 'functoid 'arity 1 'english "the space L^2 of the Haar measure of $1"
           'tex "\\mathbf{L}^{2}($1, \\mathbb{R})_{\\mathbb{C}}")   ; FNSPACE-2: CL2-HILBERT, the complexified model
