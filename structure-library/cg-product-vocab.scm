;;; cg-product-vocab.scm -- THE PRODUCT of two metric groups and THE OUTER TENSOR PRODUCT of two unitary representations.
;;; Bundle B32 (draft: B30), 2026-12-14.  DEFINITIONS ONLY: no proof, no support, no axiom.
;;; Destination: structure-library/cg-product-vocab.scm.  Library: compact-groups.
;;; Load window: after isom2-vocab (MAKE-METRIC-GROUP), group-zpow-vocab (GROUP-PROD), product2-vocab (PRODUCT2-MS) and
;;; cg-rep-vocab (UREP-TENSOR).
;;;
;;; Source: F. J. Thayer, "Compact Groups and their Representations", formula (57).
;;;
;;;   METRIC-GROUP-PROD(g, h)               the direct product g x h with the distance max(d(a, a'), d(b, b'))
;;;   UREP-OUTER-TENSOR(g, v, p, h, w, q)   the representation (a, b) |-> p(a) (x) q(b) of g x h on the space HS-CIPS(CONJ-CIPS v, w)
;;;                                         of UREP-TENSOR: the tensor product of the representations p o pr_1 and q o pr_2 of g x h

(def-functoid 'METRIC-GROUP-PROD '(cgkg_ cgkh_)
  '(MAKE-METRIC-GROUP (PRODUCT2-MS (METRIC-GROUP-MS cgkg_) (METRIC-GROUP-MS cgkh_))
                      (GROUP-PROD (METRIC-GROUP-GROUP cgkg_) (METRIC-GROUP-GROUP cgkh_))))

(def-functoid 'UREP-OUTER-TENSOR '(cgkg_ cgkv_ cgkp_ cgkh_ cgkw_ cgkq_)
  '(UREP-TENSOR (METRIC-GROUP-PROD cgkg_ cgkh_)
     cgkv_ (VNB-LAMBDA cgkz_ (PTS (METRIC-GROUP-MS (METRIC-GROUP-PROD cgkg_ cgkh_))) (cgkp_ (NTH 1 cgkz_)))
     cgkw_ (VNB-LAMBDA cgkz_ (PTS (METRIC-GROUP-MS (METRIC-GROUP-PROD cgkg_ cgkh_))) (cgkq_ (NTH 2 cgkz_)))))

(notation! 'METRIC-GROUP-PROD 'kind 'functoid 'arity 2 'english "the product metric group of $1 and $2" 'tex "$1 \\times $2")
(notation! 'UREP-OUTER-TENSOR 'kind 'functoid 'arity 6 'english "the outer tensor product of the representation $3 of $1 and the representation $6 of $4"
           'tex "$3 \\mathbin{\\widehat{\\otimes}} $6")
