;;; cg-seq-product-vocab.scm -- THE PRODUCT OF A SEQUENCE of metric groups.
;;; Bundle B38 (draft: B36), 2026-12-14.  DEFINITIONS ONLY: no proof, no support, no axiom.
;;; Destination: structure-library/cg-seq-product-vocab.scm.  Library: compact-groups.
;;; Load window: after isom2-vocab (MAKE-METRIC-GROUP) and product-metric (PRODUCT-CARRIER, PRODUCT-METRIC).
;;;
;;; Source: F. J. Thayer, "Compact Groups and their Representations", Corollary 2.9.
;;;
;;;   METRIC-GROUP-MS-SEQ(gs)     n |-> the metric space of gs(n)
;;;   GROUP-SEQ-PROD(gs)          the sequences x with x(n) in gs(n), with the coordinatewise operations: a GROUP 4-tuple
;;;   METRIC-GROUP-SEQ-PROD(gs)   that group with the distance of PRODUCT-METRIC, the sum of 2^-(n+1) d_n/(1 + d_n); convergence is coordinatewise

(def-functoid 'METRIC-GROUP-MS-SEQ '(cgms_)
  '(VNB-LAMBDA cgmn_ NN (METRIC-GROUP-MS (cgms_ cgmn_))))

(def-functoid 'GROUP-SEQ-PROD '(cgms_)
  '(LIST (PRODUCT-CARRIER (METRIC-GROUP-MS-SEQ cgms_))
         (VNB-LAMBDA (LIST cgmx_ cgmy_) (CARTESIAN (PRODUCT-CARRIER (METRIC-GROUP-MS-SEQ cgms_)) (PRODUCT-CARRIER (METRIC-GROUP-MS-SEQ cgms_)))
           (VNB-LAMBDA cgmn_ NN ((OPR (cgms_ cgmn_)) (cgmx_ cgmn_) (cgmy_ cgmn_))))
         (VNB-LAMBDA cgmn_ NN (IDEN (cgms_ cgmn_)))
         (VNB-LAMBDA cgmx_ (PRODUCT-CARRIER (METRIC-GROUP-MS-SEQ cgms_))
           (VNB-LAMBDA cgmn_ NN ((INV (cgms_ cgmn_)) (cgmx_ cgmn_))))))

(def-functoid 'METRIC-GROUP-SEQ-PROD '(cgms_)
  '(MAKE-METRIC-GROUP (PRODUCT-METRIC (METRIC-GROUP-MS-SEQ cgms_)) (GROUP-SEQ-PROD cgms_)))

(notation! 'METRIC-GROUP-MS-SEQ 'kind 'functoid 'arity 1 'english "the sequence of the metric spaces of the metric groups $1")
(notation! 'GROUP-SEQ-PROD 'kind 'functoid 'arity 1 'english "the product of the groups of the sequence $1, with the coordinatewise operations")
(notation! 'METRIC-GROUP-SEQ-PROD 'kind 'functoid 'arity 1 'english "the product of the sequence $1 of metric groups")
