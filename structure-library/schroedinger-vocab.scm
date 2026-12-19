;;; schroedinger-vocab.scm -- the Laplacian on L^2(R^n) and the operator of multiplication on a domain (th-main 9.6).
;;; Vocabulary only.  (B48c, 2026-12-15.)
;;;
;;;   MULT-OP-ON(om, ca, mu, dd, b)   the operator M(b) on dd: the class z in dd goes to the class of b f, f the CHOICE of z.
;;;   NEG-LAPLACIAN-TEST(n)           the graph of - Laplacian on the test functions, in L^2(R^n).
;;;   NEG-LAPLACIAN(n)                its closure, the self-adjoint operator - Laplacian.
;;; Dependencies: CL2D-HILBERT, TEST-GRAPH, PARTIAL-D, GRAPH-CLOSURE.  Library: compact-groups.

(def-functoid 'MULT-OP-ON '(slo_ sla_ slm_ sld_ slb_)
  '(VNB-LAMBDA slz_ sld_
     (CL2D-CLASS slo_ sla_ slm_ (VNB-LAMBDA cqmx_ slo_ (* (slb_ cqmx_) ((CHOICE slz_) cqmx_))))))
(def-functoid 'NEG-LAPLACIAN-TEST '(n)
  '(TEST-GRAPH n (FUN (INTERVAL 1 n) RR)
     (VNB-LAMBDA c1cp_ (TEST-FNS n (FUN (INTERVAL 1 n) RR)) (VNB-LAMBDA c1cy_ (FUN (INTERVAL 1 n) RR)
       (FINSUM (NORMED-AG-AS-ABELIAN-GROUP CC-NAG)
         (VNB-LAMBDA fb3w_ (INTERVAL 1 n) (* (- 1) ((PARTIAL-D n (FUN (INTERVAL 1 n) RR) fb3w_ (PARTIAL-D n (FUN (INTERVAL 1 n) RR) fb3w_ c1cp_)) c1cy_)))
         (INTERVAL 1 n))))))
(def-functoid 'NEG-LAPLACIAN '(n)
  '(GRAPH-CLOSURE (CL2D-HILBERT (FUN (INTERVAL 1 n) RR) (BOREL-SETS (RN-MS n)) (LEB n)) (NEG-LAPLACIAN-TEST n)))

(notation! 'MULT-OP-ON 'kind 'functoid 'arity 5 'english "the operator of multiplication by $5 on the domain $4, in L^2 of $3"
           'tex "M({$5})\\restriction_{$4}")
(notation! 'NEG-LAPLACIAN-TEST 'kind 'functoid 'arity 1 'english "the graph of minus the Laplacian on the test functions of R^$1"
           'tex "-\\Delta\\restriction_{\\mathbf{C}_{c}^{\\infty}(\\mathbb{R}^{$1})}")
(notation! 'NEG-LAPLACIAN 'kind 'functoid 'arity 1 'english "the closure in L^2(R^$1) of minus the Laplacian on the test functions"
           'tex "-\\Delta_{\\mathbb{R}^{$1}}")
