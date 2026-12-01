;;; cg-pw-vocab.scm -- the Peter-Weyl main line (compact-groups notes, ch. 2 s.2; Example 2.3, Theorem 2.7):
;;; the composition operator of a measure-preserving map on complex L^2, the LEFT REGULAR representation of
;;; a compact metric group, and the CONVOLUTION OPERATOR K_f.  DEFINITIONS ONLY.  Agent CG-PW, 2026-11-29
;;; (new definitions, the user's to confirm).
;;; DESTINATION: structure-library/cg-pw-vocab.scm.  Library: compact-groups.
;;; Load window: after structure-library/cg-haar-vocab (HAAR-MEASURE), l2c-vocab (CL2-HILBERT),
;;; l2-integral-operator (CL2-INT-OP), isom2-vocab (METRIC-GROUP).  Nothing is cited.
;;;
;;;   CL2-COMP-OP(omega, cA, mu, h)   the operator [CLASS u, CLASS v] |-> [CLASS(u o h), CLASS(v o h)] on
;;;                                   CL2-HILBERT(omega, cA, mu).  It is meant for a measurable h : omega ->
;;;                                   omega that preserves mu (PUSH-FORWARD(omega, cA, mu, h) = mu); the
;;;                                   representative of a class is its CHOICE, and that the value does not
;;;                                   depend on it is the theorem cl2-comp-op-classes.  Generic (any measure).
;;;   LEFT-REGULAR(g)                 the notes' L_G of Example 2.3: a |-> the operator f |-> f(a^-1 .) on
;;;                                   HAAR-L2(g), i.e. CL2-COMP-OP at x |-> a^-1 x.
;;;   CONV-KERNEL(g, f)               the real kernel (x, y) |-> f(y^-1 x) on G x G.
;;;   ZERO-KERNEL(g)                  the kernel 0 on G x G.
;;;   CONV-OP(g, f)                   the notes' K_f, [K_f psi](x) = int f(y^-1 x) psi(y) dmu(y), for a REAL
;;;                                   function f: CL2-INT-OP of the complex kernel CONV-KERNEL(g, f) + i 0
;;;                                   on two copies of (G, Borel, Haar).  (The notes' proof of 2.7 takes f
;;;                                   real, non-negative and symmetric.)
;;;
;;; A group element is a point of PTS(METRIC-GROUP-MS g) (== CARR g, mg-ms-pts), as in the haar files.
;;; The binders pwz_ (of the composite) and hqx_ (of the translation) are those of push-forward.scm and of
;;; cg-haar.scm's statements, so that their theorems apply literally.  Binders cco*_, lrg_ lra_, cvk*_,
;;; cvo*_ are used by no other file.

(def-functoid 'CL2-COMP-OP '(ccoom_ ccoca_ ccomu_ ccoh_)
  '(VNB-LAMBDA ccoz_ (VEC (CL2-HILBERT ccoom_ ccoca_ ccomu_))
     (LIST (CLASS (SIP-SETOID (L2-SPACE ccoom_ ccoca_ ccomu_))
                  (VNB-LAMBDA pwz_ ccoom_ ((CHOICE (NTH 1 ccoz_)) (ccoh_ pwz_))))
           (CLASS (SIP-SETOID (L2-SPACE ccoom_ ccoca_ ccomu_))
                  (VNB-LAMBDA pwz_ ccoom_ ((CHOICE (NTH 2 ccoz_)) (ccoh_ pwz_)))))))
(notation! 'CL2-COMP-OP 'kind 'functoid 'arity 4
           'english "the composition operator of $4 on the complex L^2 of $3" 'tex "C_{$4}")

(def-functoid 'LEFT-REGULAR '(lrg_)
  '(VNB-LAMBDA lra_ (PTS (METRIC-GROUP-MS lrg_))
     (CL2-COMP-OP (PTS (METRIC-GROUP-MS lrg_)) (BOREL-SETS (METRIC-GROUP-MS lrg_)) (HAAR-MEASURE lrg_)
                  (VNB-LAMBDA hqx_ (PTS (METRIC-GROUP-MS lrg_)) ((OPR lrg_) ((INV lrg_) lra_) hqx_)))))
(notation! 'LEFT-REGULAR 'kind 'functoid 'arity 1 'english "the left regular representation of $1"
           'tex "L_{$1}")

(def-functoid 'CONV-KERNEL '(cvkg_ cvkf_)
  '(VNB-LAMBDA cvkw_ (CARTESIAN (PTS (METRIC-GROUP-MS cvkg_)) (PTS (METRIC-GROUP-MS cvkg_)))
     (cvkf_ ((OPR cvkg_) ((INV cvkg_) (NTH 2 cvkw_)) (NTH 1 cvkw_)))))
(notation! 'CONV-KERNEL 'kind 'functoid 'arity 2 'english "the convolution kernel (x, y) |-> $2(y^-1 x) of $1")

(def-functoid 'ZERO-KERNEL '(cvkg_)
  '(VNB-LAMBDA cvkw_ (CARTESIAN (PTS (METRIC-GROUP-MS cvkg_)) (PTS (METRIC-GROUP-MS cvkg_))) 0))
(notation! 'ZERO-KERNEL 'kind 'functoid 'arity 1 'english "the zero kernel on $1 x $1")

(def-functoid 'CONV-OP '(cvog_ cvof_)
  '(CL2-INT-OP (PTS (METRIC-GROUP-MS cvog_)) (BOREL-SETS (METRIC-GROUP-MS cvog_)) (HAAR-MEASURE cvog_)
               (PTS (METRIC-GROUP-MS cvog_)) (BOREL-SETS (METRIC-GROUP-MS cvog_)) (HAAR-MEASURE cvog_)
               (CONV-KERNEL cvog_ cvof_) (ZERO-KERNEL cvog_)))
(notation! 'CONV-OP 'kind 'functoid 'arity 2 'english "the convolution operator by $2 on L^2($1)"
           'tex "K_{$2}")
