;;; cg-fd-vocab.scm -- FINITE-DIMENSIONAL INNER PRODUCT SPACES, the CONJUGATE space, the
;;; HILBERT-SCHMIDT space as an inner product space, and internal Hilbert sums of families.
;;; Agent CG-FD, 2026-11-28 (scratchpad/triage/CG-FD.md; the map CG-MAP-REPORT.md s.4.3, s.4.4).
;;; DEFINITIONS ONLY: no proof, no support, no axiom.
;;; Destination: structure-library/cg-fd-vocab.scm.  Library: operator-algebras.
;;; Load window: after structure-library/th3-vocab (HS-OPS, HS-IP, CANON-ONB, OP-TRACE),
;;; ba-ops-vocab (BOP-SUM, BOP-SCALE, BOP-NEG, BOP-ZERO), hilbert-onb-vocab, closure.
;;;
;;; Source: F. J. Thayer, "Compact Groups and their Representations", ch. 3 (Remark 3.5: the
;;; conjugate space; Def. 3.6 and Prop. 3.7: characters and the HS product), and th-main.pdf s.2.
;;;
;;;   CONJ-ACT(v), CONJ-IP(v)   (c, x) |-> conj(c) . x  and  (x, y) |-> <y, x>
;;;   CONJ-CIPS(v)              the conjugate space: the vectors and the addition of v, the action
;;;                             through conj, the inner product reversed.  Remark 3.5's J is the
;;;                             identity map, read as a conjugate-linear isometry v -> CONJ-CIPS(v).
;;;   HSOPS-VADD, HSOPS-VNEG, HSOPS-ACT, HSOPS-IP   the operations of HS-OPS(v, w) as functions on it
;;;   HS-CIPS(v, w)             HS(v, w) with <S | T>_HS: a COMPLEX-INNER-PRODUCT-SPACE instance
;;;   IS-FINITE-DIM-CIPS(v)     v is a complex inner product space with a finite orthonormal basis
;;;   CIPS-DIM(v)               CARD(CANON-ONB v); every orthonormal basis has that cardinality
;;;   IS-ORTHOGONAL-SUBSPACES(v, ix, kf)   kf(i), i in ix, closed subspaces, pairwise orthogonal
;;;   FAMILY-SPAN(v, ix, kf)    the vectors that are finite sums of vectors of the kf(i) (the finite sum
;;;                             of the module view, so submodule-finsum-closed applies)
;;;   IS-HILBERT-SUM-FAMILY(v, ix, kf)     v is the internal Hilbert sum of kf: an orthogonal family
;;;                             of closed subspaces whose span is dense (closure = VEC v)
;;;
;;; The SCAL slot of both instances is the ring view NORMED-FIELD-AS-COMMUTATIVE-RING(CC-NORMED-
;;; FIELD), never the raw normed field (complex-inner-product.scm, header).
;;;
;;; Binders cfj*_ (conjugate), cfh*_ (HS), cfo*_ (sums), used by no other file.

(def-functoid 'CONJ-ACT '(cfjv_)
  '(VNB-LAMBDA (LIST cfjc_ cfjx_) (CARTESIAN CC (VEC cfjv_)) ((ACT cfjv_) (conjugate cfjc_) cfjx_)))

(def-functoid 'CONJ-IP '(cfjv_)
  '(VNB-LAMBDA (LIST cfjx_ cfjy_) (CARTESIAN (VEC cfjv_) (VEC cfjv_)) ((IP cfjv_) cfjy_ cfjx_)))

(def-functoid 'CONJ-CIPS '(cfjv_)
  '(LIST (NORMED-FIELD-AS-COMMUTATIVE-RING CC-NORMED-FIELD) (VEC cfjv_) (VADD cfjv_) (VZERO cfjv_)
         (VNEG cfjv_) (CONJ-ACT cfjv_) (CONJ-IP cfjv_)))

(def-functoid 'HSOPS-VADD '(cfhv_ cfhw_)
  '(VNB-LAMBDA (LIST cfhs_ cfht_) (CARTESIAN (HS-OPS cfhv_ cfhw_) (HS-OPS cfhv_ cfhw_))
     (BOP-SUM cfhv_ cfhw_ cfhs_ cfht_)))

(def-functoid 'HSOPS-VNEG '(cfhv_ cfhw_)
  '(VNB-LAMBDA cfht_ (HS-OPS cfhv_ cfhw_) (BOP-NEG cfhv_ cfhw_ cfht_)))

(def-functoid 'HSOPS-ACT '(cfhv_ cfhw_)
  '(VNB-LAMBDA (LIST cfhc_ cfht_) (CARTESIAN CC (HS-OPS cfhv_ cfhw_))
     (BOP-SCALE cfhv_ cfhw_ cfhc_ cfht_)))

(def-functoid 'HSOPS-IP '(cfhv_ cfhw_)
  '(VNB-LAMBDA (LIST cfhs_ cfht_) (CARTESIAN (HS-OPS cfhv_ cfhw_) (HS-OPS cfhv_ cfhw_))
     (HS-IP cfhv_ cfhw_ cfhs_ cfht_)))

(def-functoid 'HS-CIPS '(cfhv_ cfhw_)
  '(LIST (NORMED-FIELD-AS-COMMUTATIVE-RING CC-NORMED-FIELD) (HS-OPS cfhv_ cfhw_)
         (HSOPS-VADD cfhv_ cfhw_) (BOP-ZERO cfhv_ cfhw_) (HSOPS-VNEG cfhv_ cfhw_)
         (HSOPS-ACT cfhv_ cfhw_) (HSOPS-IP cfhv_ cfhw_)))

(def-predicate 'IS-FINITE-DIM-CIPS '(cfov_)
  '(AND (IS-COMPLEX-INNER-PRODUCT-SPACE cfov_)
        (FORSOME cfoi_ (AND (IN cfoi_ SET) (AND (IN (CARD cfoi_) NN)
          (FORSOME cfoe_ (IS-ORTHONORMAL-BASIS cfov_ cfoi_ cfoe_)))))))

(def-functoid 'CIPS-DIM '(cfov_)
  '(CARD (CANON-ONB cfov_)))

(def-predicate 'IS-ORTHOGONAL-SUBSPACES '(cfov_ cfoi_ cfok_)
  '(AND (FORALL cfoa_ (IMPLIES (IN cfoa_ cfoi_)
          (AND (IS-SUBMODULE cfov_ (cfok_ cfoa_))
               (IS-CLOSED (IP-METRIC-SPACE cfov_) (cfok_ cfoa_)))))
        (FORALL cfoa_ (IMPLIES (IN cfoa_ cfoi_) (FORALL cfob_ (IMPLIES (IN cfob_ cfoi_)
          (IMPLIES (NOT (= cfoa_ cfob_))
            (FORALL cfox_ (IMPLIES (IN cfox_ (cfok_ cfoa_)) (FORALL cfoy_ (IMPLIES (IN cfoy_ (cfok_ cfob_))
              (= ((IP cfov_) cfox_ cfoy_) 0))))))))))))

(def-functoid 'FAMILY-SPAN '(cfov_ cfoi_ cfok_)
  '(SEP cfox_ (VEC cfov_)
     (FORSOME cfos_ (AND (IN cfos_ SET) (AND (IN (CARD cfos_) NN) (AND (SUBSET cfos_ cfoi_)
       (FORSOME cfof_ (AND (IN cfof_ (FUN cfos_ (VEC cfov_)))
         (AND (FORALL cfoa_ (IMPLIES (IN cfoa_ cfos_) (IN (cfof_ cfoa_) (cfok_ cfoa_))))
              (= cfox_ (FINSUM (MODULE-VECTOR-AG (COMPLEX-INNER-PRODUCT-SPACE-AS-MODULE cfov_)) cfof_ cfos_)))))))))))

(def-predicate 'IS-HILBERT-SUM-FAMILY '(cfov_ cfoi_ cfok_)
  '(AND (IS-ORTHOGONAL-SUBSPACES cfov_ cfoi_ cfok_)
        (= (CLOSURE (IP-METRIC-SPACE cfov_) (FAMILY-SPAN cfov_ cfoi_ cfok_)) (VEC cfov_))))

;;; Notation -- read by wff->english / the proof reader (operators.scm).
(notation! 'CONJ-ACT 'kind 'functoid 'arity 1 'english "the conjugate action of $1")
(notation! 'CONJ-IP 'kind 'functoid 'arity 1 'english "the reversed inner product of $1")
(notation! 'CONJ-CIPS 'kind 'functoid 'arity 1 'english "the conjugate space of $1" 'tex "\\overline{$1}")
(notation! 'HSOPS-VADD 'kind 'functoid 'arity 2 'english "the sum on HS($1, $2)")
(notation! 'HSOPS-VNEG 'kind 'functoid 'arity 2 'english "the negation on HS($1, $2)")
(notation! 'HSOPS-ACT 'kind 'functoid 'arity 2 'english "the scalar action on HS($1, $2)")
(notation! 'HSOPS-IP 'kind 'functoid 'arity 2 'english "the Hilbert-Schmidt inner product on HS($1, $2)")
(notation! 'HS-CIPS 'kind 'functoid 'arity 2 'english "the Hilbert-Schmidt space of $1 and $2" 'tex "HS({$1}, {$2})")
(notation! 'IS-FINITE-DIM-CIPS 'kind 'predicate 'arity 1 'noun "finite-dimensional inner product space" 'article "a")
(notation! 'CIPS-DIM 'kind 'functoid 'arity 1 'english "the dimension of $1" 'tex "\\dim {$1}")
(notation! 'IS-ORTHOGONAL-SUBSPACES 'kind 'predicate 'arity 3
           'english "$3 is a family of mutually orthogonal closed subspaces of $1 indexed by $2")
(notation! 'FAMILY-SPAN 'kind 'functoid 'arity 3 'english "the span of the family $3 in $1")
(notation! 'IS-HILBERT-SUM-FAMILY 'kind 'predicate 'arity 3 'english "$1 is the Hilbert sum of the family $3")
