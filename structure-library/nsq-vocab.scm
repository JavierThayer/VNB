;;; nsq-vocab.scm -- NORMED AND BANACH SPACES OVER A NORMED FIELD K, R-OR-C, AND THE QUOTIENT OF A
;;; SEMINORMED MODULE BY THE NULL VECTORS OF ITS SEMINORM.  DEFINITIONS ONLY: no proof, no support, no axiom.
;;; Agent LP-1, 2026-12-09 (new definitions, the user's to confirm).  DESTINATION:
;;; structure-library/nsq-vocab.scm.  Library: analysis.
;;; Load window: after structure-library/la-z3-vocab (QUOTIENT-MODULE, QMOD-SETOID), structure-library/setoid
;;; (DESCEND), structure-library/normed-ag-metric (NAG-METRIC-SPACE), structure-library/metric-completeness
;;; (IS-COMPLETE), structure-library/seminorm-hahn-banach (IS-SEMINORM, the hypothesis of the quotient theorem);
;;; before structure-library/lp-vocab.  Nothing is cited.
;;;
;;; THE SHAPE.  A normed space over K is the seven-tuple of NORMED-VECTOR-SPACE (normed-vector-space.scm):
;;;     1 SCAL  2 VEC  3 VADD  4 VZERO  5 VNEG  6 ACT  7 VNRM
;;; with SCAL the ring view of K and the homogeneity law read through K's absolute value FNRM(K) -- the law
;;; of IS-NORM-ON (ccr-ch3b-vocab.scm) and of IS-SEMINORM (seminorm-hahn-banach.scm).  For K = the reals it is
;;; a NORMED-VECTOR-SPACE (FNRM = abs); for K = the complex numbers its realification is a
;;; COMPLEX-NORMED-VECTOR-SPACE (cnvs-vocab.scm, CMOD-CNVS).  The tree had no Banach predicate over a general
;;; scalar field (COMPLEX-BANACH-SPACE is the complex one, on the realified eight-tuple); this is it.
;;;
;;;   IS-RC-FIELD(K)                K is R or C: K = RR-NORMED-FIELD or K = CC-NORMED-FIELD.  The scalar
;;;                                 fields of the L^p spaces of this wave (the textbook's "K = R or C").
;;;   MODULE-WITH-NORM(m, nu)       the seven-tuple [SCAL m, VEC m, VADD m, VZERO m, VNEG m, ACT m, nu]
;;;                                 (the layout of MODULE-WITH-FORM, ipf-vocab.scm, with a norm for the form).
;;;   UNDERLYING-MODULE(v)          the first six slots of a seven-tuple v: its module.
;;;   UNDERLYING-NAG(v)             [VEC v, VADD v, VZERO v, VNEG v, VNRM v]: its additive normed group
;;;                                 (NORMED-AG's layout), whose NAG-METRIC-SPACE is the metric of the norm.
;;;   IS-NORMED-SPACE-OVER(K, v)    K is a normed field, UNDERLYING-MODULE(v) a module, SCAL v the ring view
;;;                                 of K, VNRM v : VEC v -> RR nonnegative, definite, subadditive and
;;;                                 homogeneous: ||c x|| = |c|_K ||x||.
;;;   IS-BANACH-SPACE-OVER(K, v)    a normed space over K whose metric NAG-METRIC-SPACE(UNDERLYING-NAG v) is
;;;                                 complete.
;;;   SEMINORM-NULLS(m, p)          { x in VEC m : p(x) = 0 }, the null vectors of a seminorm (a submodule).
;;;   SEMINORM-QNORM(m, p)          the seminorm read on the classes modulo the null vectors:
;;;                                 DESCEND(QMOD-SETOID(m, SEMINORM-NULLS(m, p)), p).
;;;   SEMINORM-QUOTIENT(m, p)       m / ker p with the induced norm: the six slots of the QUOTIENT-MODULE
;;;                                 (la-z3-vocab.scm) written out, and SEMINORM-QNORM at slot 7 (it is
;;;                                 MODULE-WITH-NORM(QUOTIENT-MODULE(m, ker p), SEMINORM-QNORM(m, p)) unfolded,
;;;                                 so that each slot reads off in one step).  A normed space over K when p is a
;;;                                 seminorm over K (theorem seminorm-quotient-is-normed-space).
;;;
;;; BINDERS: nsq?_ (nsqm_ nsqf_ nsqv_ nsqp_ nsqx_ nsqy_ nsqr_), used by nothing else in the tree.

(def-predicate 'IS-RC-FIELD '(nsqk_)
  '(OR (= nsqk_ RR-NORMED-FIELD) (= nsqk_ CC-NORMED-FIELD)))
(notation! 'IS-RC-FIELD 'kind 'predicate 'arity 1
           'english "$1 is the real or the complex normed field"
           'tex "{$1} \\in \\{\\mathbb{R}_{\\mathrm{nf}}, \\mathbb{C}_{\\mathrm{nf}}\\}")

(def-functoid 'MODULE-WITH-NORM '(nsqm_ nsqf_)
  '(LIST (SCAL nsqm_) (VEC nsqm_) (VADD nsqm_) (VZERO nsqm_) (VNEG nsqm_) (ACT nsqm_) nsqf_))
(notation! 'MODULE-WITH-NORM 'kind 'functoid 'arity 2
           'english "$1 with the norm $2" 'tex "({$1}, {$2})")

(def-functoid 'UNDERLYING-MODULE '(nsqv_)
  '(LIST (SCAL nsqv_) (VEC nsqv_) (VADD nsqv_) (VZERO nsqv_) (VNEG nsqv_) (ACT nsqv_)))
(notation! 'UNDERLYING-MODULE 'kind 'functoid 'arity 1
           'english "the vector space underlying $1")

(def-functoid 'UNDERLYING-NAG '(nsqv_)
  '(LIST (VEC nsqv_) (VADD nsqv_) (VZERO nsqv_) (VNEG nsqv_) (VNRM nsqv_)))
(notation! 'UNDERLYING-NAG 'kind 'functoid 'arity 1
           'english "the normed additive group underlying $1")

(def-predicate 'IS-NORMED-SPACE-OVER '(nsqk_ nsqv_)
  (conjuncts->and
    (list
      '(IS-NORMED-FIELD nsqk_)
      '(IS-MODULE (UNDERLYING-MODULE nsqv_))
      '(= (SCAL nsqv_) (NORMED-FIELD-AS-COMMUTATIVE-RING nsqk_))
      '(IN (VNRM nsqv_) (FUN (VEC nsqv_) RR))
      '(FORALL nsqx_ (IMPLIES (IN nsqx_ (VEC nsqv_)) (<= 0 ((VNRM nsqv_) nsqx_))))
      '(FORALL nsqx_ (IMPLIES (IN nsqx_ (VEC nsqv_)) (IFF (= ((VNRM nsqv_) nsqx_) 0) (= nsqx_ (VZERO nsqv_)))))
      '(FORALL nsqx_ (IMPLIES (IN nsqx_ (VEC nsqv_)) (FORALL nsqy_ (IMPLIES (IN nsqy_ (VEC nsqv_))
         (<= ((VNRM nsqv_) ((VADD nsqv_) nsqx_ nsqy_)) (+ ((VNRM nsqv_) nsqx_) ((VNRM nsqv_) nsqy_)))))))
      '(FORALL nsqr_ (IMPLIES (IN nsqr_ (CARR nsqk_)) (FORALL nsqx_ (IMPLIES (IN nsqx_ (VEC nsqv_))
         (= ((VNRM nsqv_) ((ACT nsqv_) nsqr_ nsqx_)) (* ((FNRM nsqk_) nsqr_) ((VNRM nsqv_) nsqx_))))))))))
(notation! 'IS-NORMED-SPACE-OVER 'kind 'predicate 'arity 2
           'english "$2 is a normed vector space over $1")

(def-predicate 'IS-BANACH-SPACE-OVER '(nsqk_ nsqv_)
  '(AND (IS-NORMED-SPACE-OVER nsqk_ nsqv_)
        (IS-COMPLETE (NAG-METRIC-SPACE (UNDERLYING-NAG nsqv_)))))
(notation! 'IS-BANACH-SPACE-OVER 'kind 'predicate 'arity 2
           'english "$2 is a Banach space over $1")

(def-functoid 'SEMINORM-NULLS '(nsqm_ nsqp_)
  '(SEP nsqx_ (VEC nsqm_) (= (nsqp_ nsqx_) 0)))
(notation! 'SEMINORM-NULLS 'kind 'functoid 'arity 2
           'english "the null vectors of the seminorm $2 on $1" 'tex "\\ker {$2}")

(def-functoid 'SEMINORM-QNORM '(nsqm_ nsqp_)
  '(DESCEND (QMOD-SETOID nsqm_ (SEMINORM-NULLS nsqm_ nsqp_)) nsqp_))
(notation! 'SEMINORM-QNORM 'kind 'functoid 'arity 2
           'english "the norm induced by $2 on the classes modulo its null vectors")

(def-functoid 'SEMINORM-QUOTIENT '(nsqm_ nsqp_)
  '(LIST (SCAL nsqm_)
         (QUOTIENT (QMOD-SETOID nsqm_ (SEMINORM-NULLS nsqm_ nsqp_)))
         (QMOD-VADD nsqm_ (SEMINORM-NULLS nsqm_ nsqp_))
         (CLASS (QMOD-SETOID nsqm_ (SEMINORM-NULLS nsqm_ nsqp_)) (VZERO nsqm_))
         (QMOD-VNEG nsqm_ (SEMINORM-NULLS nsqm_ nsqp_))
         (QMOD-ACT nsqm_ (SEMINORM-NULLS nsqm_ nsqp_))
         (SEMINORM-QNORM nsqm_ nsqp_)))
(notation! 'SEMINORM-QUOTIENT 'kind 'functoid 'arity 2
           'english "the quotient of $1 by the null vectors of $2, with the induced norm"
           'tex "{$1}/\\ker {$2}")
