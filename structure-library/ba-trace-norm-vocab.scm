;;; ba-trace-norm-vocab.scm -- B18 (2026-12-13): the trace norm, submodules as modules, and the complex normed spaces
;;; L(H), K(H), T(H) and L*(H) of F. J. Thayer, "Banach Algebras and Applications" (docs/BanachAlgebras.pdf), chapter 5,
;;; sections 6 and 7.  DEFINITIONS ONLY: no proof, no support, no axiom.  Library: operator-algebras.
;;; DESTINATION: structure-library/ba-trace-norm-vocab.scm.
;;; Load window: after structure-library/cnvs-vocab (CMOD-CNVS, CNVS-BOUNDED-OPS, CNVS-OPNORM), ca5-function-spaces
;;; (CC-FN-MODULE), ba-optop-vocab (BH-MODULE, CC-SN-MODULE, ULTRAWEAK-DUAL), th3-vocab (ABS-OP, OP-TRACE, COMPACT-OPS,
;;; TRACE-CLASS-OPS).
;;;
;;;   TRACE-NORM(v, S)        (136): ||S||_T = tr |S|
;;;   SUB-MODULE(m, s)        the submodule s of m as a module, with the operations of m restricted to s
;;;   CC-CNVS                 the complex field with |.| as a complex normed space
;;;   CNVS-DUAL(x)            X*: the bounded linear functionals on x, pointwise operations, the norm CNVS-OPNORM
;;;   BH-CNVS(v)              L(H) with the operator norm
;;;   COMPACT-OPS-CNVS(v)     K(H) with the operator norm
;;;   TRACE-CLASS-CNVS(v)     T(H) with the trace norm
;;;   PREDUAL-CNVS(v)         s.7: L*(H), the ultraweakly continuous functionals, with the norm inherited from L(H)*
;;;   PREDUAL-EVAL(v)         (142), (143): h : L(H) -> L*(H)*, [h(T)](phi) = phi(T)
;;;   IS-CNVS-ISOMETRIC-ISO(x, y, t)  t is a bounded linear operator from x onto y that preserves the norm
;;;
;;; The dual of a complex normed ALGEBRA is CDUAL-VEC / CDUAL-NORM (ba-vocab); CNVS-DUAL is the dual of a
;;; COMPLEX-NORMED-VECTOR-SPACE, whose scalars act by CACT and not ACT, and its norm is CNVS-OPNORM, a supremum in RR, where
;;; CDUAL-NORM is an ESUP over an image of the unit ball.  No theorem identifies the two for L(H).
;;; Binders trn*_, used by no other file.

(def-functoid 'TRACE-NORM '(trnv_ trns_)
  '(OP-TRACE trnv_ (ABS-OP trnv_ trns_)))

(def-functoid 'SUB-MODULE '(trnm_ trns_)
  '(LIST (SCAL trnm_) trns_
         (VNB-LAMBDA (LIST trnx_ trny_) (CARTESIAN trns_ trns_) ((VADD trnm_) trnx_ trny_))
         (VZERO trnm_)
         (VNB-LAMBDA trnx_ trns_ ((VNEG trnm_) trnx_))
         (VNB-LAMBDA (LIST trnc_ trnx_) (CARTESIAN (CARR (SCAL trnm_)) trns_) ((ACT trnm_) trnc_ trnx_))))

;;; WITNESS (2026-12-15): a constant denotes, so its right side must.  Proved before the definition, without the constant.
(sp (make-wff (let ((t '(CMOD-CNVS CC-SN-MODULE (VNB-LAMBDA trnz_ CC (magnitude trnz_))))) (list '= t t))))
(fact 'cc-is-set)
(fact 'cc-is-normed-field)
(dk-cite! 'normed-field-as-commutative-ring-is-commutative-ring 'CC-NORMED-FIELD)
(dk-cite! 'commutative-ring-is-ring '(NORMED-FIELD-AS-COMMUTATIVE-RING CC-NORMED-FIELD))
(dk-cite! 'ring-as-module-is-module '(NORMED-FIELD-AS-COMMUTATIVE-RING CC-NORMED-FIELD))
(dk-have! '(IS-MODULE CC-SN-MODULE) (lambda () (subst (dk-cite! 'cc-sn-module-def)) (dk-ass!)))
(fact 'rr-is-normed-field)
(dk-cite! 'normed-field-as-commutative-ring-is-commutative-ring 'RR-NORMED-FIELD)
(rfl)
(qed 'cc-cnvs-denotes)
(definition-witness! 'CC-CNVS 'cc-cnvs-denotes)
(def-constant 'CC-CNVS
  (list 'cc-cnvs-def
        '(== CC-CNVS (CMOD-CNVS CC-SN-MODULE (VNB-LAMBDA trnz_ CC (magnitude trnz_))))))

(def-functoid 'CNVS-DUAL '(trnx_)
  '(CMOD-CNVS (CC-FN-MODULE (VEC trnx_) (CNVS-BOUNDED-OPS trnx_ CC-CNVS))
              (VNB-LAMBDA trnf_ (CNVS-BOUNDED-OPS trnx_ CC-CNVS) (CNVS-OPNORM trnx_ CC-CNVS trnf_))))

(def-functoid 'BH-CNVS '(trnv_)
  '(CMOD-CNVS (BH-MODULE trnv_) (VNB-LAMBDA trnt_ (BOUNDED-OPS trnv_ trnv_) (OPNORM trnv_ trnv_ trnt_))))

(def-functoid 'COMPACT-OPS-CNVS '(trnv_)
  '(CMOD-CNVS (SUB-MODULE (BH-MODULE trnv_) (COMPACT-OPS trnv_ trnv_))
              (VNB-LAMBDA trnt_ (COMPACT-OPS trnv_ trnv_) (OPNORM trnv_ trnv_ trnt_))))

(def-functoid 'TRACE-CLASS-CNVS '(trnv_)
  '(CMOD-CNVS (SUB-MODULE (BH-MODULE trnv_) (TRACE-CLASS-OPS trnv_))
              (VNB-LAMBDA trnt_ (TRACE-CLASS-OPS trnv_) (TRACE-NORM trnv_ trnt_))))

(def-functoid 'PREDUAL-CNVS '(trnv_)
  '(CMOD-CNVS (CC-FN-MODULE (BOUNDED-OPS trnv_ trnv_) (ULTRAWEAK-DUAL trnv_))
              (VNB-LAMBDA trnf_ (ULTRAWEAK-DUAL trnv_) (CNVS-OPNORM (BH-CNVS trnv_) CC-CNVS trnf_))))

(def-functoid 'PREDUAL-EVAL '(trnv_)
  '(VNB-LAMBDA trnt_ (BOUNDED-OPS trnv_ trnv_) (VNB-LAMBDA trnf_ (ULTRAWEAK-DUAL trnv_) (trnf_ trnt_))))

(def-predicate 'IS-CNVS-ISOMETRIC-ISO '(trnx_ trny_ trnt_)
  '(AND (IN trnt_ (CNVS-BOUNDED-OPS trnx_ trny_))
   (AND (FORALL trnp_ (IMPLIES (IN trnp_ (VEC trnx_)) (= ((VNRM trny_) (trnt_ trnp_)) ((VNRM trnx_) trnp_))))
        (FORALL trnq_ (IMPLIES (IN trnq_ (VEC trny_))
          (FORSOME trnp_ (AND (IN trnp_ (VEC trnx_)) (= (trnt_ trnp_) trnq_))))))))

(notation! 'TRACE-NORM 'kind 'functoid 'arity 2 'english "the trace norm of $2" 'tex "\\lVert {$2} \\rVert_{T}")
(notation! 'SUB-MODULE 'kind 'functoid 'arity 2 'english "the submodule $2 of $1, as a module")
(notation! 'CC-CNVS 'kind 'constant 'arity 0 'english "the complex numbers as a complex normed vector space" 'tex "\\mathbb{C}")
(notation! 'CNVS-DUAL 'kind 'functoid 'arity 1 'english "the dual space of $1" 'tex "{$1}^{*}")
(notation! 'BH-CNVS 'kind 'functoid 'arity 1 'english "the normed space of bounded operators on $1" 'tex "L({$1})")
(notation! 'COMPACT-OPS-CNVS 'kind 'functoid 'arity 1 'english "the normed space of compact operators on $1" 'tex "K({$1})")
(notation! 'TRACE-CLASS-CNVS 'kind 'functoid 'arity 1 'english "the trace-class operators on $1 with the trace norm" 'tex "T({$1})")
(notation! 'PREDUAL-CNVS 'kind 'functoid 'arity 1 'english "the normed space of ultraweakly continuous functionals on the bounded operators on $1" 'tex "L_{*}({$1})")
(notation! 'PREDUAL-EVAL 'kind 'functoid 'arity 1 'english "the map taking an operator on $1 to evaluation at it")
(notation! 'IS-CNVS-ISOMETRIC-ISO 'kind 'predicate 'arity 3 'english "$3 is an isometric isomorphism from $1 onto $2")
