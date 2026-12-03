;;; kl-vocab.scm -- POSITIVE DEFINITE KERNELS (th-main Def 2.74).  Wave KL (2026-12-02), agent KL-HS, step 0.
;;; Destination: structure-library/kl-vocab.scm.  Library: operator-algebras.
;;; Load window: anywhere after the CC vocabulary (CONJUGATE), FINSUM and cc-nag (normed-ag-as-abelian-group);
;;; nothing in the tree cites it.  Vocabulary only: no proof.  The laws are theorem-library/kl-pd-kernel.scm
;;; (scratchpad/kl/hs/klh-pd.scm).
;;;
;;; Def 2.74.  X a set.  K : X x X -> C is POSITIVE DEFINITE when it is conjugate symmetric,
;;; K(y, x) = conj K(x, y), and
;;;      sum_{i,j} conj(c_i) c_j K(x_i, x_j) >= 0
;;; for every finite family x_1 .. x_n of points of X and c_1 .. c_n of complex numbers.
;;;
;;; The finite family is indexed by an arbitrary FINITE SET S (S in SET, CARD(S) in NN) rather than by
;;; {1 .. n}: the two readings are equivalent (a bijection with ORD-SEGMENT(CARD S)), and the finite-set
;;; form is the one the finite-sum laws (finsum-insert-ptwise, finsum-singleton-ptwise) speak about.
;;; Points repeat freely (p need not be injective).  K is applied at the PAIR, K([x, y]), as the L^2
;;; kernels of l2-integral-operator.scm are.  The sum is FINSUM over normed-ag-as-abelian-group(cc-nag)
;;; (cc-nag-ag-is-abelian-group, cc-nag-ag-opr).  ">= 0" is "in RR and 0 <= ".

(define klv-ag '(NORMED-AG-AS-ABELIAN-GROUP CC-NAG))
(define klv-quad
  (list 'FINSUM klv-ag
        (list 'VNB-LAMBDA 'klhi_ 'klhs_
              (list 'FINSUM klv-ag
                    '(VNB-LAMBDA klhj_ klhs_
                       (* (* (CONJUGATE (klhc_ klhi_)) (klhc_ klhj_)) (klhk_ (LIST (klhp_ klhi_) (klhp_ klhj_)))))
                    'klhs_))
        'klhs_))

(def-predicate 'IS-POSITIVE-DEFINITE-KERNEL '(klhx_ klhk_)
  (list 'AND '(IN klhk_ (FUN (CARTESIAN klhx_ klhx_) CC))
    (list 'AND
      '(FORALL klha_ (IMPLIES (IN klha_ klhx_) (FORALL klhb_ (IMPLIES (IN klhb_ klhx_)
         (= (klhk_ (LIST klhb_ klha_)) (CONJUGATE (klhk_ (LIST klha_ klhb_))))))))
      (list 'FORALL 'klhs_ (list 'IMPLIES '(IN klhs_ SET) (list 'IMPLIES '(IN (CARD klhs_) NN)
        (list 'FORALL 'klhp_ (list 'IMPLIES '(IN klhp_ (FUN klhs_ klhx_))
          (list 'FORALL 'klhc_ (list 'IMPLIES '(IN klhc_ (FUN klhs_ CC))
            (list 'AND (list 'IN klv-quad 'RR) (list '<= 0 klv-quad))))))))))))

(notation! 'IS-POSITIVE-DEFINITE-KERNEL 'kind 'predicate 'arity 2
           'english "$2 is a positive definite kernel on $1" 'tex "{$2} \\text{ is a positive definite kernel on } {$1}")
