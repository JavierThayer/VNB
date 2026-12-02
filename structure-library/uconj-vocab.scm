;;; uconj-vocab.scm -- conjugation of an operator by a unitary map, the conjugated representation, and the
;;; natural composition operator and left regular representation on the direct complex L^2 (compact-groups
;;; notes, ch. 2 s.2, Example 2.3 and Theorem 2.7 on HAAR-L2D).  DEFINITIONS ONLY: no proof, no support, no
;;; axiom.  Agent UCONJ, 2026-12-01.
;;; DESTINATION: structure-library/uconj-vocab.scm.  Library: compact-groups (CL2D-COMP-OP and LEFT-REGULAR-D
;;; need CL2D-HILBERT / HAAR-L2D of cl2-direct-vocab, which is compact-groups).
;;; Load window: after structure-library/cl2-direct-vocab (CL2D-HILBERT, CL2D-CLASS, HAAR-L2D) and
;;; structure-library/cg-pw-vocab (for symmetry with LEFT-REGULAR; nothing of it is used).  Nothing is cited.
;;;
;;;   UNITARY-CONJ(w, u, r, t)         the conjugate u t r of an operator t on v, as an operator on w: the map
;;;                                    y |-> u(t(r y)) on VEC w.  Meant for a unitary u : v -> w with two-sided
;;;                                    inverse r (r = u^-1; in a Hilbert space r = OP-ADJOINT(v, w, u)).
;;;   UREP-UNITARY-CONJ(g, w, u, r, p) the representation a |-> u p(a) r of the group g on w.
;;;   CL2D-COMP-OP(omega, cA, mu, h)   the composition operator [f] |-> [f o h] on the direct complex L^2,
;;;                                    CL2D-HILBERT(omega, cA, mu); the representative is the CHOICE of the class.
;;;   LEFT-REGULAR-D(g)                the left regular representation of Example 2.3 on HAAR-L2D(g):
;;;                                    a |-> ([f] |-> [x |-> f(a^-1 x)]).
;;;   CONV-OP-D(g, f)                  the convolution operator K_f of Theorem 2.7 on HAAR-L2D(g):
;;;                                    [h] |-> [x |-> int f(y^-1 x) h(y) dmu(y)] (COMPLEX-INTEGRAL, h the CHOICE).
;;;
;;; The binders pwz_ (of the composite) and hqx_ (of the translation) are those of push-forward.scm, cg-pw-vocab
;;; and cg-haar.scm, so that their theorems apply literally.  Binders ucj*_ and cvd*_ are used by no other file.
;;; CONV-OP-D also needs COMPLEX-INTEGRAL (structure-library/complex-measure.scm).

(def-functoid 'UNITARY-CONJ '(ucjw_ ucju_ ucjr_ ucjt_)
  '(VNB-LAMBDA ucjy_ (VEC ucjw_) (ucju_ (ucjt_ (ucjr_ ucjy_)))))
(notation! 'UNITARY-CONJ 'kind 'functoid 'arity 4
           'english "the conjugate $2 $4 $3 of the operator $4, an operator on $1" 'tex "{$2}\\,{$4}\\,{$3}")

(def-functoid 'UREP-UNITARY-CONJ '(ucjg_ ucjw_ ucju_ ucjr_ ucjp_)
  '(VNB-LAMBDA ucja_ (PTS (METRIC-GROUP-MS ucjg_)) (UNITARY-CONJ ucjw_ ucju_ ucjr_ (ucjp_ ucja_))))
(notation! 'UREP-UNITARY-CONJ 'kind 'functoid 'arity 5
           'english "the representation a |-> $3 $5(a) $4 of $1 on $2")

(def-functoid 'CL2D-COMP-OP '(ucjom_ ucjca_ ucjmu_ ucjh_)
  '(VNB-LAMBDA ucjz_ (VEC (CL2D-HILBERT ucjom_ ucjca_ ucjmu_))
     (CL2D-CLASS ucjom_ ucjca_ ucjmu_ (VNB-LAMBDA pwz_ ucjom_ ((CHOICE ucjz_) (ucjh_ pwz_))))))
(notation! 'CL2D-COMP-OP 'kind 'functoid 'arity 4
           'english "the composition operator of $4 on the direct complex L^2 of $3" 'tex "C_{$4}")

(def-functoid 'LEFT-REGULAR-D '(ucjg_)
  '(VNB-LAMBDA ucja_ (PTS (METRIC-GROUP-MS ucjg_))
     (CL2D-COMP-OP (PTS (METRIC-GROUP-MS ucjg_)) (BOREL-SETS (METRIC-GROUP-MS ucjg_)) (HAAR-MEASURE ucjg_)
       (VNB-LAMBDA hqx_ (PTS (METRIC-GROUP-MS ucjg_)) ((OPR ucjg_) ((INV ucjg_) ucja_) hqx_)))))
(notation! 'LEFT-REGULAR-D 'kind 'functoid 'arity 1
           'english "the left regular representation of $1 on the direct complex L^2" 'tex "L_{$1}")

;;; K_f on the direct space by its formula: (K_f g)(x) = int f(y^-1 x) g(y) dmu(y), g the CHOICE of the class
(def-functoid 'CONV-OP-D '(ucjg_ ucjf_)
  '(VNB-LAMBDA cvdz_ (VEC (HAAR-L2D ucjg_))
     (CL2D-CLASS (PTS (METRIC-GROUP-MS ucjg_)) (BOREL-SETS (METRIC-GROUP-MS ucjg_)) (HAAR-MEASURE ucjg_)
       (VNB-LAMBDA cvdx_ (PTS (METRIC-GROUP-MS ucjg_))
         (COMPLEX-INTEGRAL (PTS (METRIC-GROUP-MS ucjg_)) (BOREL-SETS (METRIC-GROUP-MS ucjg_)) (HAAR-MEASURE ucjg_)
           (VNB-LAMBDA cvdy_ (PTS (METRIC-GROUP-MS ucjg_))
             (* (ucjf_ ((OPR ucjg_) ((INV ucjg_) cvdy_) cvdx_)) ((CHOICE cvdz_) cvdy_))))))))
(notation! 'CONV-OP-D 'kind 'functoid 'arity 2
           'english "the convolution operator by $2 on the direct L^2($1)" 'tex "K^{D}_{$2}")
