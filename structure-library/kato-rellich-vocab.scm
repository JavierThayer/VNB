;;; kato-rellich-vocab.scm -- the perturbation of a self-adjoint graph by a relatively bounded operator (th-main 9.5).
;;; Vocabulary only.  (B48, 2026-12-15.)
;;;
;;; An unbounded operator is a graph g in VEC(v) x VEC(v) (ba-cayley-vocab).  b is an operator dom g -> H.
;;;   IS-LINEAR-ON(v, dd, b)       b : dd -> H is additive and homogeneous.
;;;   IS-SYMMETRIC-ON(v, dd, b)    <b x | y> = <x | b y> for x, y in dd.
;;;   GRAPH-PLUS(v, g, b)          the graph of g + b, with the domain of g.
;;;   IS-GRAPH-BOUND(v, g, b, al, be)   (9.9): al, be >= 0 and ||b x||^2 <= al ||y||^2 + be ||x||^2 for (x, y) in g.
;;; Dependencies: ba-cayley-vocab (graphs).  Library: compact-groups.

(def-predicate 'IS-LINEAR-ON '(krv_ krd_ krb_)
  '(AND (IN krb_ (FUN krd_ (VEC krv_)))
        (AND (FORALL krx_ (IMPLIES (IN krx_ krd_) (FORALL kry_ (IMPLIES (IN kry_ krd_)
                (= (krb_ ((VADD krv_) krx_ kry_)) ((VADD krv_) (krb_ krx_) (krb_ kry_)))))))
             (FORALL krc_ (IMPLIES (IN krc_ CC) (FORALL krx_ (IMPLIES (IN krx_ krd_)
                (= (krb_ ((ACT krv_) krc_ krx_)) ((ACT krv_) krc_ (krb_ krx_))))))))))
(def-predicate 'IS-SYMMETRIC-ON '(krv_ krd_ krb_)
  '(FORALL krx_ (IMPLIES (IN krx_ krd_) (FORALL kry_ (IMPLIES (IN kry_ krd_)
     (= ((IP krv_) (krb_ krx_) kry_) ((IP krv_) krx_ (krb_ kry_))))))))
(def-functoid 'GRAPH-PLUS '(krv_ krg_ krb_)
  '(SEP krp_ (CARTESIAN (VEC krv_) (VEC krv_))
     (FORSOME krz_ (AND (IN krz_ (VEC krv_))
       (AND (IN (LIST (NTH 1 krp_) krz_) krg_) (= (NTH 2 krp_) ((VADD krv_) krz_ (krb_ (NTH 1 krp_)))))))))
(def-predicate 'IS-GRAPH-BOUND '(krv_ krg_ krb_ kral_ krbe_)
  '(AND (IN kral_ RR) (AND (<= 0 kral_) (AND (IN krbe_ RR) (AND (<= 0 krbe_)
     (FORALL krx_ (IMPLIES (IN krx_ (VEC krv_)) (FORALL kry_ (IMPLIES (IN kry_ (VEC krv_)) (IMPLIES (IN (LIST krx_ kry_) krg_)
       (<= ((IP krv_) (krb_ krx_) (krb_ krx_)) (+ (* kral_ ((IP krv_) kry_ kry_)) (* krbe_ ((IP krv_) krx_ krx_))))))))))))))

(notation! 'IS-LINEAR-ON 'kind 'predicate 'arity 3 'english "$3 is a linear operator from $2 into $1")
(notation! 'IS-SYMMETRIC-ON 'kind 'predicate 'arity 3 'english "$3 is symmetric on $2 in $1")
(notation! 'GRAPH-PLUS 'kind 'functoid 'arity 3 'english "the graph of $2 + $3" 'tex "{$2}+{$3}")
(notation! 'IS-GRAPH-BOUND 'kind 'predicate 'arity 5 'english "$3 is bounded relative to $2 with the constants $4 and $5")
