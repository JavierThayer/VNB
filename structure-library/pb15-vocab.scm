;;; pb15-vocab.scm -- THE SPACES C^k(U) AND C^infinity(U) ON AN OPEN SUBSET U OF R^n WITH THEIR SEMINORMS
;;; (topological-vector-space.pdf Ex 1.7, Prop 1.8, Prop 5.2).  DEFINITIONS ONLY.
;;; Library: compact-groups, with its user theorem-library/partial-b15-ckspaces.  Load window: after
;;; structure-library/fpt-vocab (MI-DERIV, CK-FNS),
;;; structure-library/ca5-function-spaces (CC-FN-MODULE, whose binders are kept) and CC-SUP-NORM.
;;;
;;; A point of R^n is an element of FUN(INTERVAL(1, n), RR); u is an open subset for NVS-METRIC-SPACE(RN(n));
;;; a multi-index is an element of FUN(INTERVAL(1, n), NN); d^al = MI-DERIV(n, u, al, .).
;;;
;;;   CPT-DERIV-INDEX(n, u, bb)     the index set of the seminorms p_{K,al}: the pairs [K, al], K a compact
;;;                                 subset of u, al in the set bb of multi-indices (bb = MI-BALL(n, k) for
;;;                                 C^k(u), bb = all multi-indices for C^infinity(u))
;;;   DERIV-SEMINORMS(n, u, bb, v)  the family p_{K,al}(f) = sup { |d^al f(x)| : x in K }, f in v (the
;;;                                 supremum over the empty K is 0)
;;;   CK-REAL-FNS(n, u, k)          the real-valued members of CK-FNS(n, u, k)
;;;   RR-FN-MODULE(u, v)            the REAL vector space of the functions v on u, pointwise operations:
;;;                                 CC-FN-MODULE(u, v) with the scalars restricted to RR
(def-functoid 'CPT-DERIV-INDEX '(n u bb)
  '(SEP pbix_ (CARTESIAN (POWER u) bb)
     (IS-COMPACT (SUBSPACE-MS (NVS-METRIC-SPACE (RN n)) (NTH 1 pbix_)))))
(notation! 'CPT-DERIV-INDEX 'kind 'functoid 'arity 3
           'english "the pairs of a compact subset of $2 and a multi-index in $3")

(def-functoid 'DERIV-SEMINORMS '(n u bb v)
  '(VNB-LAMBDA pbsi_ (CPT-DERIV-INDEX n u bb)
     (VNB-LAMBDA pbsf_ v (CC-SUP-NORM (MI-DERIV n u (NTH 2 pbsi_) pbsf_) (NTH 1 pbsi_)))))
(notation! 'DERIV-SEMINORMS 'kind 'functoid 'arity 4
           'english "the seminorms sup over K of |d^al f| on $4, K compact in $2, al in $3")

(def-functoid 'CK-REAL-FNS '(n u k)
  '(SEP pbcr_ (CK-FNS n u k) (IN pbcr_ (FUN u RR))))
(notation! 'CK-REAL-FNS 'kind 'functoid 'arity 3
           'english "the real-valued C^$3 functions on the open subset $2 of R^$1")

(def-functoid 'RR-FN-MODULE '(u v)
  '(LIST (NORMED-FIELD-AS-COMMUTATIVE-RING RR-NORMED-FIELD)
         v
         (VNB-LAMBDA (LIST cfa_ cfb_) (CARTESIAN v v) (VNB-LAMBDA cfz_ u (+ (cfa_ cfz_) (cfb_ cfz_))))
         (VNB-LAMBDA cfz_ u 0)
         (VNB-LAMBDA cfa_ v (VNB-LAMBDA cfz_ u (- (cfa_ cfz_))))
         (VNB-LAMBDA (LIST cfc_ cfa_) (CARTESIAN RR v) (VNB-LAMBDA cfz_ u (* cfc_ (cfa_ cfz_))))))
(notation! 'RR-FN-MODULE 'kind 'functoid 'arity 2
           'english "the real vector space of the functions $2 on $1, with pointwise operations")
