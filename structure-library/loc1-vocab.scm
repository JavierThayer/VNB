;;; loc1-vocab.scm -- th-main ch.8 (Ex 8.33, Prop 8.34): the sup seminorms of C(X) over a sequence of
;;; compact sets.  Agent LOC-1, 2026-12-11.  Vocabulary only; the unfold theorem is proven in
;;; theorem-library/loc1-frechet.scm.
;;;
;;; CPT-SUP-SEMINORMS(s, kk): for a metric space s and kk : NN -> POWER(PTS s), the family
;;;   n |-> (f |-> sup { |f(x)| : x in kk(n) })  on MS-CC-CONT-FNS(s) = C(s).
;;; With kk an exhaustion by compact sets (IS-COMPACT-EXHAUSTION) it is the family of Prop 8.34.
;;; LOAD: after structure-library/ca57-vocab (MS-CC-CONT-FNS).  Library: complex-analysis.
(def-functoid 'CPT-SUP-SEMINORMS '(csnx_ csnk_)
  '(VNB-LAMBDA cfk_ NN (VNB-LAMBDA cfa_ (MS-CC-CONT-FNS csnx_) (CC-SUP-NORM cfa_ (csnk_ cfk_)))))
(notation! 'CPT-SUP-SEMINORMS 'kind 'functoid 'arity 2
           'english "the sup seminorms on the compact sets $2 of $1, on C($1)")
