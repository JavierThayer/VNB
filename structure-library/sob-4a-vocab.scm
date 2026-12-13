;;; sob-4a-vocab.scm -- th-main ch. 8 bundle 10 (SOB-4A): Rellich's theorem (Thm 8.20, Ex 8.6).  DEFINITIONS ONLY:
;;; no proof, no support, no axiom.
;;; DESTINATION: structure-library/sob-4a-vocab.scm.  Library: compact-groups (beside sob1a..sob1d-vocab).
;;; Load window: after structure-library/sob1c-vocab (SOBOLEV-H-SPACE, SOBOLEV-IP), gf1-vocab (GEN-VANISHES-ON).
;;;
;;; Notation.  V = FUN(INTERVAL(1, n), RR) is R^n, T = TEST-FNS(n, V) is C_0^inf(R^n), kk a subset of R^n (in the
;;; theorems: compact).
;;;
;;;   SOBOLEV-H-SUPP(n, s, kk)        the notes' script K: {u in H^s(R^n) : u restricted to R^n - kk is 0}.  "u
;;;                                   restricted to the open set U is 0" is GEN-VANISHES-ON(n, V, U, u): u vanishes on
;;;                                   every test function of U extended by zero (= GEN-RESTRICT(n, V, U, u) is 0).
;;;   SOBOLEV-H-SUPP-SPACE(n, s, kk)  script K with the norm of H^s(R^n): the pointwise operations of bold H^s(R^n)
;;;                                   on the subset script K, and the inner product SOBOLEV-IP(n, s) restricted to
;;;                                   script K x script K.
;;;   SOB-SUPP-INC(n, s, kk)          the inclusion script K -> H^0(R^n) (= L^2(R^n) inside E(R^n), decision D2).
;;;
;;; Binders s4v*_ (s4vu_ s4vz_ s4va_ s4vb_), parameters s4vn_ s4vs_ s4vk_; used by no other file.

(def-functoid 'SOBOLEV-H-SUPP '(s4vn_ s4vs_ s4vk_)
  '(SEP s4vu_ (SOBOLEV-H s4vn_ s4vs_)
     (GEN-VANISHES-ON s4vn_ (FUN (INTERVAL 1 s4vn_) RR) (COMPLEMENT-IN (FUN (INTERVAL 1 s4vn_) RR) s4vk_) s4vu_)))
(notation! 'SOBOLEV-H-SUPP 'kind 'functoid 'arity 3
           'english "the elements of H^$2(R^$1) vanishing off $3" 'noun "K_$2($3)"
           'tex "\\mathcal{K}^{$2}_{$3}")

(def-functoid 'SOBOLEV-H-SUPP-SPACE '(s4vn_ s4vs_ s4vk_)
  '(MODULE-WITH-FORM (CC-FN-MODULE (TEST-FNS s4vn_ (FUN (INTERVAL 1 s4vn_) RR)) (SOBOLEV-H-SUPP s4vn_ s4vs_ s4vk_))
                     (VNB-LAMBDA (LIST s4va_ s4vb_)
                       (CARTESIAN (SOBOLEV-H-SUPP s4vn_ s4vs_ s4vk_) (SOBOLEV-H-SUPP s4vn_ s4vs_ s4vk_))
                       ((SOBOLEV-IP s4vn_ s4vs_) s4va_ s4vb_))))
(notation! 'SOBOLEV-H-SUPP-SPACE 'kind 'functoid 'arity 3
           'english "the space of elements of H^$2(R^$1) vanishing off $3, with the H^$2 norm" 'noun "bold K_$2($3)"
           'tex "\\boldsymbol{\\mathcal{K}}^{$2}_{$3}")

(def-functoid 'SOB-SUPP-INC '(s4vn_ s4vs_ s4vk_)
  '(VNB-LAMBDA s4vz_ (SOBOLEV-H-SUPP s4vn_ s4vs_ s4vk_) s4vz_))
(notation! 'SOB-SUPP-INC 'kind 'functoid 'arity 3
           'english "the inclusion of K_$2($3) in H^0(R^$1)" 'noun "the inclusion K_$2($3) -> L^2"
           'tex "\\iota^{$2}_{$3}")
