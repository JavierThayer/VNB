;;; sob2-vocab.scm -- th-main ch. 8 bundle 8 (SOB-2): the vocabulary of Prop 8.15.  DEFINITIONS ONLY.
;;; Agent SOB-2, 2026-12-12.
;;; DESTINATION: structure-library/sob2-vocab.scm.  Library: compact-groups.
;;; Load window: after structure-library/fpt-vocab (IS-SMOOTH-ON, MI-DERIV, TEST-FNS) and
;;; structure-library/gf1-vocab; beside the SOB-1 vocabulary files.
;;;
;;; A point of R^n is an element of FUN(INTERVAL(1, n), RR); a multi-index is an element of FUN(INTERVAL(1, n), NN);
;;; d^al = MI-DERIV.  Generalized functions are antilinear (GEN-LAMBDA(f)(p) = int f conj(p)), so the product a w
;;; of a smooth function a and a generalized function w is p |-> w(conj(a) p): then a Lambda_f = Lambda_(a f).
;;; (th-main writes au(psi) = u(a psi), which is the same thing for real a.)  It is WEAK-EXT of the operator of
;;; order 0 with coefficient a.
;;;
;;;   CB-SMOOTH(n)        C_b^inf(R^n): the smooth complex functions on R^n all of whose derivatives d^al are bounded
;;;   GEN-MUL(n, u, a, w) a w, for a smooth on the open set u and w in E(u): p |-> w(conj(a) p)
;;;
;;; BINDERS: every bound name starts with `smv' and ends with `_', used by no other body in the tree.

(def-functoid 'CB-SMOOTH '(smvn_)
  '(SEP smvf_ (FUN (FUN (INTERVAL 1 smvn_) RR) CC)
     (AND (IS-SMOOTH-ON smvn_ (FUN (INTERVAL 1 smvn_) RR) smvf_)
          (FORALL smva_ (IMPLIES (IN smva_ (FUN (INTERVAL 1 smvn_) NN))
            (FORSOME smvm_ (AND (IN smvm_ RR)
              (FORALL smvx_ (IMPLIES (IN smvx_ (FUN (INTERVAL 1 smvn_) RR))
                (<= (magnitude ((MI-DERIV smvn_ (FUN (INTERVAL 1 smvn_) RR) smva_ smvf_) smvx_)) smvm_))))))))))
(notation! 'CB-SMOOTH 'kind 'functoid 'arity 1
           'english "the smooth complex functions on R^$1 with all derivatives bounded"
           'noun "C_b^inf(R^$1)"
           'tex "\\mathbf{C}_{b}^{\\infty}(\\mathbb{R}^{$1})")

(def-functoid 'GEN-MUL '(smvn_ smvu_ smva_ smvw_)
  '(VNB-LAMBDA smvp_ (TEST-FNS smvn_ smvu_)
     (smvw_ (VNB-LAMBDA smvy_ smvu_ (* (conjugate (smva_ smvy_)) (smvp_ smvy_))))))
(notation! 'GEN-MUL 'kind 'functoid 'arity 4
           'english "the product of the smooth function $3 and the generalized function $4 on $2 in R^$1"
           'noun "$3 $4"
           'tex "{$3}\\,{$4}")
