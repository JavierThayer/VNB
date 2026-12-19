;;; sob3-vocab.scm -- th-main ch. 8 bundle 7 (SOB-3), vocabulary: the space bold C^p_b(R^n) of Thm 8.17.
;;; DESTINATION: structure-library/sob3-vocab.scm.  Library: compact-groups.
;;; Load window: after structure-library/fpt-vocab.scm, cnvs-vocab.scm, theorem-library/sob1d-sobolev.scm.
;;;
;;;   ITER-PARTIAL(n, u, w, f, k)  the iterated partial derivative d_{w(k-1)} ... d_{w(0)} f on the open set u of R^n;
;;;                                w is a sequence of coordinates, of which the first k are used.  By Schwarz' theorem
;;;                                the functions ITER-PARTIAL(n, u, w, f, k), k <= p, are the D^al f, |al| <= p, f in C^p.
;;;   CBK-FNS(n, p)                the functions of class C^p on R^n with all partial derivatives of order <= p bounded
;;;   CBK-NORM(n, p, f)            the supremum of |d_{w(k-1)} ... d_{w(0)} f(x)| over k <= p, w and x
;;;   CBK-SPACE(n, p)              bold C^p_b(R^n): these functions with the pointwise operations and this norm

(def-by-nn-recursion 'ITER-PARTIAL '(itn_ itu_ itw_ itf_)
  'itf_
  '(itk_ itv_)
  '(PARTIAL-D itn_ itu_ (itw_ itk_) itv_))
(notation! 'ITER-PARTIAL 'kind 'functoid 'arity 5
           'english "the $5-fold iterated partial derivative of $4 along the coordinates $3 (on $2 in R^$1)")

(def-functoid 'CBK-FNS '(cbkn_ cbkp_)
  '(SEP cbkf_ (CK-FNS cbkn_ (FUN (INTERVAL 1 cbkn_) RR) cbkp_)
     (FORSOME cbkm_ (AND (IN cbkm_ RR)
       (FORALL cbkw_ (IMPLIES (IN cbkw_ (FUN NN (INTERVAL 1 cbkn_)))
         (FORALL cbkk_ (IMPLIES (IN cbkk_ NN) (IMPLIES (<= cbkk_ cbkp_)
           (FORALL cbkx_ (IMPLIES (IN cbkx_ (FUN (INTERVAL 1 cbkn_) RR))
             (<= (magnitude ((ITER-PARTIAL cbkn_ (FUN (INTERVAL 1 cbkn_) RR) cbkw_ cbkf_ cbkk_) cbkx_)) cbkm_)))))))))))) 
(notation! 'CBK-FNS 'kind 'functoid 'arity 2
           'english "the functions of class C^$2 on R^$1 with bounded partial derivatives up to order $2"
           'tex "\\mathbf{C}^{$2}_b(\\mathbb{R}^{$1})")

(def-functoid 'CBK-NORM '(cbkn_ cbkp_ cbkf_)
  '(ESUP (SEP cbkr_ RR
     (FORSOME cbkw_ (AND (IN cbkw_ (FUN NN (INTERVAL 1 cbkn_)))
       (FORSOME cbkk_ (AND (IN cbkk_ NN) (AND (<= cbkk_ cbkp_)
         (FORSOME cbkx_ (AND (IN cbkx_ (FUN (INTERVAL 1 cbkn_) RR))
           (= cbkr_ (magnitude ((ITER-PARTIAL cbkn_ (FUN (INTERVAL 1 cbkn_) RR) cbkw_ cbkf_ cbkk_) cbkx_))))))))))))) 
(notation! 'CBK-NORM 'kind 'functoid 'arity 3
           'english "the C^$2 norm of $3 on R^$1" 'tex "\\lVert $3 \\rVert_{\\mathbf{C}^{$2}}")

(def-functoid 'CBK-SPACE '(cbkn_ cbkp_)
  '(CMOD-CNVS (CC-FN-MODULE (FUN (INTERVAL 1 cbkn_) RR) (CBK-FNS cbkn_ cbkp_))
              (VNB-LAMBDA cbkf_ (CBK-FNS cbkn_ cbkp_) (CBK-NORM cbkn_ cbkp_ cbkf_))))
(notation! 'CBK-SPACE 'kind 'functoid 'arity 2
           'english "the normed space of functions of class C^$2 on R^$1 with bounded partial derivatives up to order $2"
           'noun "bold C^$2_b(R^$1)" 'tex "\\mathbf{C}^{$2}_b(\\mathbb{R}^{$1})")
