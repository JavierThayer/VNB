;;; ck-loc-vocab.scm -- products with test functions and the seminorms q_f of C^p(u) (th-main 8.40).
;;; Vocabulary only.  (B48f, 2026-12-15.)
;;;
;;; u is an open subset of R^n, R^n the set FUN(INTERVAL(1, n), RR).
;;;   FN-MUL-EXT(n, u, f, g)     the extension by zero of f g to R^n, f and g complex functions on u.
;;;   CK-LOC-SEMINORMS(n, u, p)  the family q_f(g) = ||f g||_{C^p}, indexed by the test functions f on u; g in CK-FNS(n, u, p),
;;;                              ||.||_{C^p} the norm CBK-NORM(n, p, .) of C^p_b(R^n).
;;; Dependencies: TEST-FNS, CK-FNS, CBK-NORM, ZERO-EXTEND.  Library: compact-groups.

(def-functoid 'FN-MUL-EXT '(n u f g)
  '(ZERO-EXTEND u (FUN (INTERVAL 1 n) RR) (VNB-LAMBDA cply_ u (* (f cply_) (g cply_)))))
(def-functoid 'CK-LOC-SEMINORMS '(n u p)
  '(VNB-LAMBDA clsf_ (TEST-FNS n u) (VNB-LAMBDA clsg_ (CK-FNS n u p) (CBK-NORM n p (FN-MUL-EXT n u clsf_ clsg_)))))

(notation! 'FN-MUL-EXT 'kind 'functoid 'arity 4 'english "the extension by zero of the product $3 $4 from $2 to R^$1"
           'tex "({$3}\\,{$4})^{\\sim}")
(notation! 'CK-LOC-SEMINORMS 'kind 'functoid 'arity 3
           'english "the seminorms q_f(g) = ||f g|| of C^$3($2), f a test function on $2, the norm that of the derivatives up to order $3 on R^$1"
           'tex "(q_{f,{$3}})_{f \\in \\mathbf{C}_{c}^{\\infty}({$2})}")
