;;; sobolev-loc-vocab.scm -- the local Sobolev space H^s_loc(u) and its seminorms (th-main 8.38).
;;; Vocabulary only.  (B48d, 2026-12-15.)
;;;
;;; u is an open subset of R^n, R^n the set FUN(INTERVAL(1, n), RR).
;;;   GEN-MUL-EXT(n, u, f, w)        the extension by zero of f w to R^n, f a test function on u, w in GEN-FUNCTIONS(n, u):
;;;                                  (f w)(p) = w(conj(f) p) for a test function p on R^n.
;;;   SOBOLEV-H-LOC(n, u, s)         the w with f w in H^s(R^n) for every test function f on u.
;;;   SOBOLEV-LOC-SEMINORMS(n, u, s) the family p_f(w) = ||f w||_s, indexed by the test functions f on u.
;;; Dependencies: TEST-FNS, GEN-FUNCTIONS, SOBOLEV-H, SOBOLEV-NORM.  Library: compact-groups.

(def-functoid 'GEN-MUL-EXT '(n u f w)
  '(VNB-LAMBDA slvp_ (TEST-FNS n (FUN (INTERVAL 1 n) RR))
     (w (VNB-LAMBDA slvy_ u (* (conjugate (f slvy_)) (slvp_ slvy_))))))
(def-functoid 'SOBOLEV-H-LOC '(n u s)
  '(SEP slvw_ (GEN-FUNCTIONS n u)
     (FORALL slvf_ (IMPLIES (IN slvf_ (TEST-FNS n u)) (IN (GEN-MUL-EXT n u slvf_ slvw_) (SOBOLEV-H n s))))))
(def-functoid 'SOBOLEV-LOC-SEMINORMS '(n u s)
  '(VNB-LAMBDA slvf_ (TEST-FNS n u) (VNB-LAMBDA slvw_ (SOBOLEV-H-LOC n u s) (SOBOLEV-NORM n s (GEN-MUL-EXT n u slvf_ slvw_)))))

(notation! 'GEN-MUL-EXT 'kind 'functoid 'arity 4 'english "the extension by zero of $3 $4 from $2 to R^$1"
           'tex "({$3}\\,{$4})^{\\sim}")
(notation! 'SOBOLEV-H-LOC 'kind 'functoid 'arity 3 'english "the generalized functions on $2 that are locally in H^$3"
           'tex "\\mathbf{H}^{$3}_{\\mathrm{loc}}({$2})")
(notation! 'SOBOLEV-LOC-SEMINORMS 'kind 'functoid 'arity 3 'english "the seminorms p_f(w) = ||f w|| of order $3 on H_loc($2), f a test function"
           'tex "(p_{f,{$3}})_{f \\in \\mathbf{C}_{c}^{\\infty}({$2})}")
