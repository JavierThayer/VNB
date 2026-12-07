;;; fmg-mvocab.scm -- real diagonal matrices and the inverse of a real square matrix.
;;; DEFINITIONS ONLY.  Agent FT-MGAUSS, wave FT3.  Destination: structure-library/fmg-mvocab.scm.  Library: measure.
;;; Load window: after structure-library/fsd-vocab (SYM-DIAG); before theorem-library/fmg-mat.
;;;
;;; A real n x n matrix is an element of MAT(n, n, RR) with products over FIELD-AS-INTEGRAL-DOMAIN(RR-FIELD), as in
;;; fsd-vocab and fli-vocab.
;;;
;;;   RDIAGMAT(n, f)   the real diagonal matrix with diagonal f(1), ..., f(n):  entry (i, j) = f(i) I(i, j)
;;;   RMAT-INV(n, a)   the inverse a^{-1} of a real n x n matrix: the c in MAT(n, n, RR) with a c = I and c a = I

(def-functoid 'RDIAGMAT '(n f)
  '(MATOF n n (VNB-LAMBDA (LIST fmgi_ fmgj_) (CARTESIAN (INTERVAL 1 n) (INTERVAL 1 n))
     (* (f fmgi_) (ENTRY (IDENTMAT (FIELD-AS-INTEGRAL-DOMAIN RR-FIELD) n) fmgi_ fmgj_)))))

(notation! 'RDIAGMAT 'kind 'functoid 'arity 2
           'english "the real diagonal $1 x $1 matrix with diagonal $2")

(def-functoid 'RMAT-INV '(n a)
  '(IOTA fmgc_ (AND (IN fmgc_ (MAT n n RR))
                 (AND (= (MATMUL (FIELD-AS-INTEGRAL-DOMAIN RR-FIELD) a fmgc_) (IDENTMAT (FIELD-AS-INTEGRAL-DOMAIN RR-FIELD) n))
                      (= (MATMUL (FIELD-AS-INTEGRAL-DOMAIN RR-FIELD) fmgc_ a) (IDENTMAT (FIELD-AS-INTEGRAL-DOMAIN RR-FIELD) n))))))

(notation! 'RMAT-INV 'kind 'functoid 'arity 2
           'english "the inverse of the real $1 x $1 matrix $2")
