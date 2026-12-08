;;; fsd-vocab.scm -- real symmetric, orthogonal and positive definite matrices.
;;; DEFINITIONS ONLY.  Agent SYM-DIAG, wave FT3 (2026-12-07).  Destination: structure-library/fsd-vocab.scm.
;;; Library: measure.  Load window: after structure-library/fli-vocab (FT-LIN: RN-COLVEC, RN-MATACT) and
;;; structure-library/flb-vocab (FT-LEB-B: RN-DOT); before theorem-library/fsd-spec.scm.
;;;
;;; A real n x n matrix is an element of MAT(n, n, RR) (the matrix library's list-of-rows representation);
;;; products and the identity are taken over the ring of the real field FIELD-AS-INTEGRAL-DOMAIN(RR-FIELD),
;;; the ring FT-LIN's RN-MATACT and its determinant theorems use.  A point of R^n is a function on
;;; INTERVAL(1, n).
;;;
;;;   IS-SYMMETRIC-MAT(n, a)   a is a real n x n matrix and a^T = a
;;;   IS-ORTHOGONAL-MAT(n, o)  o is a real n x n matrix and o^T o = I = o o^T
;;;   IS-POS-DEF-MAT(n, a)     a is symmetric and <x, a x> > 0 for every x in R^n with <x, x> > 0
;;;                            (<., .> = RN-DOT; "<x, x> > 0" is "x /= 0")

(def-predicate 'IS-SYMMETRIC-MAT '(n a)
  '(AND (IN a (MAT n n RR)) (= (TRANSPOSE a n n) a)))
(notation! 'IS-SYMMETRIC-MAT 'kind 'predicate 'arity 2
           'english "$2 is a real symmetric $1 x $1 matrix")

(def-predicate 'IS-ORTHOGONAL-MAT '(n o)
  '(AND (IN o (MAT n n RR))
     (AND (= (MATMUL (FIELD-AS-INTEGRAL-DOMAIN RR-FIELD) (TRANSPOSE o n n) o)
             (IDENTMAT (FIELD-AS-INTEGRAL-DOMAIN RR-FIELD) n))
          (= (MATMUL (FIELD-AS-INTEGRAL-DOMAIN RR-FIELD) o (TRANSPOSE o n n))
             (IDENTMAT (FIELD-AS-INTEGRAL-DOMAIN RR-FIELD) n)))))
(notation! 'IS-ORTHOGONAL-MAT 'kind 'predicate 'arity 2
           'english "$2 is a real orthogonal $1 x $1 matrix")

(def-predicate 'IS-POS-DEF-MAT '(n a)
  '(AND (IS-SYMMETRIC-MAT n a)
     (FORALL fpdx_ (IMPLIES (IN fpdx_ (FUN (INTERVAL 1 n) RR))
       (IMPLIES (< 0 (RN-DOT n fpdx_ fpdx_))
                (< 0 (RN-DOT n fpdx_ ((RN-MATACT n a) fpdx_))))))))
(notation! 'IS-POS-DEF-MAT 'kind 'predicate 'arity 2
           'english "$2 is a real positive definite $1 x $1 matrix")

;;;   HOUSEHOLDER(n, u)        the Householder reflection I - 2 u u^T / <u, u> of R^n (for u /= 0), a real n x n
;;;                            matrix: entry (i, j) = I(i, j) - (2 / <u, u>) u(i) u(j)
(def-functoid 'HOUSEHOLDER '(n u)
  '(MATOF n n (VNB-LAMBDA (LIST fhhi_ fhhj_) (CARTESIAN (INTERVAL 1 n) (INTERVAL 1 n))
     (- (ENTRY (IDENTMAT (FIELD-AS-INTEGRAL-DOMAIN RR-FIELD) n) fhhi_ fhhj_)
        (* (* 2 (RECIP (RN-DOT n u u))) (* (u fhhi_) (u fhhj_)))))))
(notation! 'HOUSEHOLDER 'kind 'functoid 'arity 2
           'english "the Householder reflection of R^$1 along $2")
