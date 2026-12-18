;;; RETIRED 2026-09-17 (proven): minor-type (modulo 0), det-in-carrier (modulo mpow-type) --
;;; theorem-library/rake-mat-typing.scm, by det-in-carrier-ind with the NN binder outermost.
;;; determinant.scm -- the determinant of a square matrix over a ring, by
;;; RECURSIVE COFACTOR (Laplace) EXPANSION along the first row.  The pedestrian
;;; definition (user, 2026-07-23): no exterior algebra, no symmetric group, no
;;; sign-of-permutation -- just the recursion on size, minors, and FINSUM.
;;;
;;; DEFINITION.  DET(R, n, A) == IF n = 0 THEN ONE(R) ELSE DET-FN(R, n)(A), where DET-FN(R, n)
;;; is a function on the n by n matrices, given by recursion on n.  The two equations that
;;; every proof uses are theorems, det-zero and det-cofactor (theorem-library/det-equations.scm):
;;;   DET(R, 0,      A) == ONE(R)                       -- 0x0 = empty product
;;;   DET(R, succ n, A) == sum_{j=1..succ n}
;;;                          (-1)^(1+j)_R * A(1,j) * DET(R, n, MINOR(A,1,j,n))
;;; where the sign (-1)^(1+j) is taken IN THE RING via MPOW of R's multiplicative
;;; monoid, the sum is FINSUM over R's additive group, and MINOR(A,1,j,n) deletes
;;; row 1 and column j.  1x1 falls out: DET(R,1,A) = (+1)A(1,1)DET(R,0,-) = A(1,1).
;;;
;;; The matrix shrinks in the step (to its minor), so the recursion is not on the value at A but
;;; on the function A |-> DET(R, n, A): a def-by-nn-recursion with the one parameter R.
;;;
;;; COMPUTE-PHASE OBSTACLE (found 2026-07-23): `mac det-cofactor' does not fire on
;;; a goal with a LITERAL size like DET(R,1,A) -- the axiom is keyed on
;;; DET(R,succ n,A) and the numeral `1' is not seen as `succ 0'.  The numeral<->
;;; succ bridge ([[numeral_succ_match]]) is the first thing the property proofs
;;; below need; the two computational seeds det-1x1 / det-2x2 exist to force it.
;;;
;;; Needs: matrix (MAT/MATOF/ENTRY), monoid-power (MPOW), views (RING-ADDITIVE-AG,
;;; RING-MULTIPLICATIVE-MONOID), finsum (FINSUM), ring (IS-RING).  Sources:
;;; Hoffman & Kunze Ch. 5; Lima, Algebra Linear.
;;; ====================================================================

;;; ---- MINOR: delete row r and column c ---------------------------------
;;; MINOR(S,r,c,n): the n-by-n matrix from a (succ n)-by-(succ n) S with row r
;;; and column c removed.  skip(i,r) = i if i<r else succ i.
(def-functoid 'MINOR '(S r c n)
  '(MATOF n n (VNB-LAMBDA (LIST i j) (CARTESIAN (INTERVAL 1 n) (INTERVAL 1 n))
     (ENTRY S (IF (< i r) i (succ i)) (IF (< j c) j (succ j))))))

;; Row/col deleted are p, q (NOT r/c: `r' case-folds onto the ring R).
(gloss! 'minor-type
  "MINOR(S,r,c,n) -- S with row r, column c deleted -- is an n-by-n matrix over R
   when S is (succ n)-by-(succ n): each surviving entry is an entry of S.")

;;; ---- DET: the recursive definition ------------------------------------
;; english is a $N TEMPLATE STRING, not a lambda: operator-render-english calls
;; a procedure english as (proc arglist) -- the arg LIST as ONE argument
;; (operators.scm) -- so a multi-formal (lambda (r n a) ...) crashes if ever
;; reached.  DET's was latent (DET has no registered params, so the census
;; renders it argless and never invoked the lambda), but it is the same defect
;; my FINSUPP/MONALG lambdas hit; a string can never mis-arity.  "det($3)" reads
;; the matrix (3rd arg), hiding the ring and size, as the lambda intended.
(notation! 'DET 'arity 3 'english "det($3)")

;; the value at the size N and the matrix A, when FN is the function for the size N
(define (det--value n fn a) (list 'IF (list '= n 0) '(ONE R) (list fn a)))
;; the expansion along row 1 of A, of size succ N; (AT M) is the determinant of the minor M
(define (det--cofactor-sum n a at)
  (let ((ivl (list 'INTERVAL 1 (list 'succ n))))
    (list 'FINSUM '(RING-ADDITIVE-AG R)
      (list 'VNB-LAMBDA 'j ivl
        (list '(MUL R)
          '(MPOW (RING-MULTIPLICATIVE-MONOID R) ((NEG R) (ONE R)) (succ j))
          (list '(MUL R) (list 'ENTRY a 1 'j) (at (list 'MINOR a 1 'j n)))))
      ivl)))

;;; DET-FN(R, 0) is the constant 1_R on MAT(0, 0, CARR R); DET-FN(R, succ n) expands along row 1,
;;; with the determinant of size n at the minors.
(def-by-nn-recursion 'DET-FN '(R)
  '(VNB-LAMBDA x_ (MAT 0 0 (CARR R)) (ONE R))
  '(n val)
  (list 'VNB-LAMBDA 'x_ '(MAT (succ n) (succ n) (CARR R))
    (det--cofactor-sum 'n 'x_ (lambda (m) (det--value 'n 'val m)))))

(def-constant 'DET
  (list 'det-def
        (list 'FORALL 'R (list 'FORALL 'n (list 'FORALL 'A
          (list '== '(DET R n A) (det--value 'n '(DET-FN R n) 'A)))))))

;;; ---- theorem seeds (stated, not proved) -------------------------------
;;; The first menu of determinant facts.  Computational sanity checks first
;;; (det-1x1, det-2x2 -- these also force the numeral<->succ bridge), then the
;;; headline properties.  All asserted with a textbook citation; PROOFS DEFERRED.

;;; det(A) lands in R's carrier.
(gloss! 'det-in-carrier "The determinant of an n-by-n matrix over R is an element of R.")

;;; 1x1: det = the sole entry.
;;; det-1x1 RETIRED 2026-09-18 (rake batch 5b): proven in theorem-library/rake-det-small.scm
(gloss! 'det-1x1 "det of a 1-by-1 matrix is its single entry (the base of the recursion).")
(topic! 'det-1x1 'algebra)

;;; 2x2: det = A11 A22 - A12 A21.
;;; det-2x2 RETIRED 2026-09-18 (rake batch 5b): proven in theorem-library/rake-det-small.scm
(gloss! 'det-2x2 "det[[a,b],[c,d]] = ad - bc, over any ring.")
(topic! 'det-2x2 'algebra)

;;; det of the identity matrix is 1.
;;; det-identity RETIRED 2026-09-18 (rake batch 5b): proven in theorem-library/rake-det-small.scm
(gloss! 'det-identity "det(I_n) = 1_R: the determinant of the identity matrix is the ring unit.")
(topic! 'det-identity 'algebra)

;;; a matrix with two equal rows has determinant 0 (alternating in the rows).
;;; Over a COMMUTATIVE ring: until 2026-09-16 the guard read IS-RING, and the
;;; statement is false without commutativity -- with rows (a, b), (a, b) the
;;; cofactor expansion gives ab - ba, nonzero in a noncommutative ring such as
;;; MAT-RING(ZZ-RING, 2), which the library proves is a ring.  No citers.
;;; det-alternating-rows det-alternating-rows PROVEN 2026-09-24 (batch 25-C, theorem-library/det-rows.scm): support, warrant, gloss and topic retired; the theorem carries the same statement.

;;; multiplicativity: det(PQ) = det(P) det(Q), over a COMMUTATIVE ring.
;;; det-multiplicative det-multiplicative PROVEN 2026-09-24 (batch 26-B, theorem-library/det-multiplicative.scm, from det-alternating-form = Hoffman-Kunze 5.3 Thm 2): support, warrant, gloss and topic retired; the theorem carries the same statement.

;;; det-transpose det(A^t) = det(A) PROVEN 2026-09-25 (batch 32, theorem-library/det-transpose.scm, by the
;;; uniqueness theorem; TRANSPOSE is structure-library/transpose.scm); expansion along any row is det-expand-row
;;; (batch 25-C, det-rows.scm) and along any column det-expand-col (batch 32).
;;; DEFERRED seeds: det-cramer / adjugate, det-nonzero-iff-invertible.
