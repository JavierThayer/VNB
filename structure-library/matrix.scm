;;; RETIRED 2026-09-17 (proven): finsum-two-support -- theorem-library/rake-finsum-laws2.scm
;;; RETIRED 2026-09-17 (proven): identmat-left-identity, identmat-right-identity --
;;; theorem-library/rake-identmat.scm (matmul-entry + finsum-single-support + extensionality; no guard needed).
;;; RETIRED 2026-09-17 (proven): ring-add-right-inv; matrix-sethood (was an unwarranted axiom) --
;;; theorem-library/rake-algebra2.scm
;;; RETIRED 2026-09-17 (proven): block-type, snoc-col-type, snoc-row-type, matadd-type,
;;; matscale-type, matneg-type, mat-is-set -- theorem-library/rake-mat-typing.scm (all modulo 0;
;;; the five that were submodule-fg's whole remaining bill among them).
;;; RETIRED 2026-09-17 (proven): ring-add-right-id -- theorem-library/rake-algebra.scm (zz-bezout's last leaf)
;;; matrix.scm -- MATRIX(S): matrices over a set S.
;;;
;;; A matrix over S is a list of rows; each row is a list of elements of S;
;;; all rows have the same length.  In VNB terms a matrix is an element of
;;; TUPLES(TUPLES S) -- a tuple whose entries are tuples over S -- with the
;;; extra condition that the rows are equilong.  MATRIX(S) is the class of
;;; all such matrices; it is a class-former like TUPLES, FUN, BIJECTION.
;;;
;;; SIZE(M) = [rows, columns].  In a matrix with rows every row has the column
;;; length, so SIZE(M) = [LENGTH M, LENGTH(NTH 1 M)].  The matrix with no rows,
;;; [], has SIZE [0, 0]: SIZE is TOTAL (2026-09-16).  Before that date the
;;; column entry of SIZE([]) was LENGTH(NTH 1 []), an out-of-range NTH about
;;; which the theory says nothing.
;;;
;;; MAT(m, n, X) and the matrix with no rows.  [] is the ONLY tuple of length 0
;;; (tuple-length-zero), and SIZE is a function, so no reading of MAT as
;;; `SIZE(P) = [m, n]' can put [] in MAT(0, 1, X) and in MAT(0, 5, X) at once.
;;; The convention adopted (the standard one: exactly one 0-by-n matrix for
;;; each natural n, namely []) is that membership in MAT is VACUOUS in the
;;; column count, beyond its being a natural number, when there are no rows:
;;;
;;;     P in MAT(m, n, X)  iff  P in MATRIX(X)
;;;                             and n in NN
;;;                             and (LENGTH P = 0      implies m = 0)
;;;                             and (not LENGTH P = 0  implies SIZE(P) = [m, n])
;;;
;;; The conjunct `n in NN' is redundant when P has rows (n is then the length
;;; of a row) and is what keeps MAT(0, n, X) EMPTY for a non-natural n.
;;; Without it [] would lie in MAT(0, ORD, X), and every statement that
;;; quantifies over the column count of a possibly row-less matrix would range
;;; over non-natural n -- where IDENTMAT(A, n), FINSUM over INTERVAL(1, n) and
;;; the like have no value.  With it, every member of MAT(m, n, X) has m and n
;;; natural (mat-rows-in-nn, mat-cols-in-nn).
;;;
;;; The price, accepted with the convention: a matrix with no rows does not
;;; determine its column count.  From `P in MAT(0, n, X)' nothing about n
;;; follows (theorem-library/mat-basics.scm: `mat-cols' carries the guard
;;; `1 <= m').  The row count is always determined (`mat-length').
;;;
;;; Why the change was made.  With the earlier reading, MAT(0, n, X) could be
;;; shown neither inhabited nor empty, and the guarded `matof-exists' could not
;;; cover m = 0 -- which `spans-fg-base' needs for its witness MATOF(0, 1, ...).
;;;
;;; Dependencies: kernel (TUPLES, LIST, LENGTH, NTH), NN, <=.
;;; MATRIX and SIZE are registered as term-forming heads in wff.scm.
;;; RETIRED 2026-09-14 (proven): interval-card-in-nn -- theorem-library/interval-card-in-nn.scm
;;; RETIRED 2026-09-14 (proven): entry-in-carrier -- theorem-library/entry-in-carrier.scm
;;; RETIRED 2026-09-14 (proven): ring-one-in -- theorem-library/ring-zero-one-power.scm
;;; RETIRED 2026-09-14 (proven): matmul-type -- theorem-library/mat-typing-bundle.scm
;;; RETIRED 2026-09-14 (proven): identmat-type -- theorem-library/mat-typing-bundle.scm
;;; RETIRED 2026-09-14 (proven): matof-in-mat -- theorem-library/matof-in-mat.scm (with tuples/matrix/mat monotonicity)
;;; RETIRED 2026-09-14 (proven): matprod-summand-type -- theorem-library/lam-fun-bricks.scm (dk-lam-fun!)
;;; RETIRED 2026-09-14 (proven): matmul-assoc-summand-type -- theorem-library/lam-fun-bricks.scm (dk-lam-fun!)
;;; RETIRED 2026-09-14 (proven): matrix-entry-extensionality -- theorem-library/tuple-extensionality.scm (via tuple-extensionality, by tuples-induction at a COMP)
;;; RETIRED 2026-09-16 (proven): matmul-entry -- theorem-library/matmul-entry-proof.scm
;;; RETIRED 2026-09-16 (proven): interval-1-0-empty -- theorem-library/mat-basics.scm
;;; RETIRED 2026-09-16 (proven, GUARDED): matof-exists, entry-of-matof -- theorem-library/tuple-tabulation.scm
;;;   The supports had UNGUARDED dimensions and matof-exists proved FALSITY
;;;   (instantiate m := ORD, read ORD in NN off the matrix, contradict
;;;   burali-forti).  The theorems carry (IN m NN), (IN n NN) and definedness
;;;   of g on the index box.

;;; M in MATRIX(S):  M is a list of lists over S, with all rows equilong.
;;; The defining command since 2026-12-16 (FACTS-107).  `matrix-membership', the statement that
;;; stood here, is proven from it in theorem-library/set-class-laws.scm.
(def-functoid 'MATRIX '(S)
  '(SEP M (TUPLES (TUPLES S))
     (FORALL i (IMPLIES (AND (IN i NN)
                                       (AND (<= 1 i) (<= i (LENGTH M))))
                 (FORALL j (IMPLIES (AND (IN j NN)
                                         (AND (<= 1 j) (<= j (LENGTH M))))
                   (= (LENGTH (NTH i M)) (LENGTH (NTH j M)))))))))

;;; MATRIX(S) is a set when S is a set -- it is a subclass of the set
;;; TUPLES(TUPLES S).  Installed as an axiom for direct use.
;;; SIZE(M) = [number of rows, number of columns].
(def-functoid 'SIZE '(M)
  '(LIST (LENGTH M) (IF (= (LENGTH M) 0) 0 (LENGTH (NTH 1 M)))))

;;; ---------------------------------------------------------------------
;;; MAT(m, n, X) -- the m-by-n matrices over X.
;;;
;;; The fixed-size subset of MATRIX(X): those M whose SIZE is exactly [m, n],
;;; vacuous in n when M has no rows (see the file header).
;;; A SEP over MATRIX(X), so it inherits sethood and the sep-membership
;;; characterisation for free (sep-set / sep-mi / sep-me), and is a genuine
;;; subclass of MATRIX(X) -- honouring "Mat(m,n,X) is a subset of Mat(X)".
;;; The multiplication layer (MATMUL over a ring, and the ring structure on
;;; MAT(n,n,A)) is built on top of this in matrix-ring.scm.
;;; NOTE: the SEP binder is P, NOT M -- M would case-fold-collide with the
;;; row-count param m and capture it in (LIST m n).
(def-functoid 'MAT '(m n X)
  '(SEP P (MATRIX X)
     (AND (IN n NN)
          (AND (IMPLIES (= (LENGTH P) 0) (= m 0))
               (IMPLIES (NOT (= (LENGTH P) 0)) (= (SIZE P) (LIST m n)))))))

;;; ENTRY(M, i, j) -- the (i, j) entry of M: the j-th element of the i-th row.
;;; 1-indexed, matching the library's NTH convention (row i is NTH i M).
(def-functoid 'ENTRY '(M i j)
  '(NTH j (NTH i M)))

;;; ---------------------------------------------------------------------
;;; The tabulation bridge -- the layer that makes matrix algebra go through
;;; ENTRY (not raw list surgery).  A matrix identity is proved by showing the
;;; two sides have the same size and equal entries (matrix-entry-extensionality);
;;; a matrix is constructed by tabulating an entry function (MATOF); and the
;;; index range of a row/column is the finite set INTERVAL(1,n).  The ring
;;; structure on MAT(n,n,A) (matrix-ring.scm) is built entirely on this bridge,
;;; so its proofs reduce to FINSUM algebra rather than list/LENGTH/NTH plumbing.
;;; ---------------------------------------------------------------------

;;; INTERVAL(a, b) = { i in NN : a <= i <= b }.  The index set of an m-by-n
;;; matrix's rows / columns is INTERVAL(1, m) / INTERVAL(1, n); it is the finite
;;; set the matrix-product sum ranges over.
(def-functoid 'INTERVAL '(a b)
  '(SEP i NN (AND (<= a i) (<= i b))))

;;; interval-membership MOVED 2026-09-15 (wave 6) to theorem-library/interval-membership.scm, where it is PROVEN modulo 0.

;;; The empty index interval, INTERVAL(1, 0) = EMPTY-SET (an equation, so that
;;; finsum-empty, phrased over the literal EMPTY-SET, fires after one subst), is
;;; `interval-1-0-empty' -- PROVEN in theorem-library/mat-basics.scm since
;;; 2026-09-16; it was a support here.

;;; interval-card RETIRED 2026-09-18 (rake batch 5): proven modulo 0 in theorem-library/rake-combinatorics2.scm
;; CARD of an interval with a NATURAL upper bound is a natural number: the
;; interval is finite.  The guard is on the UPPER bound alone -- INTERVAL is a
;; separation over NN, so any natural upper bound makes it finite whatever the
;; lower bound is -- and it is not decoration.  Stated unguarded, as it was
;; until 2026-08-12, this is FALSE under a DEFINED CARD (the least ordinal in
;; bijection with the set): INTERVAL(1, b) for a non-natural b is all of NN,
;; whose cardinal is omega, not a natural.  So the unguarded form blocked
;; defining CARD at all, which is what it now stops doing.
;;
;; The citing sites are matrix proofs whose theorem statements do NOT type
;; their dimensions (matmul-assoc quantifies `m n k l' with premises only
;; `IN P (MAT m n (CARR A))'), so the obligation comes off the MATRIX:
;; `mat-rows-in-nn' (theorem-library/mat-basics.scm) reads `IN m NN' out of
;; `IN Q (MAT m n X)'.  Every site here passes 1 below and a dimension above,
;; and at every one of them that dimension is the ROW dimension of some matrix
;; in context.

;;; MATOF(m, n, g) -- the m-by-n matrix whose (i, j) entry is g(i, j).
;;; g is applied as a function of the index pair: g(i, j) = g([i, j]).
;;;
;;; MATOF is the UNIQUE matrix of shape [m, n] whose (i, j) entry is g(i, j).  Its
;;; codomain is IMAGE(g, index-box) so the description is well-posed among matrices
;;; (uniqueness = matrix-entry-extensionality).
;;;
;;; All three facts about it -- matof-exists, entry-of-matof, matof-in-mat --
;;; are PROVEN (2026-09-16), from the list tabulation primitive of
;;; theorem-library/tuple-tabulation.scm.
(def-functoid 'MATOF '(m n g)
  '(IOTA P
     (AND (IN P (MAT m n (IMAGE g (CARTESIAN (INTERVAL 1 m) (INTERVAL 1 n)))))
          (FORALL i (IMPLIES (IN i (INTERVAL 1 m))
            (FORALL j (IMPLIES (IN j (INTERVAL 1 n))
              (= (ENTRY P i j) (g i j)))))))))

;; Existence of the tabulation (`matof-exists') and its entry read-off
;; (`entry-of-matof') are THEOREMS, guarded on m, n in NN and on definedness of
;; g over the index box: theorem-library/tuple-tabulation.scm.  Uniqueness is
;; matrix-entry-extensionality; `matof-in-mat' (theorem-library/matof-in-mat.scm)
;; combines the two through iota-d.

;;; matrix-entry-extensionality -- the workhorse: two m-by-n matrices over X are
;;; equal iff they agree entrywise.  Turns every matrix identity into an entry
;;; identity (provable by FINSUM algebra downstream).

;;; entry-in-carrier -- the entries of a matrix over X lie in X (typing).

;;; ---------------------------------------------------------------------
;;; MATMUL(A, P, Q) -- matrix multiplication over a ring A.
;;;
;;;   (P Q)_{ik} = sum_{j=1}^{n} P_{ij} * Q_{jk}      (product in the ring A)
;;;
;;; a MATOF whose entry function tabulates that sum.  The sum is a FINSUM over
;;; INTERVAL(1,n) in A's additive abelian group (RING-ADDITIVE-AG A, views.scm);
;;; the inner dimension n and the outer m, k are read off SIZE(P), SIZE(Q).
;;; Multiplication is total (garbage-in/garbage-out off its typed domain); the
;;; content lives in matmul-type / matmul-entry and the ring theorems below.
(def-functoid 'MATMUL '(A P Q)
  '(MATOF (NTH 1 (SIZE P)) (NTH 2 (SIZE Q))
     (VNB-LAMBDA (LIST i k) (CARTESIAN (INTERVAL 1 (NTH 1 (SIZE P))) (INTERVAL 1 (NTH 2 (SIZE Q))))
       (FINSUM (RING-ADDITIVE-AG A)
               (VNB-LAMBDA j (INTERVAL 1 (NTH 2 (SIZE P))) ((MUL A) (ENTRY P i j) (ENTRY Q j k)))
               (INTERVAL 1 (NTH 2 (SIZE P)))))))

;;; Typing: an (m x n) times (n x k) product over a ring A is an (m x k) matrix
;;; over the ring's carrier.

;;; The entry formula (the computation rule that reduces a product to a FINSUM,
;;; on which every ring axiom below is proved).
;;;
;;; GUARDED on 1 <= n (2026-09-16).  At n = 0 it is FALSE: P = [[]] is 1-by-0,
;;; Q = [] is in MAT(0, 1, CARR A), MATMUL reads its column count off
;;; SIZE([]) = [0, 0], so MATMUL(A, P, Q) is 1-by-0 and its (1,1) entry is
;;; NTH(1, []) -- while the right side is the empty sum ZERO(A), for every
;;; ring A.  (A zero-row matrix does not determine its column count; see the
;;; file header.)  The guard is free at the citers that hold an index j in
;;; INTERVAL(1, n).

;;; matprod-summand-type: the product-entry summand j |-> P_{ij}.Q_{jc} is a
;;; function [1,n] -> CARR A, for P:MAT(m,n), Q:MAT(n,nn).  The FUN-typing every
;;; finsum-single/two-support call over a matrix-product entry needs.  General in
;;; Q, so one PSS serves matmul-entry collapses for MATUNIT / ELEM-F/G/H / ... .

;;; ---------------------------------------------------------------------
;;; The ring MAT-RING(A, n) of n-by-n matrices over a ring A.
;;;
;;; All operations tabulate an entry function via MATOF, so their action is
;;; read off ENTRY: addition/negation are entrywise, ZEROMAT is the all-zero
;;; matrix, IDENTMAT is the Kronecker delta (ONE on the diagonal, ZERO off it),
;;; and multiplication is MATMUL.  MAT-RING packages them as a RING structure
;;; (carrier MAT(n,n,CARR A); slots ADD MUL NEG ZERO ONE), whose being a ring
;;; (when A is) is the theorem to prove -- mat-ring-is-ring, next.
;;; ---------------------------------------------------------------------

;;; entrywise sum  (P + Q)_{ij} = P_{ij} + Q_{ij}
(def-functoid 'MATADD '(A P Q)
  '(MATOF (NTH 1 (SIZE P)) (NTH 2 (SIZE P))
     (VNB-LAMBDA (LIST i j) (CARTESIAN (INTERVAL 1 (NTH 1 (SIZE P))) (INTERVAL 1 (NTH 2 (SIZE P)))) ((ADD A) (ENTRY P i j) (ENTRY Q i j)))))

;;; entrywise negation  (-P)_{ij} = -(P_{ij})
(def-functoid 'MATNEG '(A P)
  '(MATOF (NTH 1 (SIZE P)) (NTH 2 (SIZE P))
     (VNB-LAMBDA (LIST i j) (CARTESIAN (INTERVAL 1 (NTH 1 (SIZE P))) (INTERVAL 1 (NTH 2 (SIZE P)))) ((NEG A) (ENTRY P i j)))))

;;; entrywise scalar multiple  (r*P)_{ij} = r * P_{ij}.  Not a MAT-RING slot:
;;; it is the scalar action on matrices, used by the coefficient-row linearity
;;; bricks (matact-row-linear-proof.scm).  The scalar is named `r', not `a':
;;; `a' folds onto the ring argument `A'.
(def-functoid 'MATSCALE '(A r P)
  '(MATOF (NTH 1 (SIZE P)) (NTH 2 (SIZE P))
     (VNB-LAMBDA (LIST i j) (CARTESIAN (INTERVAL 1 (NTH 1 (SIZE P))) (INTERVAL 1 (NTH 2 (SIZE P)))) ((MUL A) r (ENTRY P i j)))))

;;; the all-zero m-by-n matrix over A
(def-functoid 'ZEROMAT '(A m n)
  '(MATOF m n (VNB-LAMBDA (LIST i j) (CARTESIAN (INTERVAL 1 m) (INTERVAL 1 n)) (ZERO A))))

;;; the n-by-n identity matrix: ONE on the diagonal, ZERO off it (Kronecker delta)
(def-functoid 'IDENTMAT '(A n)
  '(MATOF n n (VNB-LAMBDA (LIST i j) (CARTESIAN (INTERVAL 1 n) (INTERVAL 1 n)) (IF (= i j) (ONE A) (ZERO A)))))

;;; MAT-RING(A, n): the ring of n-by-n matrices over A, as a RING 6-tuple
;;; (CARR ADD MUL NEG ZERO ONE).  The ops are curried into binary/unary maps on
;;; the carrier so they fit the RING structure shape.
(def-functoid 'MAT-RING '(A n)
  '(LIST (MAT n n (CARR A))
         (VNB-LAMBDA (LIST P Q) (CARTESIAN (MAT n n (CARR A)) (MAT n n (CARR A))) (MATADD A P Q))
         (VNB-LAMBDA (LIST P Q) (CARTESIAN (MAT n n (CARR A)) (MAT n n (CARR A))) (MATMUL A P Q))
         (VNB-LAMBDA P (MAT n n (CARR A)) (MATNEG A P))
         (ZEROMAT A n n)
         (IDENTMAT A n)))

;;; ---------------------------------------------------------------------
;;; Plumbing the ring proofs cite (matrix-ring-proof.scm): the identity
;;; matrix's entries + typing, the additive-group read-offs of RING-ADDITIVE-AG
;;; (views.scm), and the single-index-support FINSUM fact behind the identity.
;;; ---------------------------------------------------------------------

;;; entries of the identity matrix: ONE on the diagonal, ZERO off it
;;; (entry-of-identmat), and its two branches pre-resolved so a proof never has
;;; to reduce the IF (identmat-entry-diag / -off; cf. matunit-entry-off-row /
;;; matunit-entry-k-row).  Supports here until 2026-09-16; now THEOREMS, with
;;; the premises (IS-RING A) and (IN n NN) added after the binders (the binder
;;; lists are unchanged).  Unguarded the three were FALSE: IDENTMAT(A, n) is
;;; MATOF(n, n, ...), a description over MAT(n, n, ...), and MAT(3/2, 3/2, X) is
;;; empty (mat-rows-in-nn), so IDENTMAT(A, 3/2) has no value and `=' -- the
;;; definedness predicate -- fails; and for A not a ring (A := 0) ONE(A) and
;;; ZERO(A) do not denote, so for n >= 1 no tabulation exists.
;;; RETIRED 2026-09-16 (proven): entry-of-identmat -- theorem-library/elem-entry-readoffs.scm
;;; RETIRED 2026-09-16 (proven): identmat-entry-diag -- theorem-library/elem-entry-readoffs.scm
;;; RETIRED 2026-09-16 (proven): identmat-entry-off -- theorem-library/elem-entry-readoffs.scm

;;; -----------------------------------------------------------------------
;;; UNITROW(A, n, i) -- the 1-by-n row vector e_i: ONE in column i, ZERO
;;; elsewhere.  The coefficient row that reads off the i-th member of a
;;; sequence; used to test relation-freeness one coordinate at a time.
(def-functoid 'UNITROW '(A n i)
  '(MATOF 1 n (VNB-LAMBDA (LIST rw cl) (CARTESIAN (INTERVAL 1 1) (INTERVAL 1 n)) (IF (= cl i) (ONE A) (ZERO A)))))

;;; The UNITROW typing and read-offs were supports here until 2026-09-16; they
;;; are now THEOREMS, GUARDED.  unitrow-type on (IN n NN): for n := 3/2 the
;;; membership (IN _ (MAT 1 3/2 X)) is false for every term (mat-cols-in-nn).
;;; The two entry read-offs also on (IS-RING A): for A := 0, ONE(A) / ZERO(A)
;;; do not denote, so UNITROW(A, n, i) has no value.
;;; RETIRED 2026-09-16 (proven): unitrow-type -- theorem-library/mat-typing-bundle.scm
;;; RETIRED 2026-09-16 (proven): unitrow-entry-at -- theorem-library/elem-entry-readoffs.scm
;;; RETIRED 2026-09-16 (proven): unitrow-entry-off -- theorem-library/elem-entry-readoffs.scm

;;; -----------------------------------------------------------------------
;;; BLOCK(P, k, l) -- the leading k-by-l block of P (rows 1..k, columns 1..l).
;;; The truncation SUBMAT does not give: SUBMAT deletes row 1 and column 1,
;;; BLOCK keeps an initial segment of both.  Used to cut a matrix down to the
;;; rows carrying the nonzero part of a Smith staircase.
(def-functoid 'BLOCK '(P k l)
  '(MATOF k l (VNB-LAMBDA (LIST i j) (CARTESIAN (INTERVAL 1 k) (INTERVAL 1 l)) (ENTRY P i j))))


;;; entry-of-block -- BLOCK(P,k,l)_{ij} = P_{ij} -- was a support here until
;;; 2026-09-16; it is now a THEOREM, GUARDED on block-type's premises, which
;;; needed three NEW binders m, n, X -- APPENDED after the old list
;;; (P k l i j), so every citation gains three trailing arguments `m n X'.
;;; Unguarded it was FALSE: for k := 3/2 the
;;; MATOF behind BLOCK(P, k, l) has no value (MAT(3/2, l, Y) is empty); and for
;;; P := [], k = l = 1 the one tabulated value ENTRY([], 1, 1) does not denote,
;;; so no 1-by-1 tabulation exists either.  block-type's premises make every
;;; tabulated value an entry of P inside P's own index box.
;;; RETIRED 2026-09-16 (proven): entry-of-block -- theorem-library/elem-entry-readoffs.scm

;;; SNOC-COL(w, n, x) -- append the vector x to the length-n column sequence w,
;;; giving the length-(succ n) sequence [w_1, ..., w_n, x].  SNOC-ROW(c, n, r)
;;; is the row analogue: append the scalar r to the width-n row c.  The length
;;; is an explicit argument (as in BLOCK), so the entry read-offs are stated at
;;; n and succ n without recovering a dimension from SIZE.  They are the `cons'
;;; the spans-submodule-fg induction step builds its longer spanning sequence
;;; (w', x0) and its longer coefficient row (d, q) with.
(def-functoid 'SNOC-COL '(w n x)
  '(MATOF (succ n) 1 (VNB-LAMBDA (LIST i_ j_) (CARTESIAN (INTERVAL 1 (succ n)) (INTERVAL 1 1)) (IF (= i_ (succ n)) x (ENTRY w i_ 1)))))
(def-functoid 'SNOC-ROW '(c n r)
  '(MATOF 1 (succ n) (VNB-LAMBDA (LIST i_ j_) (CARTESIAN (INTERVAL 1 1) (INTERVAL 1 (succ n))) (IF (= j_ (succ n)) r (ENTRY c 1 j_)))))

;; the appended element is `v', NOT `x': the set param `X' folds to `x' (MIT
;; case-fold), so an element `x' would collide with the set -- the trap that
;; broke this support once (the inner x shadowed the set X in `(IN x X)').


;;; The four SNOC read-offs (entry-of-snoc-col, snoc-col-last,
;;; entry-of-snoc-row, snoc-row-last) were supports here until 2026-09-16; they
;;; are now THEOREMS, GUARDED on the premises of the
;;; matching *-type fact, which needed a NEW binder X -- APPENDED at the end of
;;; the list, so every citation gains one trailing argument (the carrier).  The
;;; appended element's binder is renamed x -> v for the reason given above
;;; snoc-col-type (x and X are one symbol); its POSITION is unchanged.
;;; Unguarded they were FALSE: for w := [], n := 1 the tabulated value
;;; ENTRY([], 1, 1) at row 1 does not denote, so SNOC-COL([], 1, x) -- a
;;; description over MAT(2, 1, ...) -- has no value, and the left side of every
;;; one of the four read-offs is then undefined; likewise with c := [] for the
;;; row forms, and with n := 3/2 for all four (succ(3/2) is not natural).
;;; RETIRED 2026-09-16 (proven): entry-of-snoc-col -- theorem-library/elem-entry-readoffs.scm
;;; RETIRED 2026-09-16 (proven): snoc-col-last -- theorem-library/elem-entry-readoffs.scm
;;; RETIRED 2026-09-16 (proven): entry-of-snoc-row -- theorem-library/elem-entry-readoffs.scm
;;; RETIRED 2026-09-16 (proven): snoc-row-last -- theorem-library/elem-entry-readoffs.scm

;;; RING-ADDITIVE-AG read-offs (the view maps ring's CARR/ZERO to the AG's
;;; CARR/IDEN; derivable by unfolding the view, named for convenience).
;;; ras-carr MOVED 2026-09-15 (wave 6) to theorem-library/ag-view-read-offs.scm, where it is PROVEN modulo 0 -- RESTATED with an IS-RING guard (the unguarded = form was unprovable: rfl owed definedness of (NTH k A) for an arbitrary tuple).
;;; ras-id MOVED 2026-09-15 (wave 6) to theorem-library/ag-view-read-offs.scm, where it is PROVEN modulo 0 -- RESTATED with an IS-RING guard (the unguarded = form was unprovable: rfl owed definedness of (NTH k A) for an arbitrary tuple).
;;; ras-op MOVED 2026-09-15 (wave 6) to theorem-library/ag-view-read-offs.scm, where it is PROVEN modulo 0 -- RESTATED with an IS-RING guard (the unguarded = form was unprovable: rfl owed definedness of (NTH k A) for an arbitrary tuple).
;; NOTE: ring var is `s' (not A) -- MIT case-folds, so (FORALL A (FORALL a ..))
;; would shadow-collide.  Follows the ring.scm axiom convention.
;;; ring-neg-in-carr is PROVEN (2026-08-31) in theorem-library/op-typing.scm, with the
;;; other six applied-form op typings: one driver over the IS-X unfold plus
;;; apply-tupling-2 and fun-apply-type-c -- the derivation the warrant here
;;; recited.

;;; RETIRED 2026-09-17 (proven): finsum-single-support -- theorem-library/finsum-single-support.scm
;;; (a finite sum whose summand vanishes off a single index i0 equals its value
;;; there; the engine behind IDENTMAT being a two-sided identity for MATMUL).
;;; Proven modulo 0 by induction on the fold length, transferred along FIN-ENUM.

;;; finsum-two-support: a finite sum whose summand vanishes off two indices
;;; i0 /= i1 equals the group product of its values there.  (The two-term analogue
;;; of finsum-single-support; the engine behind elem-g-action's c=l column, where
;;; G=I+r.E[k,l] has support at both the diagonal l and the unit's k.)

;;; =====================================================================
;;; The matrix-ring axioms -- the obligations toward mat-ring-is-ring.
;;;
;;; STATED here as warranted supports; every one is provable through the
;;; tabulation bridge (matrix-entry-extensionality reduces it to an ENTRY
;;; identity, then matmul-entry / entrywise ring axioms / FINSUM lemmas close
;;; it), and the bridge is validated: the IDENTMAT-left-identity proof was built
;;; to the point where its structure (extensionality reduction + matmul-entry
;;; expansion + the single-surviving-term FINSUM collapse) is fully worked out
;;; (see calculus/identmat-build.scm).  Left asserted for now [[feedback-pss-
;;; over-proof-slog]]; to be discharged systematically alongside mat-ring-is-ring.
;;;
;;;   * additive: MATADD is a commutative group with unit ZEROMAT, inverse MATNEG
;;;     -- entrywise from A's additive group (ring-add-*).
;;;   * multiplicative: MATMUL is associative with unit IDENTMAT
;;;     -- assoc = finsum-fubini + distributivity (the crux); unit = single-
;;;        surviving-term FINSUM.
;;;   * distributive: MATMUL over MATADD -- finsum-additive.
;;; =====================================================================

;;; ---- typing of the operations ----

;;; The entry read-off for MATADD (matadd-entry).  entry-of-matof cannot do it
;;; directly: MATADD tabulates with (NTH 1 (SIZE P)) / (NTH 2 (SIZE P)) rather
;;; than literal m, n, so its MATOF head never matches a goal stated at m, n.
;;; It was a support here, warranted as matmul-entry is, until 2026-09-16; it is
;;; now a THEOREM (mat-size-rows / mat-size-cols identify the two SIZE terms
;;; with m, n once the row index gives 1 <= m), GUARDED on (IS-RING A), after
;;; the binders.  Unguarded it was FALSE: for A a tuple that is not a ring (A := [S, 0, 0, 0, 0, 0] with S a
;;; nonempty set, say), P and Q can be matrices over CARR A = S while
;;; (ADD A)(x, y) = 0(x, y) does not denote, so the tabulation MATADD has no
;;; value and neither does its entry.  matscale-entry: the same, with MUL.
;;; RETIRED 2026-09-16 (proven): matadd-entry -- theorem-library/elem-entry-readoffs.scm
;; (It is categorized in theorem-library/matact-row-linear-proof.scm, its first
;; consumer, as well as where it is proven.)

;;; MATSCALE typing and its entry read-off.  Same shape, same reasons, same
;;; warrants as matadd-type / matadd-entry: MATSCALE also tabulates with
;;; (NTH 1 (SIZE P)), so entry-of-matof cannot supply the read-off at m, n.
;;; matscale-entry is, like matadd-entry, a THEOREM since 2026-09-16, guarded
;;; on (IS-RING A) for the same counterexample with MUL for ADD.

;;; RETIRED 2026-09-16 (proven): matscale-entry -- theorem-library/elem-entry-readoffs.scm
;;; zeromat-type / entry-of-zeromat were supports here until 2026-09-16; they
;;; are now THEOREMS, GUARDED on (IN m NN), (IN n NN) (and entry-of-zeromat on
;;; (IS-RING A)).  Unguarded they were false: for m := 3/2 the
;;; membership in MAT(3/2, n, X) is false for every term (mat-rows-in-nn), and
;;; ZEROMAT(A, 3/2, n) has no value; for A := 0, ZERO(A) does not denote.
;;; RETIRED 2026-09-16 (proven): zeromat-type -- theorem-library/mat-typing-bundle.scm

;;; The entry read-off for ZEROMAT.  Unlike matadd-entry this one IS an
;;; entry-of-matof instance (ZEROMAT tabulates at the literal m, n), but it is
;;; stated separately for the same reason entry-of-identmat is: every consumer
;;; would otherwise unfold the functoid and beta-reduce by hand.
;;; RETIRED 2026-09-16 (proven): entry-of-zeromat -- theorem-library/elem-entry-readoffs.scm

;;; ---- MATADD is a commutative group (entrywise) ----
;;; matadd-comm RETIRED 2026-09-19 (rake batch 6): proven modulo 0 in theorem-library/rake-matrix-laws.scm
;;; matadd-assoc RETIRED 2026-09-19 (rake batch 6): proven modulo 0 in theorem-library/rake-matrix-laws.scm
;;; matadd-zero-left RETIRED 2026-09-19 (rake batch 6): proven modulo 0 in theorem-library/rake-matrix-laws.scm
;;; matadd-neg-left RETIRED 2026-09-19 (rake batch 6): proven modulo 0 in theorem-library/rake-matrix-laws.scm

;;; ---- MATMUL: associative, with IDENTMAT as two-sided unit ----
;;; matmul-assoc -- THE crux, PROVEN via finsum-fubini in
;;; theorem-library/matmul-assoc-proof.scm: matrix-entry-extensionality reduces
;;; (PQ)R = P(QR) to an entry identity, both entries are expanded to the SAME
;;; canonical double sum sum_c sum_j (P_{rj} Q_{jc}) R_{c,col} (triple-entry-
;;; left/right), and finsum-fubini interchanges the summation order.  The bricks
;;; that expansion rests on (matmul-entry twice + general-ring distribution under
;;; the FINSUM binder, which the tactic layer cannot yet do -- see the earmarked
;;; finsum-congruence / general-ring finsum-distrib follow-on) are warranted here:
; triple-entry-left / triple-entry-right: PROVEN in
;; theorem-library/triple-entry-proof.scm from the (B) finite-sum bricks
;; (finsum-congruence + general-ring finsum-distrib-left/right-gen) -- formerly
;; warranted here.  matmul-assoc-summand-type (the fubini f-typing) stays warranted.
;; RE-TIERED 2026-09-15 from `proof' to `well-known', because the claim of a
;; machine proof was AUDITED and is FALSE.  The warrant named
;; calculus/identmat-build.scm; that file was run against the band and it has no
;; `(qed ...)' anywhere -- none was ever written.  It runs clean to its last form
;; and ends with TWO leaves open, and they are the two halves of the mathematics
;; rather than bookkeeping: the entry-agreement cut is never spent (its own
;; comment at :39 says "proof deferred to fill next"), and the surviving-term
;; finsum argument the warrant recites below cites none of the four bricks it
;; names.  Worse, the file states a DIFFERENT theorem: square `MAT n n' where
;; this is rectangular `MAT m n', with an added `(IN n NN)' guard and three term
;; arguments where every citer passes four.  Completed as written it would
;; retire nothing.
;; The derivation below is still the right route and all four bricks exist; what
;; is false is that anybody has run it.  `well-known' is what an unchecked
;; textbook fact is worth.
;; RE-TIERED 2026-09-15 with its left-handed twin: it claimed tier `proof' -- a
;; MECHANIZED proof exists -- while naming no file at all, and the twin's named
;; file turned out to prove nothing.  Nothing in this tree has ever checked it.

;;; ---- distributivity of MATMUL over MATADD ----
;;; matmul-left-dist RETIRED 2026-09-19 (rake batch 6): UNDER-GUARDED (not false): every other whole-matrix product law carries the guard n = 0 => (m = 0 or k = 0) since the 2026-09-16 surgery, and without it neither side can be typed in MAT(m,k,CARR A).  Proven with that one premise added as the -guarded name in theorem-library/rake-matrix-laws.scm; the one citer (mat-ring-proof) has the guard in context
;;; matmul-right-dist RETIRED 2026-09-19 (rake batch 6): UNDER-GUARDED (not false): every other whole-matrix product law carries the guard n = 0 => (m = 0 or k = 0) since the 2026-09-16 surgery, and without it neither side can be typed in MAT(m,k,CARR A).  Proven with that one premise added as the -guarded name in theorem-library/rake-matrix-laws.scm; the one citer (mat-ring-proof) has the guard in context

;;; ---- right-handed companions of the additive-group laws ----
;; matrix.scm asserts only the LEFT zero/inverse laws; the RIGHT ones (needed for
;; the two-sided is-identity / has-inverses clauses of IS-RING) follow by
;; matadd-comm.  Stated so the assembly proof closes them without an in-proof
;; commutativity rewrite.  Same warranted category as the -left originals.
;;; matadd-zero-right RETIRED 2026-09-19 (rake batch 6): proven modulo 0 in theorem-library/rake-matrix-laws.scm
;;; matadd-neg-right RETIRED 2026-09-19 (rake batch 6): proven modulo 0 in theorem-library/rake-matrix-laws.scm

;; ---- MAT-RING slot read-offs + set-hood / lambda-typing bricks ----
;; The assembly proof of mat-ring-is-ring (theorem-library/mat-ring-proof.scm)
;; unfolds IS-RING into its 14 conjuncts and reduces each through MAT-RING's
;; slots.  These bricks are what the reduction rests on.  NOTE 2026-09-19: the claims
;; below that "the machinery cannot compute them" are STALE.  All of the read-offs and both
;; FUN typings are THEOREMS (theorem-library/rake-det-small.scm, rake-mat-ring-readoffs.scm):
;; `slot' reads a slot of a constructor, and `lam-t' has typed a binder LIST against a
;; CARTESIAN domain componentwise since 2026-08-14.  The original reasoning, kept as history:
;;  * the SLOT read-offs (carr/add/mul/neg/zero/one) are pinned per-slot because
;;    the accessor macetes CARR/ADD/MUL/NEG/... are keyed by NAME and last-write-
;;    wins across structures (MUL is slot 2 in monoid/group/AG but slot 3 in RING,
;;    so a global `mac MUL` reduces to the wrong slot);
;;  * mat-ring-add-fun / mat-ring-mul-fun: lam-t types only single-binder lambdas,
;;    so the 2-binder curried ADD/MUL into FUN(CARTESIAN A A, B) is warranted
;;    (NEG, single-binder, is discharged genuinely by lam-t in the proof);
;;  * mat-is-set: MAT(m,n,X) is a SEP over the set MATRIX(X), hence a set.
;;
;; The six SLOT read-offs are GUARDED 2026-09-16 on (IS-RING a) and (IN n NN),
;; after the binders; mat-ring-proof uses them as macetes, and every leaf there
;; carries both hypotheses.  mat-ring-zero / mat-ring-one are FALSE without
;; them: for n := 3/2, ZEROMAT(a, n, n) and IDENTMAT(a, n) are descriptions over
;; the empty MAT(3/2, 3/2, ...) and have no value, so the right-hand side does
;; not denote; for a := 0 (n >= 1) ZERO(a) / ONE(a) do not denote, and neither
;; do the tabulations.  For CARR / ADD / MUL / NEG the right-hand side mentions
;; CARR(a), which for a := 0 (not a tuple) does not denote either, so the same
;; guard on a is forced; the guard on n is forced for them only if LIST is
;; strict (a tuple with an undefined component is undefined), which the theory
;; neither asserts nor denies -- guarded as mat-ring-zero, since every citer has
;; the hypothesis and a slot read-off should not depend on the answer.
;;; mat-ring-carr RETIRED 2026-09-19 (rake batch 6): proven modulo 0 in theorem-library/rake-mat-ring-readoffs.scm
;;; mat-ring-add RETIRED 2026-09-19 (rake batch 6): proven modulo 0 in theorem-library/rake-mat-ring-readoffs.scm
;;; mat-ring-mul RETIRED 2026-09-19 (rake batch 6): proven modulo 0 in theorem-library/rake-mat-ring-readoffs.scm
;;; mat-ring-neg RETIRED 2026-09-19 (rake batch 6): proven modulo 0 in theorem-library/rake-mat-ring-readoffs.scm
;;; mat-ring-zero RETIRED 2026-09-19 (rake batch 6): proven modulo 0 in theorem-library/rake-mat-ring-readoffs.scm
;;; mat-ring-one RETIRED 2026-09-18 (rake batch 5b): proven in theorem-library/rake-det-small.scm
;;; mat-ring-add-fun RETIRED 2026-09-19 (rake batch 6): proven modulo 0 in theorem-library/rake-mat-ring-readoffs.scm
;;; mat-ring-mul-fun RETIRED 2026-09-19 (rake batch 6): proven modulo 0 in theorem-library/rake-mat-ring-readoffs.scm

;; ---- the headline: MAT(n,n,A) is a ring ----
;; PROVEN (not asserted) in theorem-library/mat-ring-proof.scm: the IS-RING iff
;; is unfolded and each of its 14 conjuncts is discharged -- the slot read-offs
;; above reduce MAT-RING's accessors to the matrix ops, then each property clause
;; is closed against the corresponding matrix-ring axiom (matadd-*, matmul-*,
;; identmat-*).  So mat-ring-is-ring is installed there by (qed 'mat-ring-is-ring).
