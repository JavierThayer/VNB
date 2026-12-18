;;; reduce.scm -- REDUCE: left-fold of a binary op over a finite indexed
;;; family.  Bridges the kiddie n-ary surface form (+ x y z ...) and the
;;; adult finite-sum operator SUM-AG.
;;;
;;;   (REDUCE op f n)  =  op( op( ... op(f(0), f(1)) ..., f(n-2) ), f(n-1) )
;;;
;;; for n >= 1; n = 0 is not meant (no identity argument).  The left-fold
;;; matches the bracketing the parser uses for chained n-ary infix:
;;;   x + y + z   ==   (binplus (binplus x y) z)
;;; with f(0)=x, f(1)=y, f(2)=z this is exactly (REDUCE OP f 3) for OP the binary addition.
;;; NOTE (FREF, 2026-10-29): OP is a quantified variable, so its instance must be an OBJECT
;;; term, and the surface bridge symbols binplus / bintimes are head-only (they carry no claim
;;; to be sets): the kernel refuses an instance AT them.  OP is the addition of CC as a
;;; function, (VNB-LAMBDA (LIST p q) (CARTESIAN CC CC) (+ p q)); see rake-asm-b5.scm.
;;;
;;; The kiddie surface (+ x_1 ... x_n) bridges to
;;;   (REDUCE OP (FAM-OF-LIST (LIST x_1 ... x_n)) n)
;;; via the nary-plus-N-list THEOREMS of rake-asm-b5.scm (OP the CC addition as a function; the
;;; axioms of that name in numeric-instances.scm were deleted 2026-10-12); the adult
;;; finite-sum SUM-AG bridges to (REDUCE (OPR ag) f n) for n >= 1 via
;;; sum-ag-as-reduce in sequences.scm.  The n = 0 case is purely SUM-AG's
;;; (SUM-AG(ag,f,0) = IDEN(ag)); REDUCE has no counterpart there.
;;;
;;; Why both bridges live (rather than replacing nary-plus-N with the list
;;; form): nary-plus-N -> nested binplus stays the natural rewrite when a
;;; proof is using the structure-library RING operators ((ADD R) applied is +);
;;; nary-plus-N-list -> REDUCE is the natural rewrite when a proof is
;;; reaching for SUM-AG-style finite-sum machinery.  Same kiddie surface,
;;; two downstream paths.

;;; -----------------------------------------------------------------------
;;; FAM-OF-LIST: turn a 1-indexed VNB LIST into a 0-indexed family over
;;; ORD-SEGMENT(LENGTH L), absorbing the off-by-one between NTH (1-based)
;;; and seg/SUM-AG (0-based) in one place.
;;;
;;;   (FAM-OF-LIST L) i  =  NTH(succ i, L)   for 0 <= i < LENGTH L
;;;
;;; It is defined as a function on NN, undefined at i when NTH(succ i, L) is.  The equation above
;;; is the theorem fam-of-list-apply (theorem-library/reduce-equations.scm), with `==': for a
;;; class L that is no list nothing says that NTH(succ i, L) denotes.

(def-constant 'FAM-OF-LIST
  '(fam-of-list-def
    (FORALL L
      (== (FAM-OF-LIST L) (VNB-LAMBDA i_ NN (NTH (succ i_) L))))))

;;; -----------------------------------------------------------------------
;;; RED-SEQ(op, f, m), m in NN: the partial results, counted from 0:
;;;   RED-SEQ(op, f, 0) == f(0),  RED-SEQ(op, f, succ m) == op(RED-SEQ(op, f, m), f(succ m)).

(def-by-nn-recursion 'RED-SEQ '(op f) '(f 0) '(m val) '(op val (f (succ m))))

;;; -----------------------------------------------------------------------
;;; REDUCE(op, f, n) == RED-SEQ(op, f, NN-MINUS(n, 1)).
;;;
;;; Its two equations are theorems (theorem-library/reduce-equations.scm):
;;;
;;;   reduce-one:   (REDUCE op f 1) == (f 0)
;;;   reduce-succ:  (REDUCE op f (succ n)) == (op (REDUCE op f n) (f n))     for n >= 1
;;;
;;; Nothing is meant at n = 0: the truncated subtraction makes (REDUCE op f 0) the same as
;;; (REDUCE op f 1), and no theorem should use it.  The caller chooses an identity by lifting
;;; to SUM-AG.

(def-constant 'REDUCE
  '(reduce-def
    (FORALL op (FORALL f (FORALL n
      (== (REDUCE op f n) (RED-SEQ op f (NN-MINUS n 1))))))))
