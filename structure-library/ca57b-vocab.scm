;;; ca57b-vocab.scm -- complex-analysis 6.5 / 7 (lattices, the Weierstrass p-function): vocabulary.
;;; Agent CA-5-7B, 2026-10-30.  Destination: structure-library/.  Library: complex-analysis.
;;; No proof in this file.  Load window: after the CC vocabulary (real-part, imag-part, ZZ); nothing else.
;;;
;;; IS-LATTICE-BASIS(e1, e2)   e1, e2 in C, e1 /= 0 and e2/e1 not real (the notes' condition for
;;;                            [e1, e2] = {m e1 + n e2 : m, n in Z} to be a lattice, 6.5 and ch. 7)
;;; LATTICE(e1, e2)            [e1, e2] = {m e1 + n e2 : m, n in Z}
;;; ZZ-WALK(n)                 0, 1, -1, 2, -2, 3, ... : an enumeration of Z (by recursion on NN)
;;; CANTOR-WALK(n)             p + q i walking the diagonals p + q = d of N x N in Cantor's order
;;;                            (0,0), (1,0), (0,1), (2,0), (1,1), (0,2), ... (by recursion on NN)
;;; LATTICE-ENUM(e1, e2)       k |-> ZZ-WALK(p_k) e1 + ZZ-WALK(q_k) e2 with p_k + q_k i = CANTOR-WALK(k):
;;;                            an enumeration of the lattice, 0 first
(def-predicate 'IS-LATTICE-BASIS '(lbe1_ lbe2_)
  '(AND (IN lbe1_ CC) (AND (IN lbe2_ CC) (AND (NOT (= lbe1_ 0)) (NOT (IN (* lbe2_ (recip lbe1_)) RR))))))
(notation! 'IS-LATTICE-BASIS 'kind 'predicate 'arity 2 'english "$1, $2 is a lattice basis ($2/$1 is not real)")
(def-functoid 'LATTICE '(lte1_ lte2_)
  '(SEP ltw_ CC (FORSOME ltm_ (AND (IN ltm_ ZZ) (FORSOME ltn_ (AND (IN ltn_ ZZ) (= ltw_ (+ (* ltm_ lte1_) (* ltn_ lte2_)))))))))
(notation! 'LATTICE 'kind 'functoid 'arity 2 'english "the lattice [$1, $2]")
(def-by-nn-recursion 'ZZ-WALK '()
  0
  '(zwn_ zwv_)
  '(IF (< 0 zwv_) (- zwv_) (+ (- zwv_) 1)))
(notation! 'ZZ-WALK 'kind 'functoid 'arity 1 'english "the $1-th integer in the order 0, 1, -1, 2, -2, ...")
(def-by-nn-recursion 'CANTOR-WALK '()
  0
  '(cwn_ cwv_)
  '(IF (= (real-part cwv_) 0) (+ (imag-part cwv_) 1) (+ (- cwv_ 1) +i)))
(notation! 'CANTOR-WALK 'kind 'functoid 'arity 1 'english "the $1-th point p + q i of N x N in Cantor's diagonal order")
(def-functoid 'LATTICE-ENUM '(lne1_ lne2_)
  '(VNB-LAMBDA lnk_ NN (+ (* (ZZ-WALK (real-part (CANTOR-WALK lnk_))) lne1_) (* (ZZ-WALK (imag-part (CANTOR-WALK lnk_))) lne2_))))
(notation! 'LATTICE-ENUM 'kind 'functoid 'arity 2 'english "the enumeration of the lattice [$1, $2], 0 first")

;; Printed notation (ELLTH-R0, 2026-12-10): the notes' symbols; the english readings above are kept.
(notation! 'IS-LATTICE-BASIS 'tex "({$1}, {$2}) \\text{ is a lattice basis}")
(notation! 'LATTICE 'tex "[{$1}, {$2}]")
(notation! 'ZZ-WALK 'tex "\\mathrm{zw}({$1})")
(notation! 'CANTOR-WALK 'tex "\\mathrm{cw}({$1})")
(notation! 'LATTICE-ENUM 'tex "\\mathrm{enum}_{[{$1}, {$2}]}")
