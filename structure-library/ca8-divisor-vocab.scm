;;; ca8-divisor-vocab.scm -- complex-analysis 8.12 in the book's divisor form: the degree a divisor prescribes, and
;;; the list x(0), ..., x(r - 1) followed by a constant.  DEFINITIONS ONLY; the laws are proven in
;;; theorem-library/ca8-elliptic-general.scm.  Agent CA-8K, 2026-11-07.  Library: complex-analysis.
;;;
;;;   DIV-DEG(W, s, d, a, n)   the sum of the d(k), k < n, with a - s(k) in W: the degree at a that the divisor
;;;                            sum_{k < n} d(k) [s(k)] prescribes to an elliptic function for W (primitive
;;;                            recursion on n, as COUNT-CONG).
;;;   APPEND-CONST(x, r, c)    the sequence j |-> x(j) for j < r and c for j >= r: x(0), ..., x(r - 1) followed by
;;;                            copies of c (used to repeat a point by its multiplicity).
;;; REJECTED ALTERNATIVE for the divisor: a finite function from points to ZZ (a FINSUM over its support).  The
;;; book lists the points s_1, ..., s_n with their integers d_1, ..., d_n; the indexed form is that list.
;;; Binders: dvw_ dvs_ dvd_ dva_ dvn_ dvv_, acx_ acr_ acc_ acj_.  None folds onto a class name or a constant.
;;; Load window: after ca8-elliptic-vocab (COUNT-CONG) and the CC vocabulary.

(def-by-nn-recursion 'DIV-DEG '(dvw_ dvs_ dvd_ dva_) 0 '(dvn_ dvv_) '(IF (IN (- dva_ (dvs_ dvn_)) dvw_) (+ dvv_ (dvd_ dvn_)) dvv_))
(notation! 'DIV-DEG 'kind 'functoid 'arity 5 'english "the sum of the $3(k), k < $5, with $4 - $2(k) in $1")

(def-functoid 'APPEND-CONST '(acx_ acr_ acc_) '(VNB-LAMBDA acj_ NN (IF (< acj_ acr_) (acx_ acj_) acc_)))
(notation! 'APPEND-CONST 'kind 'functoid 'arity 3 'english "the sequence $1(0), ..., $1($2 - 1) followed by copies of $3")

;; Printed notation (ELLTH-R0, 2026-12-10): the notes' symbols; the english readings above are kept.
(notation! 'DIV-DEG 'tex "\\sum_{k < {$5},\\ {$4} - {$2}(k) \\in {$1}} {$3}(k)")
(notation! 'APPEND-CONST 'tex "({$1}(0), \\ldots, {$1}({$2} - 1), {$3}, {$3}, \\ldots)")
