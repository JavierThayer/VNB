;;; ca8-elliptic-facts-vocab.scm -- the limit of a complex function at a point through its domain, used to
;;; extend an elliptic function without poles to an entire one (theorem-library/ca8-elliptic-facts.scm).
;;; DEFINITIONS ONLY.  Agent CA-8I, 2026-11-07.  Library: complex-analysis.
;;;
;;;   IS-CC-LIMIT-AT(U, f, a, v)   v is a complex number and f(y) tends to v as y tends to a through U \ {a}:
;;;                                for every eps > 0 there is a delta > 0 with |f(y) - v| < eps for every y in U
;;;                                with 0 < |y - a| < delta.
;;;   CC-LIMIT-AT(U, f, a)         THE such v (an IOTA; it denotes when a limit exists and a punctured ball about a
;;;                                lies in U: cc-limit-at-unique, cc-limit-at-value).
;;; Binders: lmzu_ lmzf_ lmza_ lmzv_ lmze_ lmzd_ lmzy_ lmzw_.  None folds onto a class name, an accessor or a
;;; registered constant.  Load window: after the metric balls and POS-RR.

(def-predicate 'IS-CC-LIMIT-AT '(lmzu_ lmzf_ lmza_ lmzv_)
  '(AND (IN lmzv_ CC)
     (FORALL lmze_ (IMPLIES (POS-RR lmze_) (FORSOME lmzd_ (AND (POS-RR lmzd_)
       (FORALL lmzy_ (IMPLIES (IN lmzy_ lmzu_) (IMPLIES (< 0 (magnitude (- lmzy_ lmza_)))
         (IMPLIES (< (magnitude (- lmzy_ lmza_)) lmzd_) (< (magnitude (- (lmzf_ lmzy_) lmzv_)) lmze_)))))))))))
(notation! 'IS-CC-LIMIT-AT 'kind 'predicate 'arity 4 'english "$2 tends to $4 at $3 through $1")

(def-functoid 'CC-LIMIT-AT '(lmzu_ lmzf_ lmza_) '(IOTA lmzw_ (IS-CC-LIMIT-AT lmzu_ lmzf_ lmza_ lmzw_)))
(notation! 'CC-LIMIT-AT 'kind 'functoid 'arity 3 'english "the limit of $2 at $3 through $1")

;; Printed notation (ELLTH-R0, 2026-12-10): the notes' symbols; the english readings above are kept.
(notation! 'IS-CC-LIMIT-AT 'tex "\\lim_{z \\to {$3},\\, z \\in {$1}} {$2}(z) = {$4}")
(notation! 'CC-LIMIT-AT 'tex "\\lim_{z \\to {$3},\\, z \\in {$1}} {$2}(z)")
