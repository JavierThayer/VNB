;;; ca8-degree-vocab.scm -- the degree of a function at a point (complex-analysis Def. 4.16, as HAS-DEGREE of
;;; structure-library/ca8-elliptic-vocab reads it).  Agent CA-8M, 2026-11-07.  Library: complex-analysis.
;;;
;;; DEGREE(f, a)   THE integer d with HAS-DEGREE(f, a, d) (the ZZ guard makes the description certify its value).  It denotes when f has a degree at a and that degree is unique;
;;;                uniqueness is has-degree-unique (CA-8L, theorem-library/ca8-elliptic-extend.scm), which
;;;                elliptic-degree-sum-at cites; degree-value keeps it as a hypothesis (HU) and so is not tied to it.
;;; Binders e8df_ e8da_ e8dd_: used by no other body.
(def-functoid 'DEGREE '(e8df_ e8da_) '(IOTA e8dd_ (AND (IN e8dd_ ZZ) (HAS-DEGREE e8df_ e8da_ e8dd_))))
(notation! 'DEGREE 'kind 'functoid 'arity 2 'english "the degree of $1 at $2")

;; Printed notation (ELLTH-R0, 2026-12-10): the notes' symbols; the english readings above are kept.
(notation! 'DEGREE 'tex "\\deg({$1}, {$2})")
