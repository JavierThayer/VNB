;;; fx3-vocab.scm -- THE MULTI-INDEX FALLING FACTORIAL.  DEFINITIONS ONLY.
;;; Agent FT-EX3, wave FT3 (2026-12-07).  New definitions, the user's to confirm.
;;; DESTINATION: structure-library/fx3-vocab.scm.  Library: analysis (beside fpt-vocab).
;;; Load window: after structure-library/fpt-vocab (MI-FACT-UPTO, MI-POW-UPTO, the pattern followed here);
;;; before theorem-library/fx3-mono.
;;;
;;;   MI-FALL-UPTO(be, al, k)   prod_{i <= k} falling(be(i), al(i))    (recursion on k, as MI-FACT-UPTO)
;;;   MI-FALL(n, be, al)        prod_{i = 1..n} falling(be(i), al(i)) = MI-FALL-UPTO(be, al, n)
;;;
;;; falling(b, a) = b (b - 1) ... (b - a + 1) is the tree's falling factorial (structure-library, falling-zero /
;;; falling-succ); for a <= b it is b! / (b - a)!, and it is 0 for a > b.  So MI-FALL(n, be, al) is the
;;; coefficient be! / (be - al)! of th-main's formula d^al (x - x0)^be = be! / (be - al)! (x - x0)^(be - al),
;;; and it is 0 when al is not <= be: the formula needs no case split.
;;;
;;; BINDERS: every bound name starts with `fxf' and ends with `_', used by no other body in the tree.

(def-by-nn-recursion 'MI-FALL-UPTO '(fxfb_ fxfa_)
  '1
  '(fxfk_ fxfv_)
  '(* fxfv_ (falling (fxfb_ (succ fxfk_)) (fxfa_ (succ fxfk_)))))
(notation! 'MI-FALL-UPTO 'kind 'functoid 'arity 3
           'english "the product of the falling factorials of the first $3 entries of $1 by the entries of $2")

(def-functoid 'MI-FALL '(n be al) '(MI-FALL-UPTO be al n))
(notation! 'MI-FALL 'kind 'functoid 'arity 3
           'english "the falling factorial of the multi-index $2 by the multi-index $3 on [1, $1]"
           'noun "$2!/($2-$3)!")
