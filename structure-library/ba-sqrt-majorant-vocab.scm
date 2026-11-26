;;; kv-k-vocab.scm -- THE SCALAR MAJORANT of the half-square iteration (F. J. Thayer, "Banach Algebras and
;;; Applications", ch. 1 s. 4, Proposition 1.33 on the closed ball).  Agent BA-1125-B, wave 2026-11-25.
;;; No proof here.  Destination: structure-library/ba-sqrt-majorant-vocab.scm (any point after
;;; number-systems).  Library: analysis.
;;;
;;;   HALF-SQ-MAJ(m, 0) = 0,  HALF-SQ-MAJ(m, k + 1) = (m + HALF-SQ-MAJ(m, k)^2) / 2,
;;;
;;; the real iteration that dominates ||HALF-SQ-ITER(a, y, k)|| when m = ||y||: it increases to
;;; 1 - sqrt(1 - m) and stays below 1 when m <= 1.
(def-by-nn-recursion 'HALF-SQ-MAJ '(khm_)
  0
  '(khk_ khv_)
  '(* 1/2 (+ khm_ (* khv_ khv_))))

(notation! 'HALF-SQ-MAJ 'kind 'functoid 'arity 2 'english "the $2-th term of the real iteration q -> (m + q^2)/2 from 0 at m = $1"
           'tex "\\zeta_{$2}({$1})")
