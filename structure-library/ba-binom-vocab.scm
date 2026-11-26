;;; kv-binom-vocab.scm -- THE BINOMIAL COEFFICIENT binom(alpha, k) for a real alpha (F. J. Thayer, "Banach
;;; Algebras and Applications", ch. 1 s. 4, eq. (10)-(14)).  Agent BA-1125-B, wave 2026-11-25.  No proof here.
;;; Destination: structure-library/ba-binom-vocab.scm (any point after number-systems; before kv-h).
;;; Library: analysis.
;;;
;;;   BINOM-RR(alpha, 0) = 1,  BINOM-RR(alpha, k + 1) = BINOM-RR(alpha, k) (alpha - k) / (k + 1),
;;;
;;; so BINOM-RR(1/2, k) = (3/2 - 1)(3/2 - 2) ... (3/2 - k) / k!, the coefficient of the notes' series (11).
;;; The step is written with unary minus and recip so that crs reads it after the recip is named.
(def-by-nn-recursion 'BINOM-RR '(kbal_)
  1
  '(kbk_ kbv_)
  '(* kbv_ (* (+ kbal_ (- kbk_)) (recip (+ kbk_ 1)))))

(notation! 'BINOM-RR 'kind 'functoid 'arity 2 'english "the binomial coefficient $1 over $2"
           'tex "\\binom{$1}{$2}")
