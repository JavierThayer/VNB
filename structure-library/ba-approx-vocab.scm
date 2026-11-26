;;; kv-ai-vocab.scm -- THE SUM u_0* u_0 + ... + u_(n-1)* u_(n-1) in an involutive algebra (F. J. Thayer, "Banach
;;; Algebras and Applications", ch. 1 s. 6, eq. (19): d_lambda).  Agent BA-1125-B, wave 2026-11-25.  No proof.
;;; Destination: structure-library/ba-approx-vocab.scm, after ba-vocab.  Library: operator-algebras.
(def-by-nn-recursion 'STAR-SQ-SUM '(kgb_ kgu_)
  '(VZERO kgb_)
  '(kgk_ kgv_)
  '((VADD kgb_) kgv_ ((VMUL kgb_) ((VSTAR kgb_) (kgu_ kgk_)) (kgu_ kgk_))))

(notation! 'STAR-SQ-SUM 'kind 'functoid 'arity 3 'english "the sum of $2(k)* $2(k) over k below $3 in $1"
           'tex "\\sum_{k < $3} {$2}_k^* {$2}_k")
