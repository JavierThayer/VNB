;;; mmp-doubling-vocab.scm -- a volume growth function doubling below r0 (construction-of-measures.pdf ch. 7 s.4,
;;; the guard under which Cor 7.69, Cor 7.70 and the "only if" of Thm 7.71 hold).
;;; DEFINITIONS ONLY.  Bundle MC7-I2 (wave M67, 2026-12-08).  Helper prefix mmp-.
;;; Destination: structure-library/mmp-doubling-vocab.scm.  Library: measure.
;;; Load window: after structure-library/compression-profile-vocab.scm (MC7-B's mmb-vocab: IS-VOLUME-GROWTH) and
;;; the extended reals (etimes); before theorem-library/mmp-doubling-converse.scm.
;;;
;;;   IS-DOUBLING-BELOW(f, r0, dd)   dd is a positive real and f(t + t) <= dd f(t) for every real t > 0 with
;;;                      t + t < r0 (the product in [0, +inf]).  The tree's IS-DOUBLING (hausdorff-vocab) is
;;;                      the global, finite-valued notion with f(0) = 0; a volume growth function may be +inf
;;;                      past r0 and need not vanish at 0, so the doubling is asked only on the range used.
;;;
;;; BINDERS: mpt_; it folds onto no class name, accessor or registered constant.

(def-predicate 'IS-DOUBLING-BELOW '(f r0 dd)
  '(AND (POS-RR dd)
        (FORALL mpt_ (IMPLIES (POS-RR mpt_) (IMPLIES (< (+ mpt_ mpt_) r0)
          (<= (f (+ mpt_ mpt_)) (etimes dd (f mpt_))))))))
(notation! 'IS-DOUBLING-BELOW 'kind 'predicate 'arity 3
           'english "$1 is doubling below $2 with constant $3: $1(2t) <= $3 $1(t) for 0 < 2t < $2")
