;;; factorial.scm -- FACTORIAL, with the existence theorem that its definition needs
;;; (factorial-exists, theorem-library/factorial-exists.scm).  Moved whole from
;;; structure-library/injection.scm.
;;;
;;; -----------------------------------------------------------------------
;;; FACTORIAL via its defining recurrence:  0! = 1,  (k+1)! = (k+1) * k!.
;;;
;;; Defined as a constant with characterizing axioms (def-constant), NOT a
;;; def-functoid: the definition is recursive, so an unfolding functoid
;;; would not terminate.  That such a function exists is factorial-exists.
;;; 1 is written (succ 0) to match the succ-based NN model of the card
;;; lemmas (card-singleton etc.).
(definition-witness! 'FACTORIAL 'factorial-exists)
(def-constant 'FACTORIAL
  '(factorial-zero (= (FACTORIAL 0) (succ 0)))
  '(factorial-succ (FORALL k (IMPLIES (IN k NN)
                     (= (FACTORIAL (succ k))
                        (* (succ k) (FACTORIAL k)))))))
