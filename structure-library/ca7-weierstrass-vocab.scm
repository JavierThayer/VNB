;;; ca7-weierstrass-vocab.scm -- complex-analysis chapter 7: the fundamental parallelogram, the Weierstrass
;;; p-function, its derivative, and the lattice sums.  DEFINITIONS ONLY.  Library: complex-analysis.
;;;
;;;   LATTICE-PARALLELOGRAM(e1, e2, a)  P_Omega of (195): {a + s e1 + t e2 : s, t real, 0 <= s, t < 1}.  The existential
;;;       form is the set that the lattice theorems of ca8-elliptic-general write out, and there is no functoid for the
;;;       coordinates of a point in a general basis.  The boundary convention is that of THETA-PARALLELOGRAM, which states
;;;       the same condition on coordinates; theta-parallelogram-is-lattice-parallelogram: the two sets agree for the
;;;       basis of a theta lattice.
;;;   WEIERSTRASS-P-FN(e1, e2)  the p-function (190) of the lattice [e1, e2], a function on C \ [e1, e2]: the sum of
;;;       1/(z - w)^2 - 1/w^2 (1/z^2 for w = 0) over the lattice points w, in the order LATTICE-ENUM.  The series
;;;       converges absolutely (weierstrass-p-series), and every order of summation gives this value (lattice-sums-any-order).
;;;   WEIERSTRASS-P-FN-DERIV(e1, e2)  the derivative p' on C \ [e1, e2].
;;;   LATTICE-SUM(e1, e2, l)  s_l(Omega) of (213): the sum of w^-l over the lattice points w /= 0, in the order
;;;       LATTICE-ENUM.  For l >= 3 it converges absolutely (lattice-sum-abs-converges), in every order to this value
;;;       (lattice-sums-any-order).
;;; That e1, e2 are linearly independent over R is a hypothesis of the theorems (IS-LATTICE-BASIS), not a part of these
;;; definitions.  The laws are proven in theorem-library/ca7-elliptic-roots, ca7-weierstrass-p, ca7-weierstrass-p-values.
;;; Binders: wsz_ wsk_, lpa_ lpz_ lps_ lpt_, lsl_ lske_, wpe1_ wpe2_, lse1_ lse2_.  None folds onto a class name.
;;; Load window: after ca57b-vocab (LATTICE, LATTICE-ENUM), cc-power-series (CC-SERIES-LIMIT), DERIV-ON.

(def-functoid 'LATTICE-PARALLELOGRAM '(wpe1_ wpe2_ lpa_)
  '(SEP lpz_ CC (FORSOME lps_ (AND (IN lps_ RR) (AND (<= 0 lps_) (AND (< lps_ 1)
     (FORSOME lpt_ (AND (IN lpt_ RR) (AND (<= 0 lpt_) (AND (< lpt_ 1)
       (= lpz_ (+ lpa_ (+ (* lps_ wpe1_) (* lpt_ wpe2_))))))))))))))
(notation! 'LATTICE-PARALLELOGRAM 'kind 'functoid 'arity 3
           'english "the fundamental parallelogram of the lattice [$1, $2] based at $3")
(notation! 'LATTICE-PARALLELOGRAM 'tex "P_{[{$1}, {$2}]}({$3})")

(def-functoid 'WEIERSTRASS-P-FN '(wpe1_ wpe2_)
  '(VNB-LAMBDA wsz_ (DIFFERENCE CC (LATTICE wpe1_ wpe2_))
     (CC-SERIES-LIMIT (VNB-LAMBDA wsk_ NN
       (- (* (recip (- wsz_ ((LATTICE-ENUM wpe1_ wpe2_) wsk_))) (recip (- wsz_ ((LATTICE-ENUM wpe1_ wpe2_) wsk_))))
          (IF (= wsk_ 0) 0 (* (recip ((LATTICE-ENUM wpe1_ wpe2_) wsk_)) (recip ((LATTICE-ENUM wpe1_ wpe2_) wsk_)))))))))
(notation! 'WEIERSTRASS-P-FN 'kind 'functoid 'arity 2 'english "the Weierstrass p-function of the lattice [$1, $2]")
(notation! 'WEIERSTRASS-P-FN 'tex "\\wp_{[{$1}, {$2}]}")

(def-functoid 'WEIERSTRASS-P-FN-DERIV '(wpe1_ wpe2_)
  '(VNB-LAMBDA wsz_ (DIFFERENCE CC (LATTICE wpe1_ wpe2_))
     (DERIV-ON CC-NORMED-FIELD (DIFFERENCE CC (LATTICE wpe1_ wpe2_)) (WEIERSTRASS-P-FN wpe1_ wpe2_) wsz_)))
(notation! 'WEIERSTRASS-P-FN-DERIV 'kind 'functoid 'arity 2
           'english "the derivative of the Weierstrass p-function of the lattice [$1, $2]")
(notation! 'WEIERSTRASS-P-FN-DERIV 'tex "\\wp'_{[{$1}, {$2}]}")

(def-functoid 'LATTICE-SUM '(lse1_ lse2_ lsl_)
  '(CC-SERIES-LIMIT (VNB-LAMBDA lske_ NN (IF (= lske_ 0) 0 (power (recip ((LATTICE-ENUM lse1_ lse2_) lske_)) lsl_)))))
(notation! 'LATTICE-SUM 'kind 'functoid 'arity 3
           'english "the sum of w^-$3 over the points w /= 0 of the lattice [$1, $2]")
(notation! 'LATTICE-SUM 'tex "s_{{$3}}([{$1}, {$2}])")
