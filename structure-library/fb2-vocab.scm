;;; fb2-vocab.scm -- THE SMOOTH STEP ON THE LINE.  DEFINITIONS ONLY.
;;; Agent FT-BUMP2, wave FT3 (2026-12-06), plan row 7 (the open half of FT-BUMP).
;;; New definitions, the user's to confirm.  DESTINATION: structure-library/fb2-vocab.scm.  Library: analysis.
;;; Load window: after structure-library/fbu-vocab (FT-BUMP: FLAT-EXP); before theorem-library/fb2-line.
;;;
;;;   SMOOTH-STEP(a)   the function t |-> E(t) / (E(t) + E(a - t)) on RR, E = FLAT-EXP(0) (E(t) = exp(-1/t) for
;;;                    t > 0, 0 for t <= 0), written with RECIP-STAR (the total reciprocal of the tree).  For
;;;                    a > 0 it is C^infinity, 0 on (-inf, 0], 1 on [a, inf), with values in [0, 1]
;;;                    (theorem-library/fb2-line.scm).
;;;
;;;   RN-PLATEAU(n, u, c, q)  the function y |-> SMOOTH-STEP(d)(RN-BUMP(n, u, c, 2q)(y)) on u (u a subset of R^n),
;;;                    d = E(3 q^2)^n: for q > 0 it is smooth on u (u open), with values in [0, 1], equal to 1 on
;;;                    the open ball B(c, q) and 0 wherever the bump of radius 2q vanishes (outside the closed
;;;                    ball of radius 2q); FT-BUMP's rn-bump-lower is what makes d the right threshold.
;;;
;;; BINDERS: every bound name starts with `fb2' and ends with `_', used by no other body in the tree.

(def-functoid 'SMOOTH-STEP '(a)
  '(VNB-LAMBDA fb2t_ RR
     (* ((FLAT-EXP 0) fb2t_) (RECIP-STAR (+ ((FLAT-EXP 0) fb2t_) ((FLAT-EXP 0) (- a fb2t_)))))))
(notation! 'SMOOTH-STEP 'kind 'functoid 'arity 1
           'english "the smooth step t |-> E(t) / (E(t) + E($1 - t)), E(t) = exp(-1/t) (0 for t <= 0)")

(def-functoid 'RN-PLATEAU '(n u c q)
  '(VNB-LAMBDA fb2y_ u
     ((SMOOTH-STEP (POWER ((FLAT-EXP 0) (* 3 (* q q))) n)) ((RN-BUMP n u c (* 2 q)) fb2y_))))
(notation! 'RN-PLATEAU 'kind 'functoid 'arity 4
           'english "the plateau on $2 in R^$1 with centre $3, equal to 1 on the ball of radius $4")
