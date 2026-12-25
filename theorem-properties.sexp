;;; theorem-properties.sexp -- hand-kept PROPERTIES of theorem names (USER 12-11).
;;;
;;; DATA ONLY.  Nothing reads this file yet: no loader exists, and no gate checks it.
;;;
;;; Entries are written by hand, by the user or by Claude.  Claude's entries carry (by claude).
;;; Editing this file re-proves nothing: it is in no certificate key.
;;;
;;; One entry per theorem name:
;;;   (theorem NAME
;;;     (type STRING)                   ; one of "theorem" "proposition" "lemma" "corollary" "observation"
;;;     (alternate-names STRING ...)    ; what the result is called
;;;     (lookup-keys STRING ...)        ; what a search for it would use
;;;     [(by claude)])                  ; present only on entries Claude wrote
;;;
;;; Example (not an entry):
;;;   (theorem weierstrass-factorization
;;;     (type "theorem")
;;;     (alternate-names "Weierstrass Factorization Theorem" "Weierstrass product theorem")
;;;     (lookup-keys "entire function" "infinite product" "zeros"))
;;;
;;; Planned checks, once a loader exists:
;;;   - a NAME that is not an installed theorem warns (stale);
;;;   - a type outside the list is an error;
;;;   - an unknown field warns.
;;;   - scratchpad/rename-sym.py must also rewrite this file.

;;; ===== compact-groups =====
;; (by claude)
(theorem isometry-group-compact-metric-group
  (type "proposition")
  (alternate-names "Compact groups 1.5")
  (lookup-keys "isometry group" "compact metric space" "pointwise convergence" "compact")
  (by claude))

;; (by claude)
(theorem isometry-group-is-top-group
  (type "proposition")
  (alternate-names "Compact groups 1.6")
  (lookup-keys "isometry group" "topological group" "sup metric")
  (by claude))

;; (by claude)
(theorem haar-measure-exists
  (type "theorem")
  (alternate-names "Haar's theorem" "Existence of Haar measure" "Compact groups 1.9")
  (lookup-keys "haar measure" "compact group" "invariant measure" "probability measure" "existence")
  (by claude))

;; (by claude)
(theorem haar-measure-unique
  (type "theorem")
  (alternate-names "Haar's theorem" "Uniqueness of Haar measure" "Compact groups 1.9")
  (lookup-keys "haar measure" "compact group" "invariant measure" "uniqueness")
  (by claude))

;; (by claude)
(theorem haar-measure-right-inv
  (type "corollary")
  (alternate-names "Compact groups 1.10")
  (lookup-keys "haar measure" "right invariant" "compact group" "unimodular")
  (by claude))

;; CHECK: Kakutani fixed point theorem (equicontinuous/affine-group form), not the set-valued Kakutani theorem; keep or drop
;; (by claude)
(theorem affine-isometry-fixed-point
  (type "theorem")
  (alternate-names "Kakutani fixed point theorem" "Compact groups 1.11")
  (lookup-keys "fixed point" "compact convex set" "isometry group" "banach space")
  (by claude))

;; (by claude)
(theorem conv-hull-totally-bounded
  (type "lemma")
  (alternate-names "Compact groups 1.12")
  (lookup-keys "convex hull" "totally bounded" "normed space")
  (by claude))

;; (by claude)
(theorem extreme-points-of-hull-in-set
  (type "lemma")
  (alternate-names "Milman's converse of the Krein-Milman theorem" "Compact groups 1.13")
  (lookup-keys "extreme point" "compact convex set" "closed convex hull")
  (by claude))

;; (by claude)
(theorem milman-extreme-points-in-closed-set
  (type "lemma")
  (alternate-names "Milman's converse of the Krein-Milman theorem" "Compact groups 1.13")
  (lookup-keys "extreme point" "compact convex set" "closed convex hull" "closed set")
  (by claude))

;; (by claude)
(theorem left-regular-is-urep
  (type "observation")
  (alternate-names "left regular representation" "Compact groups 2.3")
  (lookup-keys "left regular representation" "unitary representation" "strongly continuous" "l2 haar")
  (by claude))

;; (by claude)
(theorem peter-weyl-hilbert-sum-family
  (type "theorem")
  (alternate-names "Peter-Weyl theorem" "Compact groups 2.7")
  (lookup-keys "hilbert sum" "irreducible representation" "left regular representation" "l2 haar" "finite dimensional")
  (by claude))

;; (by claude)
(theorem peter-weyl-hilbert-sum-irreducible
  (type "theorem")
  (alternate-names "Peter-Weyl theorem" "Compact groups 2.7")
  (lookup-keys "hilbert sum" "irreducible representation" "left regular representation" "l2 haar" "finite dimensional")
  (by claude))

;; (by claude)
(theorem conv-op-d-compact
  (type "theorem")
  (alternate-names "Compact groups 2.7")
  (lookup-keys "convolution operator" "compact operator" "left regular representation" "l2 haar")
  (by claude))

;; (by claude)
(theorem conv-op-d-eigenspace-invariant
  (type "theorem")
  (alternate-names "Compact groups 2.7")
  (lookup-keys "convolution operator" "eigenspace" "invariant subspace" "finite dimensional")
  (by claude))

;; (by claude)
(theorem compact-group-reps-separate-points
  (type "corollary")
  (alternate-names "Compact groups 2.8")
  (lookup-keys "finite dimensional representation" "unitary representation" "separate points" "compact group")
  (by claude))

;; (by claude)
(theorem urep-irreducible-fd
  (type "proposition")
  (alternate-names "Compact groups 3.1")
  (lookup-keys "irreducible representation" "finite dimensional" "compact group")
  (by claude))

;; (by claude)
(theorem urep-perp-invariant
  (type "proposition")
  (alternate-names "Compact groups 3.3")
  (lookup-keys "unitary representation" "invariant subspace" "orthogonal complement")
  (by claude))

;; (by claude)
(theorem urep-hilbert-sum-irreducible
  (type "proposition")
  (alternate-names "Compact groups 3.4")
  (lookup-keys "unitary representation" "hilbert sum" "irreducible representation" "complete reducibility")
  (by claude))

;; (by claude)
(theorem urep-avg-projection
  (type "lemma")
  (alternate-names "Compact groups 3.9")
  (lookup-keys "unitary representation" "fixed vectors" "orthogonal projection" "averaging")
  (by claude))

;; (by claude)
(theorem urep-char-integral-dim
  (type "proposition")
  (alternate-names "Compact groups 3.10")
  (lookup-keys "character" "haar integral" "fixed vectors" "dimension")
  (by claude))

;; (by claude)
(theorem urep-hsprod-fixed-iff-intertwiner
  (type "proposition")
  (alternate-names "Compact groups 3.12")
  (lookup-keys "intertwiner" "fixed vectors" "tensor product representation" "hilbert-schmidt")
  (by claude))

;; (by claude)
(theorem urep-char-orthogonal
  (type "theorem")
  (alternate-names "Orthogonality of irreducible characters" "Compact groups 3.14")
  (lookup-keys "character" "irreducible representation" "inequivalent" "haar integral" "orthogonality")
  (by claude))

;; (by claude)
(theorem urep-char-norm-one
  (type "theorem")
  (alternate-names "Orthogonality of irreducible characters" "Compact groups 3.14")
  (lookup-keys "character" "irreducible representation" "haar integral" "norm one")
  (by claude))

;; (by claude)
(theorem urep-char-orthonormal-equivalent
  (type "theorem")
  (alternate-names "Orthogonality of irreducible characters" "Compact groups 3.14")
  (lookup-keys "character" "irreducible representation" "equivalence" "haar integral")
  (by claude))

;; (by claude)
(theorem urep-coeff-orthogonal
  (type "theorem")
  (alternate-names "Schur orthogonality relations")
  (lookup-keys "matrix coefficient" "irreducible representation" "inequivalent" "haar integral" "orthogonality")
  (by claude))

;; (by claude)
(theorem urep-coeff-orthogonality
  (type "theorem")
  (alternate-names "Schur orthogonality relations")
  (lookup-keys "matrix coefficient" "irreducible representation" "haar integral" "dimension" "orthogonality")
  (by claude))

;; (by claude)
(theorem urep-schur-zero-or-invertible-cpt
  (type "lemma")
  (alternate-names "Schur's lemma" "Compact groups 3.15")
  (lookup-keys "irreducible representation" "intertwining operator" "invertible" "compact group")
  (by claude))

;; (by claude)
(theorem urep-schur-scalar-cpt
  (type "lemma")
  (alternate-names "Schur's lemma" "Compact groups 3.15")
  (lookup-keys "irreducible representation" "intertwining operator" "scalar operator" "compact group")
  (by claude))

;; (by claude)
(theorem urep-schur-zero-or-invertible
  (type "lemma")
  (alternate-names "Schur's lemma" "Compact groups 3.15")
  (lookup-keys "irreducible representation" "intertwining operator" "invertible")
  (by claude))

;; (by claude)
(theorem urep-schur-scalar
  (type "lemma")
  (alternate-names "Schur's lemma" "Compact groups 3.15")
  (lookup-keys "irreducible representation" "intertwining operator" "scalar operator")
  (by claude))

;; (by claude)
(theorem urep-char-determines
  (type "corollary")
  (alternate-names "Compact groups 3.16")
  (lookup-keys "character" "irreducible representation" "equivalence")
  (by claude))

;; (by claude)
(theorem urep-equivalent-same-character
  (type "corollary")
  (alternate-names "Compact groups 3.16")
  (lookup-keys "character" "irreducible representation" "equivalence")
  (by claude))

;; (by claude)
(theorem urep-equivalent-unitarily-cpt
  (type "corollary")
  (alternate-names "Compact groups 3.17")
  (lookup-keys "irreducible representation" "unitary equivalence" "algebraic equivalence" "compact group")
  (by claude))

;; (by claude)
(theorem urep-equivalent-unitarily
  (type "corollary")
  (alternate-names "Compact groups 3.17")
  (lookup-keys "irreducible representation" "unitary equivalence" "algebraic equivalence")
  (by claude))

;; (by claude)
(theorem top-group-component-normal-subgroup
  (type "lemma")
  (alternate-names "Compact groups 5.7")
  (lookup-keys "topological group" "connected component" "identity component" "normal subgroup")
  (by claude))

;; (by claude)
(theorem top-group-component-closed-normal-subgroup
  (type "lemma")
  (alternate-names "Compact groups 5.7")
  (lookup-keys "topological group" "connected component" "identity component" "closed normal subgroup")
  (by claude))

;; (by claude)
(theorem top-group-compact-finitely-many-cosets
  (type "lemma")
  (alternate-names "Compact groups 5.33")
  (lookup-keys "compact group" "open subgroup" "finite index" "cosets")
  (by claude))

;; (by claude)
(theorem one-parameter-group-of-strict-segment
  (type "proposition")
  (alternate-names "Compact groups 5.36")
  (lookup-keys "one-parameter group" "hausdorff topological group" "extension" "local homomorphism")
  (by claude))

;; (by claude)
(theorem one-parameter-group-extension-unique
  (type "proposition")
  (alternate-names "Compact groups 5.36")
  (lookup-keys "one-parameter group" "compact group" "extension" "uniqueness")
  (by claude))

;; (by claude)
(theorem sa-perp-invariant
  (type "proposition")
  (alternate-names "Compact groups 2.5")
  (lookup-keys "orthocomplement" "invariant subspace" "self-adjoint operator" "closed subspace")
  (by claude))

;; CHECK: labelled on sa-eigen-expansion (eigenbasis and expansion T x = sum lm_i <x|e_i> e_i); sa-eigen-onb, sa-norm-eigenvalue and the finiteness results are the row's other names and carry no entry
;; (by claude)
(theorem sa-eigen-expansion
  (type "theorem")
  (alternate-names "Spectral theorem for compact self-adjoint operators" "Compact groups 2.6")
  (lookup-keys "compact operator" "self-adjoint operator" "eigenvector" "orthonormal basis" "spectral")
  (by claude))

;;; ===== fourier-integrals =====
;; (by claude)
(theorem hilbert-closest-point
  (type "proposition")
  (alternate-names "Fourier integrals 1.11")
  (lookup-keys "hilbert space" "closed convex set" "closest point" "minimiser")
  (by claude))

;; (by claude)
(theorem hilbert-convex-closest-point-unique
  (type "proposition")
  (alternate-names "Fourier integrals 1.11")
  (lookup-keys "hilbert space" "closed convex set" "closest point" "uniqueness")
  (by claude))

;; (by claude)
(theorem ep-norm-esum-minkowski
  (type "lemma")
  (alternate-names "Minkowski's inequality" "Fourier integrals 1.8")
  (lookup-keys "triangle inequality" "countable sum" "l^p norm" "non-negative measurable functions")
  (by claude))

;; (by claude)
(theorem hilbert-projection-point
  (type "theorem")
  (alternate-names "Orthogonal projection theorem" "Projection theorem" "Fourier integrals 1.12")
  (lookup-keys "hilbert space" "closed subspace" "orthogonal projection" "orthogonal complement")
  (by claude))

;; (by claude)
(theorem projection-op-iff-proj-op-of-closed-subspace
  (type "proposition")
  (alternate-names "Fourier integrals 1.21")
  (lookup-keys "orthogonal projection" "self-adjoint idempotent" "closed subspace")
  (by claude))

;; (by claude)
(theorem real-symmetric-idempotent-is-projection
  (type "proposition")
  (alternate-names "Fourier integrals 1.21")
  (lookup-keys "orthogonal projection" "symmetric idempotent" "real inner product space")
  (by claude))

;; (by claude)
(theorem orthogonal-projection-exists
  (type "theorem")
  (alternate-names "Orthogonal projection theorem" "Fourier integrals 1.12")
  (lookup-keys "orthogonal projection" "closed subspace" "existence")
  (by claude))

;; (by claude)
(theorem riesz-representation-exists-unique
  (type "theorem")
  (alternate-names "Riesz representation theorem" "Riesz-Frechet theorem" "Fourier integrals 1.15")
  (lookup-keys "hilbert space" "continuous linear functional" "inner product" "representing vector")
  (by claude))

;; (by claude)
(theorem riesz-conjugate-representation
  (type "theorem")
  (alternate-names "Riesz representation theorem" "Fourier integrals 1.15")
  (lookup-keys "hilbert space" "conjugate linear functional" "representing vector")
  (by claude))

;; (by claude)
(theorem orthogonal-projection-idempotent
  (type "proposition")
  (alternate-names "Fourier integrals 1.21")
  (lookup-keys "orthogonal projection" "idempotent" "self-adjoint")
  (by claude))

;; CHECK: status partial in the table
;; (by claude)
(theorem rmc-outer-on-clopen
  (type "lemma")
  (alternate-names "Fourier integrals 2.29")
  (lookup-keys "method i outer measure" "clopen set" "totally disconnected")
  (by claude))

;; CHECK: status partial in the table
;; (by claude)
(theorem rmc-measure
  (type "proposition")
  (alternate-names "Fourier integrals 2.30")
  (lookup-keys "finitely additive measure" "clopen set" "extension" "outer measure")
  (by claude))

;; (by claude)
(theorem frm-ball-seminorm
  (type "proposition")
  (alternate-names "Fourier integrals 5.2")
  (lookup-keys "seminorm" "separating family" "vector space topology")
  (by claude))

;; (by claude)
(theorem sn-cont-iff-bound-cc
  (type "proposition")
  (alternate-names "Fourier integrals 5.3")
  (lookup-keys "seminorm" "continuous linear map" "bound")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem lebesgue-integral-ccint-pw-int
  (type "lemma")
  (alternate-names )
  (lookup-keys "riemann integral" "lebesgue integral" "continuous function" "interval")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem improper-int-lebesgue
  (type "lemma")
  (alternate-names )
  (lookup-keys "improper integral" "lebesgue integral" "half line" "gamma function")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem improper-limit-line
  (type "lemma")
  (alternate-names )
  (lookup-keys "improper integral" "lebesgue integral" "real line" "limit")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem lebesgue-integral-derivative-compact-support
  (type "lemma")
  (alternate-names )
  (lookup-keys "derivative" "compact support" "integral zero")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem c-integrable-pairing
  (type "lemma")
  (alternate-names )
  (lookup-keys "l2" "pairing" "integrable" "cauchy-schwarz")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name; the row bundles several integral foundations, only this one labelled
;; (by claude)
(theorem complex-change-of-variables
  (type "lemma")
  (alternate-names "change of variables formula")
  (lookup-keys "complex integral" "change of variables" "push-forward")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem leb-translation-invariant
  (type "lemma")
  (alternate-names )
  (lookup-keys "lebesgue measure" "translation invariance" "r^n")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem leb-dilation
  (type "lemma")
  (alternate-names )
  (lookup-keys "lebesgue measure" "dilation" "scaling" "r^n")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem leb-rn-fubini
  (type "lemma")
  (alternate-names "Fubini's theorem")
  (lookup-keys "fubini" "r^n" "iterated integral" "lebesgue measure")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem leb-rn-tonelli
  (type "lemma")
  (alternate-names "Tonelli's theorem")
  (lookup-keys "tonelli" "r^n" "iterated integral" "nonnegative function")
  (by claude))

;; CHECK: notes' title Leibniz rule; fp2-leibniz-mi chosen as the multi-index form, confirm
;; (by claude)
(theorem fp2-leibniz-mi
  (type "proposition")
  (alternate-names "Leibniz rule" "general Leibniz rule" "Fourier integrals 5.5")
  (lookup-keys "product rule" "multi-index" "partial derivative" "smooth function")
  (by claude))

;; CHECK: main name picked among fp3-mi-ibp, fp4-mi-ibp-rn, fp5-ibp-open; confirm which states 5.19
;; (by claude)
(theorem fp5-ibp-open
  (type "proposition")
  (alternate-names "Integration by parts" "Fourier integrals 5.19")
  (lookup-keys "integration by parts" "compact support" "open set" "partial derivative")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem translation-continuity-l1
  (type "lemma")
  (alternate-names )
  (lookup-keys "translation" "continuity" "l1")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem translation-continuity-l2
  (type "lemma")
  (alternate-names )
  (lookup-keys "translation" "continuity" "l2")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem riemann-lebesgue
  (type "lemma")
  (alternate-names "Riemann-Lebesgue lemma")
  (lookup-keys "fourier transform" "l1" "vanishing at infinity")
  (by claude))

;; (by claude)
(theorem fourier-modulation-translation
  (type "proposition")
  (alternate-names "Fourier integrals 4.18")
  (lookup-keys "fourier transform" "modulation" "translation")
  (by claude))

;; (by claude)
(theorem fourier-translation-modulation
  (type "proposition")
  (alternate-names "Fourier integrals 4.18")
  (lookup-keys "fourier transform" "translation" "modulation")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem fp2-mi-pow-bound
  (type "lemma")
  (alternate-names )
  (lookup-keys "multi-index" "monomial bound" "schwartz seminorm")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem fp3-partial-mono
  (type "lemma")
  (alternate-names )
  (lookup-keys "partial derivative" "monomial" "multi-index")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem fp4-schwarz-smooth
  (type "lemma")
  (alternate-names "Schwarz's theorem" "symmetry of second derivatives")
  (lookup-keys "mixed partials" "partial derivative" "smooth function")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem integral-measure-scale
  (type "lemma")
  (alternate-names "linear change of variables")
  (lookup-keys "lebesgue measure" "linear map" "determinant" "change of variables")
  (by claude))

;; CHECK: ref 4.2-4.3 is a prerequisite row, not a notes number; no citation given
;; (by claude)
(theorem real-symmetric-orthonormal-eigenbasis
  (type "lemma")
  (alternate-names "spectral theorem for real symmetric matrices")
  (lookup-keys "symmetric matrix" "orthogonal diagonalisation" "eigenbasis")
  (by claude))

;; (by claude)
(theorem convolve-kernel-l1
  (type "proposition")
  (alternate-names "Fourier integrals 4.23")
  (lookup-keys "convolution" "l1" "norm bound")
  (by claude))

;; (by claude)
(theorem fdi-dominated-rdiff-integral
  (type "theorem")
  (alternate-names "differentiation under the integral sign" "Fourier integrals 4.2")
  (lookup-keys "parameter integral" "right derivative" "dominated")
  (by claude))

;; (by claude)
(theorem fdi-dir-diff-under-integral
  (type "proposition")
  (alternate-names "differentiation under the integral sign" "Fourier integrals 4.3")
  (lookup-keys "parameter integral" "directional derivative" "dominated")
  (by claude))

;; (by claude)
(theorem fan-parameter-integral-holomorphic
  (type "proposition")
  (alternate-names "Fourier integrals 4.4")
  (lookup-keys "parameter integral" "holomorphic" "complex parameter")
  (by claude))

;; CHECK: row 4.5(holomorphy) is the holomorphy step of 4.5
;; (by claude)
(theorem fjm-gauss-holomorphic
  (type "lemma")
  (alternate-names "Fourier integrals 4.5")
  (lookup-keys "gaussian integral" "holomorphic" "complex parameter")
  (by claude))

;; CHECK: main name picked among gauss-fi45-cc-sqrt and fg2-gauss-fi45; confirm
;; (by claude)
(theorem gauss-fi45-cc-sqrt
  (type "proposition")
  (alternate-names "Gaussian integral" "Fourier integrals 4.5")
  (lookup-keys "gaussian integral" "complex parameter" "square root branch")
  (by claude))

;; (by claude)
(theorem cmg-fi-prop-4-12-hplus
  (type "proposition")
  (alternate-names "Fourier integrals 4.12")
  (lookup-keys "matrix gaussian" "gaussian integral" "determinant" "h+")
  (by claude))

;; (by claude)
(theorem fourier-translate-matrix-gaussian
  (type "corollary")
  (alternate-names "Fourier integrals 4.13")
  (lookup-keys "fourier transform" "matrix gaussian" "translation")
  (by claude))

;; (by claude)
(theorem cmg-remark-4-14
  (type "observation")
  (alternate-names "Fourier integrals 4.14")
  (lookup-keys "matrix gaussian" "complex eta" "fourier transform")
  (by claude))

;; CHECK: status partial; row 4.18(152)
;; (by claude)
(theorem translate-matrix-gaussian
  (type "proposition")
  (alternate-names "Fourier integrals 4.18")
  (lookup-keys "fourier transform" "gaussian kernel" "translation")
  (by claude))

;; (by claude)
(theorem pb11-fi-4-18-152
  (type "proposition")
  (alternate-names "Fourier integrals 4.18")
  (lookup-keys "fourier transform" "translated gaussian" "complex symmetric matrix")
  (by claude))

;; (by claude)
(theorem pb11-fi-prop-4-21-a
  (type "proposition")
  (alternate-names "Fourier integrals 4.21")
  (lookup-keys "fourier transform" "modulation" "translation" "gaussian kernel")
  (by claude))

;; (by claude)
(theorem pb11-fi-prop-4-21-b
  (type "proposition")
  (alternate-names "Fourier integrals 4.21")
  (lookup-keys "fourier transform" "modulation" "translation" "gaussian kernel")
  (by claude))

;; (by claude)
(theorem pb11-mgauss-lp-norm-real-eta
  (type "proposition")
  (alternate-names "Fourier integrals 4.15")
  (lookup-keys "l^p norm" "gaussian kernel" "modulation" "translation")
  (by claude))

;; (by claude)
(theorem pb11-mgauss-lp-norm
  (type "corollary")
  (alternate-names "Fourier integrals 4.20")
  (lookup-keys "l^p norm" "gaussian kernel" "complex translation")
  (by claude))

;; (by claude)
(theorem pb11-fi-cor-4-19
  (type "corollary")
  (alternate-names "Fourier integrals 4.19")
  (lookup-keys "fourier transform" "gaussian kernel" "complex symmetric matrix")
  (by claude))

;; (by claude)
(theorem pb11-fi-4-12-inverse
  (type "proposition")
  (alternate-names "Gaussian integral" "Fourier integrals 4.12" "Operadores Exercise 7.4")
  (lookup-keys "gaussian integral" "complex symmetric matrix" "determinant")
  (by claude))

;; (by claude)
(theorem pb11-sqrt-det-h-square
  (type "observation")
  (alternate-names "Operadores Exercise 7.4")
  (lookup-keys "square root of the determinant" "complex symmetric matrix" "branch")
  (by claude))

;; (by claude)
(theorem pb11-hplus-inverse
  (type "lemma")
  (alternate-names )
  (lookup-keys "inverse matrix" "complex symmetric matrix" "positive definite real part")
  (by claude))

;; (by claude)
(theorem pb11-fourier-symmetric-dilation
  (type "proposition")
  (alternate-names "Operadores 7.12")
  (lookup-keys "fourier transform" "dilation" "symmetric matrix")
  (by claude))

;; (by claude)
(theorem pb11-fourier-gl-dilation
  (type "proposition")
  (alternate-names "Operadores 7.12")
  (lookup-keys "fourier transform" "linear change of variable" "invertible matrix")
  (by claude))

;; (by claude)
(theorem pb11-weighted-plancherel
  (type "lemma")
  (alternate-names "Operadores 7.19")
  (lookup-keys "plancherel" "weighted l^2 norm" "derivatives" "schwartz space")
  (by claude))

;; (by claude)
(theorem fourier-gaussian-kernel
  (type "corollary")
  (alternate-names "Fourier integrals 4.19")
  (lookup-keys "fourier transform" "gaussian kernel" "matrix gaussian")
  (by claude))

;; (by claude)
(theorem cmg-fi-prop-4-21-a
  (type "proposition")
  (alternate-names "Fourier integrals 4.21")
  (lookup-keys "fourier transform" "gaussian kernel" "modulation" "translation")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem complex-integral-conjugate
  (type "lemma")
  (alternate-names )
  (lookup-keys "complex integral" "conjugation")
  (by claude))

;; CHECK: status partial; ref 4.15-4.20 is a range, citation kept as given
;; (by claude)
(theorem fex-mgauss-lp
  (type "proposition")
  (alternate-names "Fourier integrals 4.15-4.20")
  (lookup-keys "gaussian" "lp norm" "modulation" "translation")
  (by claude))

;; (by claude)
(theorem schwartz-space-is-module
  (type "proposition")
  (alternate-names "Fourier integrals 5.6")
  (lookup-keys "schwartz space" "vector space")
  (by claude))

;; (by claude)
(theorem schwartz-seminorm-is-seminorm
  (type "proposition")
  (alternate-names "Fourier integrals 5.6")
  (lookup-keys "schwartz space" "seminorm")
  (by claude))

;; (by claude)
(theorem schwartz-of-qnorms-finite
  (type "observation")
  (alternate-names "Fourier integrals 5.8")
  (lookup-keys "schwartz space" "rapid decrease" "seminorm family")
  (by claude))

;; (by claude)
(theorem schwartz-in-l1
  (type "proposition")
  (alternate-names "Fourier integrals 5.9")
  (lookup-keys "schwartz space" "l1" "continuous inclusion")
  (by claude))

;; (by claude)
(theorem schwartz-in-l2
  (type "proposition")
  (alternate-names "Fourier integrals 5.9")
  (lookup-keys "schwartz space" "l2" "continuous inclusion")
  (by claude))

;; CHECK: ref 5.2(...) shares the number 5.2 with the seminorm-topology row; citation number may be wrong
;; (by claude)
(theorem test-fns-in-schwartz
  (type "lemma")
  (alternate-names "Fourier integrals 5.2")
  (lookup-keys "test function" "compact support" "schwartz space")
  (by claude))

;; CHECK: ref 5.2(...) shares the number 5.2 with the seminorm-topology row; citation number may be wrong
;; (by claude)
(theorem schwartz-mul
  (type "proposition")
  (alternate-names "Fourier integrals 5.2")
  (lookup-keys "schwartz space" "product" "algebra")
  (by claude))

;; CHECK: ref 5.2(...) shares the number 5.2 with the seminorm-topology row; citation number may be wrong
;; (by claude)
(theorem schwartz-mul-test-fn
  (type "proposition")
  (alternate-names "Fourier integrals 5.2")
  (lookup-keys "schwartz space" "test function" "product")
  (by claude))

;; (by claude)
(theorem schwartz-mul-mi-pow
  (type "proposition")
  (alternate-names "Fourier integrals 5.10")
  (lookup-keys "schwartz space" "polynomial multiplication" "multi-index")
  (by claude))

;; (by claude)
(theorem schwartz-mi-deriv
  (type "proposition")
  (alternate-names "Fourier integrals 5.10")
  (lookup-keys "schwartz space" "derivative" "multi-index")
  (by claude))

;; CHECK: ref 5.2(...) shares the number 5.2 with the seminorm-topology row; citation number may be wrong
;; (by claude)
(theorem gauss-phi-in-schwartz
  (type "proposition")
  (alternate-names "Fourier integrals 5.2")
  (lookup-keys "gaussian" "schwartz space")
  (by claude))

;; CHECK: ref 5.2(...) shares the number 5.2 with the seminorm-topology row; citation number may be wrong
;; (by claude)
(theorem schwartz-is-frechet
  (type "proposition")
  (alternate-names "Fourier integrals 5.2")
  (lookup-keys "schwartz space" "frechet space" "complete" "metrizable")
  (by claude))

;; (by claude)
(theorem fourier-of-partial
  (type "proposition")
  (alternate-names "Fourier integrals 5.10")
  (lookup-keys "fourier transform" "partial derivative" "schwartz space")
  (by claude))

;; CHECK: main name picked among fourier-has-partial and fourier-partial-d; confirm
;; (by claude)
(theorem fourier-partial-d
  (type "proposition")
  (alternate-names "Fourier integrals 5.10")
  (lookup-keys "fourier transform" "coordinate multiplication" "partial derivative")
  (by claude))

;; CHECK: main name picked among the sc3-fourier-*-ind lemmas; confirm
;; (by claude)
(theorem sc3-fourier-mi-deriv-ind
  (type "proposition")
  (alternate-names "Fourier integrals 5.10")
  (lookup-keys "fourier transform" "multi-index" "schwartz space")
  (by claude))

;; (by claude)
(theorem fourier-maps-schwartz
  (type "proposition")
  (alternate-names "Fourier integrals 5.11")
  (lookup-keys "fourier transform" "schwartz space")
  (by claude))

;; (by claude)
(theorem fourier-inv-maps-schwartz
  (type "proposition")
  (alternate-names "Fourier integrals 5.11")
  (lookup-keys "inverse fourier transform" "schwartz space")
  (by claude))

;; (by claude)
(theorem fourier-schwartz-onto
  (type "proposition")
  (alternate-names "Fourier integrals 5.11")
  (lookup-keys "fourier transform" "schwartz space" "surjective" "bijection")
  (by claude))

;; (by claude)
(theorem fourier-transforms-continuous-on-schwartz
  (type "proposition")
  (alternate-names "Fourier integrals 5.11")
  (lookup-keys "fourier transform" "schwartz space" "continuous operator")
  (by claude))

;; (by claude)
(theorem schwartz-fourier-inversion
  (type "proposition")
  (alternate-names "Fourier inversion theorem" "Fourier integrals 5.12")
  (lookup-keys "fourier inversion" "schwartz space" "gaussian approximate identity")
  (by claude))

;; (by claude)
(theorem fpl-inversion-at-continuity
  (type "proposition")
  (alternate-names "Fourier inversion theorem" "Fourier integrals 5.12")
  (lookup-keys "fourier inversion" "integrable" "point of continuity")
  (by claude))

;; CHECK: row 4.18(proof) names two step lemmas, both labelled; cited as 4.18 like the existing entries of Prop 4.18
;; (by claude)
(theorem fourier-modulation
  (type "lemma")
  (alternate-names "Fourier integrals 4.18")
  (lookup-keys "fourier transform" "modulation" "translation" "integrable function")
  (by claude))

;; (by claude)
(theorem fourier-translation
  (type "lemma")
  (alternate-names "Fourier integrals 4.18")
  (lookup-keys "fourier transform" "translation" "modulation" "integrable function")
  (by claude))

;;; ===== operadores =====
;; CHECK: exercise row proving a statement
;; (by claude)
(theorem cont-pd-kernel-positive-op
  (type "proposition")
  (alternate-names "Operadores Exercise 3.17")
  (lookup-keys "positive definite kernel" "integral operator" "positive operator" "eigenvalue")
  (by claude))

;; CHECK: exercise row (Mercer by steps); mercer itself labelled under 3.52
;; (by claude)
(theorem cont-kernel-eigenvector-continuous
  (type "proposition")
  (alternate-names "Operadores Exercise 3.23")
  (lookup-keys "continuous kernel" "eigenfunction" "continuity" "mercer")
  (by claude))

;; (by claude)
(theorem kernel-operators-hs-isometry-sigma-finite
  (type "proposition")
  (alternate-names "Operadores 3.40")
  (lookup-keys "integral operator" "l2 kernel" "hilbert-schmidt operator" "surjective isometry" "sigma-finite")
  (by claude))

;; (by claude)
(theorem hilbert-schmidt-is-cl2-int-op-sigma-finite
  (type "proposition")
  (alternate-names "Operadores 3.40")
  (lookup-keys "hilbert-schmidt operator" "integral operator" "l2 kernel" "representation by a kernel")
  (by claude))

;; (by claude)
(theorem cl2-int-op-hilbert-schmidt
  (type "proposition")
  (alternate-names "Operadores 3.40")
  (lookup-keys "integral operator" "l2 kernel" "hilbert-schmidt operator" "hilbert-schmidt norm")
  (by claude))

;; (by claude)
(theorem kernel-operators-hs-isometry
  (type "proposition")
  (alternate-names "Operadores 3.40")
  (lookup-keys "integral operator" "l2 kernel" "hilbert-schmidt operator" "surjective isometry")
  (by claude))

;; (by claude)
(theorem hilbert-schmidt-is-cl2-int-op
  (type "proposition")
  (alternate-names "Operadores 3.40")
  (lookup-keys "hilbert-schmidt operator" "integral operator" "l2 kernel" "representation by a kernel")
  (by claude))

;; (by claude)
(theorem l2-kernel-hilbert-schmidt
  (type "proposition")
  (alternate-names "Functional analysis 3.40")
  (lookup-keys "integral operator" "l2 kernel" "hilbert-schmidt operator" "sigma-finite")
  (by claude))

;; CHECK: the case of separable L^2(Y), proven by sections; the general statement is cl2-int-op-hilbert-schmidt
;; (by claude)
(theorem cl2-int-op-hilbert-schmidt-separable
  (type "proposition")
  (alternate-names "Operadores 3.40")
  (lookup-keys "integral operator" "l2 kernel" "hilbert-schmidt operator")
  (by claude))

;; (by claude)
(theorem kernel-spectral-expansion-sigma-finite
  (type "corollary")
  (alternate-names "Operadores 3.41")
  (lookup-keys "self-adjoint kernel" "spectral expansion" "eigenfunction" "l2" "sigma-finite")
  (by claude))

;; (by claude)
(theorem kernel-spectral-expansion
  (type "corollary")
  (alternate-names "Operadores 3.41")
  (lookup-keys "self-adjoint kernel" "spectral expansion" "eigenfunction" "l2")
  (by claude))

;; (by claude)
(theorem karhunen-loeve-arbitrary-finite-measure
  (type "theorem")
  (alternate-names "Karhunen-Loeve theorem" "Karhunen-Loeve expansion" "Operadores 3.49")
  (lookup-keys "stochastic process" "covariance" "eigenfunction expansion" "support of a measure")
  (by claude))

;; (by claude)
(theorem karhunen-loeve-any-rank
  (type "theorem")
  (alternate-names "Karhunen-Loeve theorem" "Karhunen-Loeve expansion" "Operadores 3.49")
  (lookup-keys "stochastic process" "covariance" "eigenfunction expansion" "uniform convergence")
  (by claude))

;; CHECK: alternate version of karhunen-loeve-any-rank (likely infinite-rank form); both kept
;; (by claude)
(theorem karhunen-loeve
  (type "theorem")
  (alternate-names "Karhunen-Loeve theorem" "Karhunen-Loeve expansion" "Operadores 3.49")
  (lookup-keys "stochastic process" "covariance" "eigenfunction expansion")
  (by claude))

;; (by claude)
(theorem karhunen-loeve-finite-rank
  (type "observation")
  (alternate-names "Karhunen-Loeve expansion" "Operadores 3.50")
  (lookup-keys "stochastic process" "finite rank" "covariance operator")
  (by claude))

;; (by claude)
(theorem mercer-pd-any-rank
  (type "theorem")
  (alternate-names "Mercer's theorem" "Operadores 3.52")
  (lookup-keys "positive definite kernel" "continuous kernel" "eigenfunction expansion" "uniform convergence")
  (by claude))

;; (by claude)
(theorem mercer-l2-convergence-any-measure
  (type "proposition")
  (alternate-names "Mercer's theorem" "Operadores 3.23")
  (lookup-keys "positive definite kernel" "eigenfunction expansion" "l2 convergence")
  (by claude))

;; (by claude)
(theorem mercer-l2-convergence-any-rank
  (type "proposition")
  (alternate-names "Mercer's theorem" "Operadores 3.23")
  (lookup-keys "positive definite kernel" "eigenfunction expansion" "l2 convergence" "finite rank")
  (by claude))

;; (by claude)
(theorem mercer-l2-convergence-pd
  (type "proposition")
  (alternate-names "Mercer's theorem" "Operadores 3.23")
  (lookup-keys "positive definite kernel" "eigenfunction expansion" "l2 convergence" "integral operator")
  (by claude))

;; (by claude)
(theorem mercer-arbitrary-finite-measure
  (type "theorem")
  (alternate-names "Mercer's theorem" "Operadores 3.52")
  (lookup-keys "positive definite kernel" "eigenfunction expansion" "uniform convergence" "support of a measure")
  (by claude))

;; (by claude)
(theorem mercer-full-support
  (type "corollary")
  (alternate-names "Mercer's theorem" "Operadores 3.52")
  (lookup-keys "positive definite kernel" "eigenfunction expansion" "uniform convergence")
  (by claude))

;; (by claude)
(theorem mercer-fails-off-support-unit-interval
  (type "observation")
  (alternate-names "Operadores 3.52")
  (lookup-keys "counterexample" "support of a measure" "eigenfunction expansion")
  (by claude))

;; CHECK: alternate version of mercer-pd-any-rank; both kept
;; (by claude)
(theorem mercer
  (type "theorem")
  (alternate-names "Mercer's theorem" "Operadores 3.52")
  (lookup-keys "positive definite kernel" "continuous kernel" "eigenfunction expansion")
  (by claude))

;; CHECK: main name picked among the cayley-graph-* lemmas; confirm
;; (by claude)
(theorem cayley-graph-functional
  (type "proposition")
  (alternate-names "Operadores 5.15")
  (lookup-keys "cayley transform" "symmetric operator" "isometry" "well defined")
  (by claude))

;; (by claude)
(theorem cayley-bijection-symmetric-isometry
  (type "proposition")
  (alternate-names "Cayley transform" "Operadores 5.16")
  (lookup-keys "cayley transform" "symmetric operator" "isometry" "bijection")
  (by claude))

;; (by claude)
(theorem self-adjoint-iff-cayley-unitary-book
  (type "proposition")
  (alternate-names "Cayley transform" "Operadores 5.16")
  (lookup-keys "cayley transform" "self-adjoint" "unitary")
  (by claude))

;; CHECK: row 5.16(2)
;; (by claude)
(theorem self-adjoint-of-closed-deficiency-trivial
  (type "corollary")
  (alternate-names "Operadores 5.16")
  (lookup-keys "deficiency spaces" "self-adjoint" "closed operator")
  (by claude))

;; (by claude)
(theorem cayley-inv-of-cayley
  (type "proposition")
  (alternate-names "Operadores 5.17")
  (lookup-keys "cayley transform" "inverse cayley transform" "symmetric operator")
  (by claude))

;; CHECK: definition row proving a statement (deficiency spaces are closed)
;; (by claude)
(theorem deficiency-space-plus-closed-subspace
  (type "proposition")
  (alternate-names "Operadores 5.18")
  (lookup-keys "deficiency space" "closed subspace" "symmetric operator")
  (by claude))

;; (by claude)
(theorem graph-adjoint-deficiency-decomposition
  (type "proposition")
  (alternate-names "von Neumann's formula" "Operadores 5.19")
  (lookup-keys "adjoint" "deficiency spaces" "orthogonal sum" "closure")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name (section 5.2.1)
;; (by claude)
(theorem cayley-transform-unitary-op
  (type "proposition")
  (alternate-names )
  (lookup-keys "cayley transform" "self-adjoint" "unitary" "eigenvalue one")
  (by claude))

;; (by claude)
(theorem self-adjoint-borel-calculus-exists-unique
  (type "proposition")
  (alternate-names "Borel functional calculus" "Operadores 5.30")
  (lookup-keys "self-adjoint operator" "spectral homomorphism" "bounded borel functions" "resolvent")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem unitary-spectrum-circle
  (type "lemma")
  (alternate-names )
  (lookup-keys "unitary" "spectrum" "unit circle")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem cayley-on-line-bmeas
  (type "lemma")
  (alternate-names )
  (lookup-keys "cayley map" "borel function" "unit circle")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem spectral-hom-push-forward
  (type "lemma")
  (alternate-names )
  (lookup-keys "spectral homomorphism" "push-forward" "measurable map")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem spectral-hom-unique-compact-cc
  (type "lemma")
  (alternate-names )
  (lookup-keys "spectral homomorphism" "uniqueness" "compact set")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem complex-dominated-convergence
  (type "lemma")
  (alternate-names "dominated convergence theorem")
  (lookup-keys "complex function" "dominated convergence" "integral")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem complex-fubini
  (type "lemma")
  (alternate-names "Fubini's theorem")
  (lookup-keys "complex function" "iterated integral" "product measure")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem rn-heine-borel
  (type "lemma")
  (alternate-names "Heine-Borel theorem")
  (lookup-keys "r^n" "compact" "closed bounded")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem leb-open-positive
  (type "lemma")
  (alternate-names )
  (lookup-keys "lebesgue measure" "open set" "positive measure")
  (by claude))

;; CHECK: main name picked among the fp*-ibp lemmas; confirm
;; (by claude)
(theorem fp5-mi-ibp-rn
  (type "proposition")
  (alternate-names "Integration by parts" "Operadores 6.18")
  (lookup-keys "integration by parts" "test function" "multi-index" "smooth function")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem test-fns-nonzero-at
  (type "observation")
  (alternate-names )
  (lookup-keys "test function" "nonzero" "open set")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem rn-bump-smooth
  (type "observation")
  (alternate-names )
  (lookup-keys "bump function" "smooth" "exp(-1/t)")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem rn-cutoff-exists
  (type "lemma")
  (alternate-names )
  (lookup-keys "cutoff function" "compact set" "open set" "smooth")
  (by claude))

;; (by claude)
(theorem locally-finite-partition-of-unity
  (type "lemma")
  (alternate-names "partition of unity" "Operadores 6.4")
  (lookup-keys "smooth partition of unity" "locally finite" "open cover")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem rn-partition-of-unity
  (type "lemma")
  (alternate-names "partition of unity")
  (lookup-keys "smooth partition of unity" "compact set" "open cover")
  (by claude))

;; CHECK: row 6.4(2)
;; (by claude)
(theorem gen-vanish-of-cover
  (type "observation")
  (alternate-names "Operadores 6.4")
  (lookup-keys "generalized function" "local vanishing" "open cover")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem rn-exhaustion
  (type "lemma")
  (alternate-names )
  (lookup-keys "exhaustion by compacts" "open set" "r^n")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem rn-shell-partition
  (type "lemma")
  (alternate-names "partition of unity")
  (lookup-keys "locally finite partition of unity" "exhaustion" "open set")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem cont-cpt-l12-dense
  (type "proposition")
  (alternate-names )
  (lookup-keys "continuous compact support" "dense" "l1" "l2")
  (by claude))

;; (by claude)
(theorem fourier-bound
  (type "proposition")
  (alternate-names "Operadores 7.1")
  (lookup-keys "fourier transform" "l1" "bounded")
  (by claude))

;; (by claude)
(theorem fourier-continuous
  (type "proposition")
  (alternate-names "Operadores 7.1")
  (lookup-keys "fourier transform" "l1" "continuous")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem fourier-add
  (type "lemma")
  (alternate-names )
  (lookup-keys "fourier transform" "linearity")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem fourier-reflection
  (type "lemma")
  (alternate-names )
  (lookup-keys "fourier transform" "reflection")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name (Obs 7.9 in the ref: cite as Operadores 7.9?)
;; (by claude)
(theorem fourier-inv-is-reflected-fourier
  (type "observation")
  (alternate-names )
  (lookup-keys "inverse fourier transform" "reflection" "l1")
  (by claude))

;; (by claude)
(theorem fourier-multiplication
  (type "proposition")
  (alternate-names "multiplication formula" "Operadores 7.9")
  (lookup-keys "fourier transform" "l1" "multiplication formula")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name (Obs 7.7 in the ref)
;; (by claude)
(theorem gauss-fourier
  (type "observation")
  (alternate-names )
  (lookup-keys "gaussian" "fourier transform")
  (by claude))

;; CHECK: remark row bundling Exercise 7.2 (a)-(e); only (a) labelled
;; (by claude)
(theorem fex-ex72a
  (type "observation")
  (alternate-names "Operadores Exercise 7.2")
  (lookup-keys "fourier transform" "exercise" "gaussian")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem riemann-lebesgue-of-translation-continuity
  (type "lemma")
  (alternate-names "Riemann-Lebesgue lemma")
  (lookup-keys "fourier transform" "translation" "vanishing at infinity")
  (by claude))

;; CHECK: definition row 6.2(generalized-functions) proving a statement
;; (by claude)
(theorem gen-functions-module
  (type "proposition")
  (alternate-names "Operadores 6.2")
  (lookup-keys "generalized function" "vector space")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem gen-lambda-in-of-integrable
  (type "lemma")
  (alternate-names )
  (lookup-keys "locally integrable" "generalized function" "lambda_f")
  (by claude))

;; (by claude)
(theorem gen-fundamental-lemma
  (type "observation")
  (alternate-names "fundamental lemma of the calculus of variations" "du Bois-Reymond lemma" "Operadores Exercise 6.1")
  (lookup-keys "generalized function" "almost everywhere" "zero" "test function")
  (by claude))

;; CHECK: notes' Exemplo 6.3
;; (by claude)
(theorem gen-dirac-in
  (type "observation")
  (alternate-names "Operadores 6.3")
  (lookup-keys "dirac delta" "generalized function")
  (by claude))

;; CHECK: notes' Exemplo 6.3
;; (by claude)
(theorem gen-dirac-support-eq
  (type "observation")
  (alternate-names "Operadores 6.3")
  (lookup-keys "dirac delta" "support")
  (by claude))

;; (by claude)
(theorem gen-dirac-sing-support-eq
  (type "observation")
  (alternate-names "Operadores Exercise 6.3")
  (lookup-keys "dirac delta" "singular support" "generalized function")
  (by claude))

;; (by claude)
(theorem gen-dirac-sing-support-sub
  (type "observation")
  (alternate-names "Operadores Exercise 6.3")
  (lookup-keys "dirac delta" "singular support")
  (by claude))

;; CHECK: notes' Exemplo 6.3
;; (by claude)
(theorem gen-dirac-not-lambda-of
  (type "observation")
  (alternate-names "Operadores 6.3")
  (lookup-keys "dirac delta" "locally integrable" "not a function")
  (by claude))

;; CHECK: row 6.4(1)
;; (by claude)
(theorem gen-restrict-in
  (type "observation")
  (alternate-names "Operadores 6.4")
  (lookup-keys "generalized function" "restriction")
  (by claude))

;; CHECK: row 6.4(3)
;; (by claude)
(theorem gen-vanishes-off-support
  (type "observation")
  (alternate-names "Operadores 6.4")
  (lookup-keys "generalized function" "support" "vanishing")
  (by claude))

;; CHECK: row 6.4(4)
;; (by claude)
(theorem gen-extension-exists
  (type "observation")
  (alternate-names "Operadores 6.4")
  (lookup-keys "generalized function" "compact support" "extension by zero")
  (by claude))

;; CHECK: row 6.4(4)
;; (by claude)
(theorem gen-extension-unique
  (type "observation")
  (alternate-names "Operadores 6.4")
  (lookup-keys "generalized function" "compact support" "extension" "uniqueness")
  (by claude))

;; CHECK: definition row proving a statement (Sing Supp closed)
;; (by claude)
(theorem gen-sing-support-open
  (type "proposition")
  (alternate-names "Operadores 6.5")
  (lookup-keys "singular support" "closed set" "generalized function")
  (by claude))

;; CHECK: definition row proving a statement
;; (by claude)
(theorem gen-weak-top-is-tvs
  (type "proposition")
  (alternate-names "Operadores 6.6")
  (lookup-keys "weak topology" "generalized function" "topological vector space")
  (by claude))

;; (by claude)
(theorem gen-not-lambda-of-null-support
  (type "observation")
  (alternate-names "Operadores Exercise 6.2")
  (lookup-keys "generalized function" "null support" "locally integrable")
  (by claude))

;; (by claude)
(theorem diff-op-formal-adjoint-exists
  (type "proposition")
  (alternate-names "Operadores 6.10")
  (lookup-keys "formal adjoint" "differential operator" "existence" "integration by parts")
  (by claude))

;; CHECK: row 6.10(existence)
;; (by claude)
(theorem formal-adj-test
  (type "proposition")
  (alternate-names "Operadores 6.10")
  (lookup-keys "formal adjoint" "differential operator" "existence")
  (by claude))

;; (by claude)
(theorem formal-adjoint-unique
  (type "proposition")
  (alternate-names "Operadores 6.10")
  (lookup-keys "formal adjoint" "differential operator" "uniqueness")
  (by claude))

;; CHECK: definition row proving a statement
;; (by claude)
(theorem weak-ext-in
  (type "proposition")
  (alternate-names "Operadores 6.11")
  (lookup-keys "weak extension" "differential operator" "generalized function")
  (by claude))

;; (by claude)
(theorem weak-ext-extends-ck
  (type "proposition")
  (alternate-names "Operadores 6.15")
  (lookup-keys "weak extension" "differential operator" "c^m function" "integration by parts")
  (by claude))

;; (by claude)
(theorem weak-ext-of-lambda
  (type "proposition")
  (alternate-names "Operadores 6.15")
  (lookup-keys "weak extension" "differential operator" "smooth function")
  (by claude))

;; CHECK: row 6.15(weak-derivative)
;; (by claude)
(theorem weak-deriv-of-smooth
  (type "observation")
  (alternate-names "Operadores 6.15")
  (lookup-keys "weak derivative" "generalized function" "smooth function")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem gen-loc-eq-on-supp
  (type "observation")
  (alternate-names )
  (lookup-keys "differential operator" "local operator" "generalized function")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem mi-deriv-support
  (type "observation")
  (alternate-names )
  (lookup-keys "derivative" "support" "locality")
  (by claude))

;; CHECK: notes' Exemplo 6.3
;; (by claude)
(theorem gen-deriv-dirac
  (type "observation")
  (alternate-names "Operadores 6.3")
  (lookup-keys "dirac delta" "weak derivative")
  (by claude))

;; (by claude)
(theorem diff-op-algebra
  (type "corollary")
  (alternate-names "Operadores 6.16")
  (lookup-keys "differential operator" "algebra" "product" "sum")
  (by claude))

;; (by claude)
(theorem weak-ext-hom-product
  (type "corollary")
  (alternate-names "Operadores 6.16")
  (lookup-keys "weak extension" "differential operator" "composition" "algebra homomorphism")
  (by claude))

;; (by claude)
(theorem formal-adjoint-compose
  (type "corollary")
  (alternate-names "Operadores 6.16")
  (lookup-keys "formal adjoint" "composition" "differential operator")
  (by claude))

;; CHECK: row Obs 6.8 and Exercicio 6.6
;; (by claude)
(theorem fx3-diff-coeffs-unique
  (type "observation")
  (alternate-names "Operadores 6.8")
  (lookup-keys "differential operator" "coefficients" "uniqueness")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem diff-op-symmetric-of-self-adjoint-coeffs
  (type "observation")
  (alternate-names )
  (lookup-keys "differential operator" "symmetric" "formally self-adjoint")
  (by claude))

;; (by claude)
(theorem diff-op-adjoint-is-weak-max
  (type "proposition")
  (alternate-names "Operadores 6.13")
  (lookup-keys "differential operator" "adjoint" "maximal operator" "weak extension")
  (by claude))

;; (by claude)
(theorem diff-op-closable-unconditional
  (type "observation")
  (alternate-names "Operadores Exercise 6.7")
  (lookup-keys "differential operator" "closable")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem diff-op-closure-in-maximal
  (type "observation")
  (alternate-names )
  (lookup-keys "differential operator" "closure" "maximal operator")
  (by claude))

;; (by claude)
(theorem self-adjoint-extension-in-weak-max
  (type "corollary")
  (alternate-names "Operadores 6.14")
  (lookup-keys "self-adjoint extension" "differential operator" "maximal operator")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name (th-main (6.2))
;; (by claude)
(theorem fp5-ibp-open-ball
  (type "lemma")
  (alternate-names "integration by parts")
  (lookup-keys "integration by parts" "generalized function" "test function")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem fp4-test-partial
  (type "lemma")
  (alternate-names )
  (lookup-keys "test function" "partial derivative" "closure")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem test-fn-c-integrable
  (type "lemma")
  (alternate-names )
  (lookup-keys "test function" "integrable" "extension by zero")
  (by claude))

;; (by claude)
(theorem leb-linear-integral
  (type "proposition")
  (alternate-names "linear change of variables" "Operadores 7.10")
  (lookup-keys "lebesgue measure" "linear map" "determinant" "change of variables")
  (by claude))

;; (by claude)
(theorem linear-change-action
  (type "observation")
  (alternate-names "Operadores 7.11")
  (lookup-keys "unitary representation" "general linear group" "change of variable" "l2")
  (by claude))

;; (by claude)
(theorem leb-linear-integral-scaled
  (type "observation")
  (alternate-names "Operadores 7.11")
  (lookup-keys "linear change of variables" "unitary" "l2")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem real-symmetric-diagonalizable
  (type "lemma")
  (alternate-names "spectral theorem for real symmetric matrices")
  (lookup-keys "symmetric matrix" "orthogonal matrix" "diagonalisation")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem pos-def-eigenvalue-pos
  (type "lemma")
  (alternate-names )
  (lookup-keys "positive definite matrix" "eigenvalue" "positive")
  (by claude))

;; CHECK: main name of Exercise 5.2 unclear among ccm-* lemmas; pick the adjoint statement
;; (by claude)
(theorem ccm-cl2d-ip
  (type "observation")
  (alternate-names "Operadores Exercise 5.2")
  (lookup-keys "multiplication operator" "adjoint" "self-adjoint")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name (section 5.1 text)
;; (by claude)
(theorem ccm-mult-graph-closed
  (type "observation")
  (alternate-names )
  (lookup-keys "multiplication operator" "closed" "densely defined")
  (by claude))

;; CHECK: definition row 5.27(b) proving a statement
;; (by claude)
(theorem ccm-unique-sa-extension-of-ess-sa
  (type "proposition")
  (alternate-names "Operadores 5.27")
  (lookup-keys "essentially self-adjoint" "self-adjoint extension" "uniqueness")
  (by claude))

;; CHECK: row Obs 5.29
;; (by claude)
(theorem ccm-core-iff
  (type "observation")
  (alternate-names "Operadores 5.29")
  (lookup-keys "core" "self-adjoint operator")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem ccm-unitary-conj-graph-self-adjoint
  (type "lemma")
  (alternate-names )
  (lookup-keys "unitary conjugation" "self-adjoint")
  (by claude))

;; CHECK: definition row 5.35 proving a statement
;; (by claude)
(theorem ccm-self-adjoint-spectrum-real
  (type "proposition")
  (alternate-names "Operadores 5.35")
  (lookup-keys "self-adjoint operator" "spectrum" "real" "resolvent")
  (by claude))

;; (by claude)
(theorem fn-of-d-self-adjoint
  (type "theorem")
  (alternate-names "Operadores 7.4")
  (lookup-keys "fourier multiplier" "self-adjoint" "borel function" "f(d)")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem ess-self-adjoint-of-sandwich
  (type "lemma")
  (alternate-names )
  (lookup-keys "essentially self-adjoint" "closure" "self-adjoint")
  (by claude))

;; CHECK: row 7.15(2); main name picked, confirm
;; (by claude)
(theorem test-graph-in-fn-of-d
  (type "proposition")
  (alternate-names "Operadores 7.15")
  (lookup-keys "constant coefficient" "differential operator" "fourier multiplier" "test function")
  (by claude))

;; CHECK: row 7.15(1)
;; (by claude)
(theorem c1f-const-coeff-closure
  (type "proposition")
  (alternate-names "Operadores 7.15")
  (lookup-keys "constant coefficient" "essentially self-adjoint" "core" "closure")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem rn-square-product-borel
  (type "lemma")
  (alternate-names )
  (lookup-keys "borel sets" "product sigma-algebra" "r^n")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem test-fns-l12-dense
  (type "proposition")
  (alternate-names )
  (lookup-keys "test function" "dense" "l1" "l2")
  (by claude))

;; (by claude)
(theorem mollifier-l1-family-convergence
  (type "proposition")
  (alternate-names "mollifier" "approximate identity")
  (lookup-keys "convolution" "test function" "l1 convergence")
  (by claude))

;; (by claude)
(theorem mollifier-l2-family-convergence
  (type "proposition")
  (alternate-names "mollifier" "approximate identity")
  (lookup-keys "convolution" "test function" "l2 convergence")
  (by claude))

;; (by claude)
(theorem convolve-test-fn-loc-smooth
  (type "proposition")
  (alternate-names "mollifier" "regularization")
  (lookup-keys "convolution" "test function" "smooth function" "locally integrable")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem convolve-approx-identity-l1
  (type "proposition")
  (alternate-names "mollifier")
  (lookup-keys "mollifier" "approximate identity" "convolution" "l1")
  (by claude))

;; (by claude)
(theorem fdi-diff-under-integral
  (type "proposition")
  (alternate-names "differentiation under the integral sign" "Operadores 5.77")
  (lookup-keys "parameter integral" "derivative" "dominated")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem fga-cauchy-integral
  (type "lemma")
  (alternate-names )
  (lookup-keys "integral" "1/(1+t^2)" "pi")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem fga-gauss-integral
  (type "lemma")
  (alternate-names "Gaussian integral")
  (lookup-keys "gaussian" "integral" "sqrt(2 pi)")
  (by claude))

;; (by claude)
(theorem fg2-gauss-phi-rn-complex
  (type "proposition")
  (alternate-names "Operadores 7.5")
  (lookup-keys "gaussian" "integral" "r^n" "complex parameter")
  (by claude))

;; (by claude)
(theorem fg2-gauss-phi-lp
  (type "corollary")
  (alternate-names "Operadores 7.6")
  (lookup-keys "gaussian" "lp" "bounded")
  (by claude))

;; (by claude)
(theorem fourier-matrix-gaussian
  (type "observation")
  (alternate-names "Operadores Exercise 7.4")
  (lookup-keys "fourier transform" "matrix gaussian")
  (by claude))

;; CHECK: row 7.12(dilations)
;; (by claude)
(theorem fourier-dilation
  (type "proposition")
  (alternate-names "Operadores 7.12")
  (lookup-keys "fourier transform" "dilation")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem fourier-complex-measurable
  (type "lemma")
  (alternate-names )
  (lookup-keys "fourier transform" "measurable")
  (by claude))

;; CHECK: row 7.10(F-squared) shares 7.10 with the change-of-variables row; citation number may be wrong
;; (by claude)
(theorem fpl-fourier-twice
  (type "proposition")
  (alternate-names "Operadores 7.10")
  (lookup-keys "fourier transform" "reflection" "l1")
  (by claude))

;; CHECK: alternate Schwartz form of 7.10(F-squared); same citation doubt
;; (by claude)
(theorem schwartz-fourier-twice
  (type "proposition")
  (alternate-names "Operadores 7.10")
  (lookup-keys "fourier transform" "reflection" "schwartz space")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem schwartz-parseval
  (type "lemma")
  (alternate-names "Parseval identity")
  (lookup-keys "fourier transform" "inner product" "schwartz space" "isometry")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem isometry-extends-to-unitary
  (type "lemma")
  (alternate-names )
  (lookup-keys "isometry" "dense subspace" "unitary extension")
  (by claude))

;; (by claude)
(theorem plancherel-unitary-extension
  (type "theorem")
  (alternate-names "Plancherel theorem" "Operadores 7.2")
  (lookup-keys "fourier transform" "l2" "unitary" "extension")
  (by claude))

;; CHECK: row 7.2(1)
;; (by claude)
(theorem plancherel-inverse
  (type "theorem")
  (alternate-names "Plancherel theorem" "Operadores 7.2")
  (lookup-keys "fourier transform" "l2" "unitary" "inverse")
  (by claude))

;; CHECK: row 7.2(2)
;; (by claude)
(theorem plancherel-square
  (type "theorem")
  (alternate-names "Operadores 7.2")
  (lookup-keys "fourier transform" "l2" "reflection")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem leb-on-full
  (type "lemma")
  (alternate-names )
  (lookup-keys "lebesgue measure" "borel subsets" "l2")
  (by claude))

;; (by claude)
(theorem fourier-mi-deriv-rule
  (type "proposition")
  (alternate-names "Operadores 7.16")
  (lookup-keys "fourier transform" "derivative" "multi-index" "schwartz space")
  (by claude))

;; CHECK: main name picked among the c1e/c1d lemmas; confirm
;; (by claude)
(theorem c1e-fourier-l2-bound
  (type "lemma")
  (alternate-names "Operadores 7.20")
  (lookup-keys "fourier transform" "graph norm" "test function" "approximation")
  (by claude))

;; CHECK: main name picked among laplacian-closure-full / c1e-laplacian-closure / laplacian-ess-self-adjoint-of-test-approx; confirm
;; (by claude)
(theorem laplacian-closure-full
  (type "theorem")
  (alternate-names "Operadores 7.22")
  (lookup-keys "laplacian" "essentially self-adjoint" "fourier multiplier" "test function")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem fx3-partial-mono-shift
  (type "lemma")
  (alternate-names )
  (lookup-keys "shifted monomial" "derivative" "multi-index")
  (by claude))

;; (by claude)
(theorem positive-op-iff-spectrum-nonneg
  (type "proposition")
  (alternate-names "Operadores 5.39")
  (lookup-keys "positive operator" "self-adjoint operator" "spectrum" "nonnegative")
  (by claude))

;; (by claude)
(theorem sb2-weight-power-poly
  (type "lemma")
  (alternate-names "Operadores 7.19")
  (lookup-keys "multinomial" "polynomial symbol" "sobolev weight")
  (by claude))

;; (by claude)
(theorem scale-interpolation-theorem
  (type "theorem")
  (alternate-names "Operadores 8.8")
  (lookup-keys "interpolation" "sobolev scale" "multiplication operator" "continuous operator")
  (by claude))

;; (by claude)
(theorem scale-interpolation-homeomorphism
  (type "corollary")
  (alternate-names "Operadores 8.9")
  (lookup-keys "interpolation" "homeomorphism" "sobolev scale")
  (by claude))

;; (by claude)
(theorem scale-interpolation-square
  (type "observation")
  (alternate-names "Operadores 8.10")
  (lookup-keys "interpolation" "inclusion" "commuting square")
  (by claude))

;; CHECK: Heinz inequality as the standard name: the notes' 8.11 is the Heinz form, confirm
;; (by claude)
(theorem heinz-operator-inequality
  (type "proposition")
  (alternate-names "Heinz inequality" "Operadores 8.11")
  (lookup-keys "positive operator" "operator inequality" "square root")
  (by claude))

;; (by claude)
(theorem heinz-inequality-half
  (type "corollary")
  (alternate-names "Heinz inequality" "Operadores 8.12")
  (lookup-keys "positive operator" "square root" "norm inequality")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem sobolev-norm-rep
  (type "observation")
  (alternate-names )
  (lookup-keys "sobolev space" "representative" "norm")
  (by claude))

;; (by claude)
(theorem sobolev-h-space-hilbert
  (type "proposition")
  (alternate-names "Operadores 8.14")
  (lookup-keys "sobolev space" "hilbert space")
  (by claude))

;; (by claude)
(theorem sobolev-fourier-unitary
  (type "proposition")
  (alternate-names "Operadores 8.14")
  (lookup-keys "sobolev space" "fourier transform" "unitary" "weighted l2")
  (by claude))

;; (by claude)
(theorem sobolev-h-test-dense
  (type "proposition")
  (alternate-names "Operadores 8.14")
  (lookup-keys "sobolev space" "test function" "dense")
  (by claude))

;; (by claude)
(theorem sobolev-h-dual-iff
  (type "observation")
  (alternate-names "duality of sobolev spaces" "Operadores 8.14")
  (lookup-keys "sobolev space" "duality" "pairing")
  (by claude))

;; CHECK: unnumbered row in the table: no notes number, so no citation name
;; (by claude)
(theorem sobolev-h-pairing-bound
  (type "observation")
  (alternate-names )
  (lookup-keys "sobolev space" "duality" "pairing")
  (by claude))

;; (by claude)
(theorem diff-op-sobolev-continuous
  (type "proposition")
  (alternate-names "Operadores 8.15")
  (lookup-keys "differential operator" "sobolev space" "bounded operator" "smooth bounded coefficients")
  (by claude))

;; (by claude)
(theorem sobolev-id-lap-pow-unitary
  (type "proposition")
  (alternate-names "Operadores 8.16")
  (lookup-keys "sobolev space" "laplacian" "unitary")
  (by claude))

;; (by claude)
(theorem schwartz-fourier-homeomorphism
  (type "proposition")
  (alternate-names "Operadores 8.49")
  (lookup-keys "fourier transform" "schwartz space" "homeomorphism")
  (by claude))

;; (by claude)
(theorem sobolev-embedding
  (type "theorem")
  (alternate-names "Sobolev embedding theorem" "Operadores 8.17")
  (lookup-keys "sobolev space" "c^p function" "bounded derivatives" "continuous inclusion")
  (by claude))

;; (by claude)
(theorem sobolev-embedding-banach
  (type "theorem")
  (alternate-names "Sobolev embedding theorem" "Operadores 8.17")
  (lookup-keys "sobolev space" "banach space" "bounded operator" "continuous inclusion")
  (by claude))

;; (by claude)
(theorem sobolev-dirac-bounded
  (type "corollary")
  (alternate-names "Operadores 8.18")
  (lookup-keys "dirac delta" "sobolev space" "negative order" "uniform bound")
  (by claude))

;; (by claude)
(theorem sobolev-reproducing-kernel
  (type "corollary")
  (alternate-names "Operadores 8.19")
  (lookup-keys "reproducing kernel" "sobolev space" "evaluation vector" "hilbert space")
  (by claude))

;; (by claude)
(theorem sobolev-w-iff-h
  (type "proposition")
  (alternate-names "Operadores Exercise 8.3")
  (lookup-keys "sobolev space" "weak derivative" "fourier transform")
  (by claude))

;; (by claude)
(theorem sobolev-w-norm-equivalent
  (type "proposition")
  (alternate-names "Operadores Exercise 8.3")
  (lookup-keys "sobolev space" "weak derivative" "equivalent norms")
  (by claude))

;; (by claude)
(theorem sobolev-test-mult-hilbert-schmidt
  (type "proposition")
  (alternate-names "Operadores Exercise 8.5")
  (lookup-keys "hilbert-schmidt operator" "sobolev space" "multiplication operator" "test function")
  (by claude))

;; (by claude)
(theorem rellich-compactness
  (type "theorem")
  (alternate-names "Rellich's theorem" "Rellich compactness theorem" "Operadores 8.20")
  (lookup-keys "sobolev space" "compact operator" "compact support" "compact inclusion")
  (by claude))

;; CHECK: exercise row proving a statement; type proposition, citation follows the Exercise 3.17 entries
;; (by claude)
(theorem schwartz-classes-dense
  (type "proposition")
  (alternate-names "Operadores Exercise 8.15(b)")
  (lookup-keys "schwartz space" "dense" "l2" "classes")
  (by claude))

;; CHECK: row Ex 8.6 has seven items (a)-(g) over 17 names; labelled on item (g), the conclusion (g) ||u_k||_L2 -> 0, from which Rellich is read; item (a) is sobolev-h-supp-closed
;; (by claude)
(theorem sob-supp-weak-null-l2
  (type "proposition")
  (alternate-names "Operadores Exercise 8.6")
  (lookup-keys "sobolev space" "compact support" "weak convergence" "rellich" "l2 norm")
  (by claude))

;; (by claude)
(theorem ell2-is-hilbert-space
  (type "proposition")
  (alternate-names "Operadores 10.1, the spaces l2(m)")
  (lookup-keys "l2" "hilbert space" "hilbert dimension" "square-summable sequences")
  (by claude))

;; (by claude)
(theorem ell2-units-onb
  (type "proposition")
  (alternate-names "Operadores 10.1, the canonical basis of l2(m)")
  (lookup-keys "l2" "orthonormal basis" "canonical basis" "unit vectors")
  (by claude))

;; (by claude)
(theorem has-hilbert-dim-ell2
  (type "proposition")
  (alternate-names "Operadores 10.1, dim l2(m) = m")
  (lookup-keys "hilbert dimension" "l2" "orthonormal basis")
  (by claude))

;; (by claude)
(theorem hilbert-dim-unique
  (type "theorem")
  (alternate-names "Operadores 10.1, uniqueness of the Hilbert dimension" "dimension of a Hilbert space")
  (lookup-keys "hilbert dimension" "orthonormal basis" "cardinality" "invariance")
  (by claude))

;; (by claude)
(theorem onb-coef-map-unitary
  (type "theorem")
  (alternate-names "the coefficient map of an orthonormal basis is unitary" "Parseval and Riesz-Fischer")
  (lookup-keys "orthonormal basis" "coefficients" "unitary operator" "l2" "parseval" "riesz-fischer")
  (by claude))

;; (by claude)
(theorem onb-coef-map-unitary-ell2
  (type "proposition")
  (alternate-names "Operadores 10.1, a Hilbert space of dimension m is unitarily equivalent to l2(m)")
  (lookup-keys "orthonormal basis" "coefficients" "unitary operator" "l2" "hilbert dimension")
  (by claude))

;; (by claude)
(theorem onb-synthesis-unitary
  (type "proposition")
  (alternate-names "the synthesis map of an orthonormal basis is unitary")
  (lookup-keys "orthonormal basis" "synthesis" "unitary operator" "l2" "riesz-fischer")
  (by claude))

;; (by claude)
(theorem gram-schmidt-frame
  (type "theorem")
  (alternate-names "Operadores 10.1, measurable Gram-Schmidt" "Gram-Schmidt for a family of sections")
  (lookup-keys "gram-schmidt" "measurable hilbert bundle" "generating sequence" "orthonormal" "sections")
  (by claude))

;; (by claude)
(theorem mhb-pre-orthoframe-padded-onb
  (type "proposition")
  (alternate-names "Operadores 10.1, a pre-orthoframe is a padded orthonormal basis at every point")
  (lookup-keys "pre-orthoframe" "padded orthonormal basis" "measurable hilbert bundle" "fibre")
  (by claude))

;; (by claude)
(theorem mhb-pre-orthoframe-exists
  (type "corollary")
  (alternate-names "Operadores 10.1, every measurable Hilbert bundle has a pre-orthoframe")
  (lookup-keys "pre-orthoframe" "measurable hilbert bundle" "gram-schmidt" "existence")
  (by claude))

;; (by claude)
(theorem mhb-msect-sqnorm-measurable
  (type "observation")
  (alternate-names "Operadores Observation 10.2 (a)" "the square norm of a measurable section is measurable")
  (lookup-keys "measurable hilbert bundle" "measurable section" "norm" "measurable function")
  (by claude))

;; (by claude)
(theorem mhb-msect-norm-measurable
  (type "observation")
  (alternate-names "Operadores Observation 10.2 (a), the norm form")
  (lookup-keys "measurable hilbert bundle" "measurable section" "norm" "measurable function")
  (by claude))

;; (by claude)
(theorem mhb-sect-scale-closed
  (type "observation")
  (alternate-names "Operadores Observation 10.2 (b)" "a measurable multiple of a measurable section is measurable")
  (lookup-keys "measurable hilbert bundle" "measurable section" "multiplication operator" "measurable function")
  (by claude))

;; (by claude)
(theorem mhb-msect-ptwise-limit
  (type "observation")
  (alternate-names "Operadores Observation 10.2 (c)" "a pointwise limit of measurable sections is measurable")
  (lookup-keys "measurable hilbert bundle" "measurable section" "pointwise limit")
  (by claude))

;; (by claude)
(theorem real-measurable-ptwise-limit
  (type "proposition")
  (alternate-names "a pointwise limit of real measurable functions is measurable")
  (lookup-keys "measurable function" "pointwise limit" "real valued")
  (by claude))

;; (by claude)
(theorem complex-measurable-ptwise-limit
  (type "proposition")
  (alternate-names "a pointwise limit of complex measurable functions is measurable")
  (lookup-keys "measurable function" "pointwise limit" "complex valued")
  (by claude))

;; (by claude)
(theorem gen-sections-ptwise-limit
  (type "lemma")
  (alternate-names "Operadores 10.1, sections generated by a sequence are closed under pointwise limits")
  (lookup-keys "measurable hilbert bundle" "generating sequence" "pointwise limit")
  (by claude))

;; (by claude)
(theorem canon-bundle-msect
  (type "lemma")
  (alternate-names "Operadores Example 10.3, the measurable sections of the canonical bundle")
  (lookup-keys "measurable hilbert bundle" "canonical bundle" "l2" "dimension function")
  (by claude))

;; (by claude)
(theorem mhb-dsum-msect
  (type "lemma")
  (alternate-names "Operadores Example 10.5, the measurable sections of a direct sum of bundles")
  (lookup-keys "measurable hilbert bundle" "direct sum" "measurable section")
  (by claude))

;; (by claude)
(theorem mhb-hom-sect-scale
  (type "proposition")
  (alternate-names "Operadores Example 10.5, diagram (10.1)" "a homomorphism commutes with multiplication by a function")
  (lookup-keys "measurable hilbert bundle" "homomorphism" "multiplication operator" "commutative diagram")
  (by claude))

;; (by claude)
(theorem mult-family-hom
  (type "proposition")
  (alternate-names "Operadores Example 10.5, multiplication by a measurable function is a homomorphism")
  (lookup-keys "measurable hilbert bundle" "homomorphism" "multiplication operator" "measurable function")
  (by claude))

;; (by claude)
(theorem mhb-hom-id
  (type "lemma")
  (alternate-names "Operadores Example 10.5, the identity homomorphism")
  (lookup-keys "measurable hilbert bundle" "homomorphism" "identity")
  (by claude))

;; (by claude)
(theorem mhb-hom-comp
  (type "lemma")
  (alternate-names "Operadores Example 10.5, the composite of homomorphisms")
  (lookup-keys "measurable hilbert bundle" "homomorphism" "composition")
  (by claude))

;; (by claude)
(theorem hom-measurable-hilbert-bundle-id
  (type "lemma")
  (alternate-names "the identity of the measurable sections is a homomorphism of measurable Hilbert bundles")
  (lookup-keys "measurable hilbert bundle" "homomorphism" "identity" "category")
  (by claude))

;; (by claude)
(theorem hom-measurable-hilbert-bundle-compose
  (type "lemma")
  (alternate-names "the composite of homomorphisms of measurable Hilbert bundles is one")
  (lookup-keys "measurable hilbert bundle" "homomorphism" "composition" "category")
  (by claude))

;; (by claude)
(theorem hom-mhb-unitary-id
  (type "lemma")
  (alternate-names "the identity is a unitary map of measurable Hilbert bundles")
  (lookup-keys "measurable hilbert bundle" "unitary" "identity" "category")
  (by claude))

;; (by claude)
(theorem hom-mhb-unitary-compose
  (type "lemma")
  (alternate-names "the composite of unitary maps of measurable Hilbert bundles is one")
  (lookup-keys "measurable hilbert bundle" "unitary" "composition" "category")
  (by claude))

;; (by claude)
(theorem hom-mhb-unitary-in-set
  (type "lemma")
  (alternate-names "the unitary maps between two measurable Hilbert bundles form a set")
  (lookup-keys "measurable hilbert bundle" "unitary" "hom-set" "category")
  (by claude))

;; (by claude)
(theorem mhb-base-on-arrows
  (type "proposition")
  (alternate-names "the base of a homomorphism of measurable Hilbert bundles is the identity of the measurable space")
  (lookup-keys "measurable hilbert bundle" "homomorphism" "measurable space" "base" "functor")
  (by claude))

;; (by claude)
(theorem gen-sections-ip-measurable
  (type "theorem")
  (alternate-names "Operadores 10.1, the inner product of two generated sections is measurable" "Def. 10.1 (i) for generated sections")
  (lookup-keys "generated sections" "measurable hilbert bundle" "inner product" "measurable" "gram-schmidt")
  (by claude))

;; (by claude)
(theorem mhb-fibre-separable
  (type "proposition")
  (alternate-names "Operadores 10.1, every fibre of a measurable Hilbert bundle is separable")
  (lookup-keys "measurable hilbert bundle" "fibre" "separable")
  (by claude))

;; (by claude)
(theorem separable-hilbert-dim
  (type "theorem")
  (alternate-names "a separable Hilbert space has a Hilbert dimension in NN u {POS-INF}")
  (lookup-keys "separable" "hilbert space" "hilbert dimension" "orthonormal basis")
  (by claude))

;; (by claude)
(theorem mhb-pre-orthoframe-dim
  (type "corollary")
  (alternate-names "Operadores Cor. 10.7, dim H(x) = sum_k <e_k(x)|e_k(x)> for a pre-orthoframe")
  (lookup-keys "pre-orthoframe" "hilbert dimension" "measurable hilbert bundle" "fibre")
  (by claude))

;; (by claude)
(theorem mhb-dimension-function
  (type "corollary")
  (alternate-names "Operadores Cor. 10.7, x |-> dim H(x) is a dimension function, the level sets X_n are measurable")
  (lookup-keys "dimension function" "hilbert dimension" "measurable hilbert bundle" "level sets")
  (by claude))

;; (by claude)
(theorem orthoframe-of-pre-orthoframe
  (type "proposition")
  (alternate-names "Operadores 10.1, the counting reorder of a pre-orthoframe" "an orthoframe with the same generated sections")
  (lookup-keys "orthoframe" "pre-orthoframe" "reorder" "zeros last" "generating sequence" "sections")
  (by claude))

;; (by claude)
(theorem orthoframe-prop-10-6-ab
  (type "proposition")
  (alternate-names "Operadores Prop. 10.6 (a), (b), family level" "an orthoframe is an orthonormal basis of every fibre")
  (lookup-keys "orthoframe" "orthonormal basis" "fibre" "dimension index" "zeros last")
  (by claude))

;; (by claude)
(theorem orthoframe-prop-10-6-c
  (type "proposition")
  (alternate-names "Operadores Prop. 10.6 (c), family level" "measurable coefficients give a generated section")
  (lookup-keys "orthoframe" "generated sections" "measurable coefficients" "sections")
  (by claude))

;; (by claude)
(theorem mhb-orthoframe-exists
  (type "proposition")
  (alternate-names "Operadores Prop. 10.6, every measurable Hilbert bundle has an orthoframe")
  (lookup-keys "orthoframe" "measurable hilbert bundle" "existence" "orthonormal frame")
  (by claude))

;; (by claude)
(theorem mhb-orthoframe-onb
  (type "proposition")
  (alternate-names "Operadores Prop. 10.6 (a), (b)" "an orthoframe of a bundle is an orthonormal basis of every fibre")
  (lookup-keys "orthoframe" "measurable hilbert bundle" "orthonormal basis" "fibre" "dimension index")
  (by claude))

;; (by claude)
(theorem mhb-orthoframe-sections
  (type "proposition")
  (alternate-names "Operadores Prop. 10.6 (c)" "a section with measurable coefficients in an orthoframe is measurable")
  (lookup-keys "orthoframe" "measurable hilbert bundle" "measurable section" "coefficients")
  (by claude))

;; (by claude)
(theorem dim-is-hilbert-dim
  (type "proposition")
  (alternate-names "dim v, the Hilbert dimension of a separable Hilbert space, is its Hilbert dimension")
  (lookup-keys "hilbert dimension" "dim" "separable" "hilbert space" "orthonormal basis")
  (by claude))

;; (by claude)
(theorem dim-of-hilbert-dim
  (type "proposition")
  (alternate-names "a Hilbert space of Hilbert dimension m has dim v = m")
  (lookup-keys "hilbert dimension" "dim" "hilbert space" "uniqueness")
  (by claude))

;; (by claude)
(theorem mhb-dim-dimension-function
  (type "corollary")
  (alternate-names "Operadores 10.1, x |-> dim H(x) is a dimension function")
  (lookup-keys "dimension function" "hilbert dimension" "dim" "measurable hilbert bundle" "fibre")
  (by claude))

;; (by claude)
(theorem mhb-dim-esum
  (type "corollary")
  (alternate-names "Operadores Cor. 10.7, dim H(x) = sum_k <e_k(x)|e_k(x)>")
  (lookup-keys "pre-orthoframe" "hilbert dimension" "dim" "measurable hilbert bundle" "fibre")
  (by claude))

;; (by claude)
(theorem mhb-orthoframe-nonzero-dim
  (type "proposition")
  (alternate-names "Operadores Prop. 10.6 (a), (b), e_j(x) /= 0 iff j < dim H(x)")
  (lookup-keys "orthoframe" "hilbert dimension" "dim" "measurable hilbert bundle" "zeros last")
  (by claude))

;; (by claude)
(theorem mhb-dim-level-measurable
  (type "corollary")
  (alternate-names "Operadores 10.1, the level sets { x : dim H(x) = n } are measurable")
  (lookup-keys "level sets" "hilbert dimension" "dim" "measurable hilbert bundle" "measurable")
  (by claude))

;; (by claude)
(theorem mhb-of-generating-seq
  (type "proposition")
  (alternate-names "Operadores 10.1, the bundle generated by a sequence of sections" "a total sequence of sections with measurable Gram functions generates a measurable Hilbert bundle")
  (lookup-keys "measurable hilbert bundle" "generating sequence" "generated sections" "total" "gram functions")
  (by claude))

;; (by claude)
(theorem canon-bundle-is-mhb
  (type "proposition")
  (alternate-names "Operadores 10.1, the canonical bundle of a dimension function is a measurable Hilbert bundle")
  (lookup-keys "canonical bundle" "dimension function" "measurable hilbert bundle" "l2")
  (by claude))

;; (by claude)
(theorem canon-frame-orthoframe
  (type "proposition")
  (alternate-names "Operadores 10.1, the unit vectors are an orthoframe of the canonical bundle")
  (lookup-keys "canonical bundle" "orthoframe" "unit vectors" "l2")
  (by claude))

;; (by claude)
(theorem ell2-zero-singleton
  (type "lemma")
  (alternate-names "l2(0) = {0}")
  (lookup-keys "l2" "zero space" "dimension index")
  (by claude))

;; (by claude)
(theorem mhb-trivialization-unitary
  (type "corollary")
  (alternate-names "Operadores Cor. 10.8" "a measurable Hilbert bundle is unitarily equivalent to the canonical bundle of its dimension function")
  (lookup-keys "measurable hilbert bundle" "canonical bundle" "unitary homomorphism" "orthoframe" "dimension function" "riesz-fischer")
  (by claude))

;; (by claude)
(theorem mhb-trivialization-inverse-unitary
  (type "corollary")
  (alternate-names "Operadores Cor. 10.8, the inverse" "the synthesis maps give a unitary homomorphism from the canonical bundle")
  (lookup-keys "measurable hilbert bundle" "canonical bundle" "unitary homomorphism" "synthesis" "orthoframe")
  (by claude))

;; (by claude)
(theorem mhb-structure-exists-iff
  (type "observation")
  (alternate-names "Operadores 10.1, the remark of s.1 (a)" "a family of separable Hilbert spaces carries a bundle structure iff its dimension level sets are measurable")
  (lookup-keys "measurable hilbert bundle" "separable" "hilbert dimension" "level sets" "measurable structure")
  (by claude))

;; (by claude)
(theorem meas-fn-ring-is-commutative-ring
  (type "proposition")
  (alternate-names "the complex measurable functions on a measurable space form a commutative ring" "M(X) is a commutative ring")
  (lookup-keys "measurable functions" "commutative ring" "pointwise operations" "measurable space")
  (by claude))

;; (by claude)
(theorem sect-module-is-module
  (type "proposition")
  (alternate-names "the measurable sections of a measurable Hilbert bundle form a module over M(X)")
  (lookup-keys "measurable hilbert bundle" "measurable sections" "module" "measurable functions")
  (by claude))

;; (by claude)
(theorem sect-module-hilbert-module-bundle
  (type "proposition")
  (alternate-names "a measurable Hilbert bundle is a Hilbert module bundle under evaluation")
  (lookup-keys "measurable hilbert bundle" "module" "evaluation" "sections")
  (by claude))

;; (by claude)
(theorem module-bundle-is-mhb
  (type "proposition")
  (alternate-names "the image of a Hilbert module bundle is a measurable Hilbert bundle (Operadores Def. 10.1)")
  (lookup-keys "measurable hilbert bundle" "module" "evaluation" "image")
  (by claude))

;; (by claude)
(theorem module-bundle-ev-map-iso
  (type "theorem")
  (alternate-names "a Hilbert module bundle is isomorphic to the module of measurable sections of its image")
  (lookup-keys "measurable hilbert bundle" "module isomorphism" "evaluation" "sections")
  (by claude))

;; (by claude)
(theorem module-bundles-same-image-isomorphic
  (type "corollary")
  (alternate-names "Def. 10.1 determines a Hilbert module bundle up to isomorphism")
  (lookup-keys "measurable hilbert bundle" "module isomorphism" "uniqueness")
  (by claude))

;; (by claude)
(theorem mhb-hom-iff-module-hom
  (type "theorem")
  (alternate-names "the arrows of measurable Hilbert bundles are the bounded module homomorphisms of their section modules")
  (lookup-keys "measurable hilbert bundle" "homomorphism" "module homomorphism" "measurable bound")
  (by claude))

;; (by claude)
(theorem mhb-hom-sect-apply-arrow
  (type "proposition")
  (alternate-names "a family of fibre operators with a measurable norm bound acts on sections as an arrow of bundles")
  (lookup-keys "measurable hilbert bundle" "homomorphism" "fibre operators" "sections" "measurable bound")
  (by claude))

;; (by claude)
(theorem mhb-unitary-hom-sect-apply-arrow
  (type "corollary")
  (alternate-names "a unitary homomorphism of measurable Hilbert bundles acts on sections as an arrow of bundles")
  (lookup-keys "measurable hilbert bundle" "unitary" "fibre operators" "sections")
  (by claude))

;; (by claude)
(theorem orth01-coef-esum-finite
  (type "lemma")
  (alternate-names "Bessel's inequality for a family of orthogonal vectors of square norm 0 or 1")
  (lookup-keys "inner product" "orthogonal family" "Bessel" "square-summable")
  (by claude))

;; (by claude)
(theorem padded-onb-coef-vector
  (type "lemma")
  (alternate-names "Riesz-Fischer for a padded orthonormal basis over the naturals")
  (lookup-keys "hilbert space" "orthonormal basis" "Riesz-Fischer" "square-summable")
  (by claude))

;; (by claude)
(theorem mhb-fibre-vector-section
  (type "proposition")
  (alternate-names "every vector of a fibre of a measurable Hilbert bundle is the value of a measurable section")
  (lookup-keys "measurable hilbert bundle" "sections" "fibre" "orthoframe")
  (by claude))

;; (by claude)
(theorem mhb-arrow-value-local
  (type "lemma")
  (alternate-names "an arrow of measurable Hilbert bundles acts fibre by fibre")
  (lookup-keys "measurable hilbert bundle" "homomorphism" "sections" "fibre")
  (by claude))

;; (by claude)
(theorem mhb-hom-family-unique
  (type "proposition")
  (alternate-names "the family of fibre operators of an arrow of measurable Hilbert bundles is unique")
  (lookup-keys "measurable hilbert bundle" "homomorphism" "fibre operators" "uniqueness")
  (by claude))

;; (by claude)
(theorem mhb-arrow-is-sect-apply
  (type "theorem")
  (alternate-names "every arrow of measurable Hilbert bundles is given by a homomorphism, a family of fibre operators")
  (lookup-keys "measurable hilbert bundle" "homomorphism" "fibre operators" "sections")
  (by claude))

;; (by claude)
(theorem mhb-unitary-hom-iff-arrow
  (type "theorem")
  (alternate-names "a homomorphism of measurable Hilbert bundles is unitary in every fibre iff its arrow is unitary")
  (lookup-keys "measurable hilbert bundle" "unitary" "fibre operators" "sections")
  (by claude))

;; (by claude)
(theorem hom-module-conjugate-iff
  (type "lemma")
  (alternate-names "conjugation by module isomorphisms preserves and reflects module homomorphisms")
  (lookup-keys "module" "module isomorphism" "module homomorphism" "conjugation")
  (by claude))

;; (by claude)
(theorem hilbert-module-hom-iff-bundle-arrow
  (type "theorem")
  (alternate-names "the homomorphisms of Hilbert module bundles are the arrows between their measurable Hilbert bundle images")
  (lookup-keys "measurable hilbert bundle" "module" "module homomorphism" "evaluation" "image")
  (by claude))

;; (by claude)
(theorem cips-norm-sub-triangle
  (type "lemma")
  (alternate-names "triangle inequality for differences in a complex inner product space")
  (lookup-keys "inner product" "norm" "triangle inequality")
  (by claude))

;; (by claude)
(theorem padded-onb-rational-span-dense
  (type "lemma")
  (alternate-names "finite combinations of a countable orthonormal basis with coefficients from a dense sequence of complex numbers are dense")
  (lookup-keys "hilbert space" "orthonormal basis" "dense" "finite sums")
  (by claude))

;; (by claude)
(theorem opnorm-rational-span-witness
  (type "lemma")
  (alternate-names "the operator norm is approached on finite combinations of a countable orthonormal basis")
  (lookup-keys "bounded operator" "operator norm" "orthonormal basis" "dense")
  (by claude))

;; (by claude)
(theorem mhb-frame-rational-section
  (type "lemma")
  (alternate-names "finite combinations of a sequence of measurable sections with constant coefficients are measurable sections")
  (lookup-keys "measurable hilbert bundle" "sections" "finite sums" "orthoframe")
  (by claude))

;; (by claude)
(theorem mhb-hom-norm-measurable
  (type "theorem")
  (alternate-names "the operator norm of a homomorphism of measurable Hilbert bundles is a measurable function of the point")
  (lookup-keys "measurable hilbert bundle" "homomorphism" "operator norm" "measurable function")
  (by claude))

;; (by claude)
(theorem mhb-hom-sect-apply-is-arrow
  (type "theorem")
  (alternate-names "a homomorphism of measurable Hilbert bundles acts on sections as an arrow of bundles")
  (lookup-keys "measurable hilbert bundle" "homomorphism" "fibre operators" "sections")
  (by claude))

;; (by claude)
(theorem mhb-unitary-hom-inverse
  (type "proposition")
  (alternate-names "Operadores Example 10.5, the inverse of a unitary homomorphism" "x |-> T(x)* is a unitary homomorphism")
  (lookup-keys "measurable hilbert bundle" "homomorphism" "unitary" "inverse" "adjoint")
  (by claude))

;; (by claude)
(theorem mhb-unitary-hom-comp
  (type "lemma")
  (alternate-names "Operadores Example 10.5, the composite of unitary homomorphisms")
  (lookup-keys "measurable hilbert bundle" "homomorphism" "unitary" "composition")
  (by claude))

;; (by claude)
(theorem mhb-structures-equal-iff
  (type "proposition")
  (alternate-names "Operadores 10.1, remark (b) 2" "two structures on one family are equal iff the change-of-frame coefficients are measurable")
  (lookup-keys "measurable hilbert bundle" "orthoframe" "change of frame" "measurable function")
  (by claude))

;; (by claude)
(theorem mhb-frame-change-expansion
  (type "lemma")
  (alternate-names "Operadores 10.1, remark (b) 1, the expansion of one orthoframe in another")
  (lookup-keys "measurable hilbert bundle" "orthoframe" "change of frame" "orthonormal basis")
  (by claude))

;; (by claude)
(theorem mhb-frame-change-unitary
  (type "proposition")
  (alternate-names "Operadores 10.1, remark (b) 1" "the change-of-frame matrix is unitary: orthonormal columns and rows")
  (lookup-keys "measurable hilbert bundle" "orthoframe" "change of frame" "unitary matrix")
  (by claude))

;; (by claude)
(theorem mhb-unitary-image-eq-iff
  (type "proposition")
  (alternate-names "Operadores 10.1, remark (c)" "T . Gamma = Gamma iff T is a homomorphism of (H, Gamma) to itself")
  (lookup-keys "measurable hilbert bundle" "unitary" "homomorphism" "measurable sections")
  (by claude))

;; (by claude)
(theorem mhb-unitary-image-is-mhb
  (type "proposition")
  (alternate-names "Operadores 10.1, remark (c), T . Gamma is a structure on the family H")
  (lookup-keys "measurable hilbert bundle" "unitary" "measurable sections" "generating sequence")
  (by claude))

;; (by claude)
(theorem mhb-unitary-image-hom
  (type "proposition")
  (alternate-names "Operadores 10.1, remark (c), T is a unitary homomorphism of (H, Gamma) onto (H, T . Gamma)")
  (lookup-keys "measurable hilbert bundle" "unitary" "homomorphism")
  (by claude))

;; (by claude)
(theorem hsd-coord-vec-in
  (type "lemma")
  (alternate-names "the family with v in coordinate j and 0 elsewhere is a vector of the Hilbert sum")
  (lookup-keys "hilbert sum" "coordinate vector")
  (by claude))

;; (by claude)
(theorem hsd-coord-vec-ip-left
  (type "lemma")
  (alternate-names "the inner product of the coordinate-j vector of v with w is <v | w(j)>")
  (lookup-keys "hilbert sum" "coordinate vector" "inner product")
  (by claude))

;; (by claude)
(theorem hsd-coord-vec-ip-right
  (type "lemma")
  (alternate-names "the inner product of w with the coordinate-j vector of v is <w(j) | v>")
  (lookup-keys "hilbert sum" "coordinate vector" "inner product")
  (by claude))

;; (by claude)
(theorem mhb-dsum-component-section
  (type "lemma")
  (alternate-names "Operadores 10.1, Ex. 10.5, the coordinate i of a section of the direct sum is a section of H_i")
  (lookup-keys "measurable hilbert bundle" "direct sum" "sections")
  (by claude))

;; (by claude)
(theorem mhb-dsum-is-mhb
  (type "proposition")
  (alternate-names "Operadores 10.1, Ex. 10.5, the direct sum of a countable family of measurable Hilbert bundles is a measurable Hilbert bundle")
  (lookup-keys "measurable hilbert bundle" "direct sum" "generating sequence")
  (by claude))

;; (by claude)
(theorem mhb-dsum-proj-hom
  (type "proposition")
  (alternate-names "Operadores 10.1, Ex. 10.5, the coordinate projections of the direct sum are homomorphisms")
  (lookup-keys "measurable hilbert bundle" "direct sum" "projection" "homomorphism")
  (by claude))

;; (by claude)
(theorem mhb-dsum-incl-hom
  (type "proposition")
  (alternate-names "Operadores 10.1, Ex. 10.5, the coordinate inclusions into the direct sum are homomorphisms")
  (lookup-keys "measurable hilbert bundle" "direct sum" "inclusion" "homomorphism")
  (by claude))

;; (by claude)
(theorem sigma-algebra-trivial
  (type "lemma")
  (alternate-names "{0, X} is a sigma-algebra on X")
  (lookup-keys "sigma-algebra" "trivial sigma-algebra")
  (by claude))

;; (by claude)
(theorem bop-scale-unimodular-unitary
  (type "lemma")
  (alternate-names "multiplication by a scalar of modulus 1 is a unitary operator")
  (lookup-keys "unitary" "scalar multiple" "modulus one")
  (by claude))

;; (by claude)
(theorem cm-sign-fn-set-measurable
  (type "lemma")
  (alternate-names "the function 1 on A and -1 off A is measurable only if A is measurable")
  (lookup-keys "measurable function" "sign function" "measurable set")
  (by claude))

;; (by claude)
(theorem mhb-line-bundle-is-mhb
  (type "proposition")
  (alternate-names "the constant line bundle C over (X, A) with the measurable functions as sections is a measurable Hilbert bundle")
  (lookup-keys "measurable hilbert bundle" "line bundle" "ell2")
  (by claude))

;; (by claude)
(theorem mhb-line-bundle-twist-hom
  (type "proposition")
  (alternate-names "Operadores 10.1, remark (c), example: for g of modulus 1, g Gamma is a structure on the family C and multiplication by g a unitary homomorphism onto it")
  (lookup-keys "measurable hilbert bundle" "unitary" "homomorphism" "line bundle")
  (by claude))

;; (by claude)
(theorem mhb-line-bundle-twist-differs
  (type "proposition")
  (alternate-names "Operadores 10.1, remark (c), example: for g of modulus 1 and not measurable, g Gamma is not Gamma")
  (lookup-keys "measurable hilbert bundle" "unitary" "measurable sections" "line bundle")
  (by claude))

;; (by claude)
(theorem mhb-two-point-example
  (type "proposition")
  (alternate-names "Operadores 10.1, remark (c), example on two points: the structures Gamma and g Gamma on C over {p, q} with the trivial sigma-algebra are distinct and unitarily isomorphic")
  (lookup-keys "measurable hilbert bundle" "example" "two-point space" "trivial sigma-algebra")
  (by claude))

;; (by claude)
(theorem mhb-zero-space-hilbert
  (type "lemma")
  (alternate-names "the zero subspace of a Hilbert space is a Hilbert space")
  (lookup-keys "hilbert space" "zero subspace" "sub-cips")
  (by claude))

;; (by claude)
(theorem mhb-restrict-is-mhb
  (type "proposition")
  (alternate-names "Operadores Example 10.5, the restriction of a bundle to a measurable set is a bundle")
  (lookup-keys "measurable hilbert bundle" "restriction" "generating sequence")
  (by claude))

;; (by claude)
(theorem mhb-hom-restrict
  (type "proposition")
  (alternate-names "Operadores Example 10.5, the restriction of a homomorphism to a measurable set")
  (lookup-keys "measurable hilbert bundle" "homomorphism" "restriction")
  (by claude))

;; (by claude)
(theorem mhb-restrict-msect-scaled
  (type "proposition")
  (alternate-names "Operadores Example 10.5, the sections of the restriction are 1_Y xi")
  (lookup-keys "measurable hilbert bundle" "restriction" "measurable sections" "indicator")
  (by claude))

;; (by claude)
(theorem mhb-restrict-disjoint-orthogonal
  (type "proposition")
  (alternate-names "Operadores Example 10.5, sections of restrictions to disjoint sets are orthogonal")
  (lookup-keys "measurable hilbert bundle" "restriction" "orthogonal" "disjoint")
  (by claude))

;; (by claude)
(theorem mhb-restrict-whole-base
  (type "proposition")
  (alternate-names "Operadores Example 10.5, the restriction to the whole base is the bundle, slot by slot")
  (lookup-keys "measurable hilbert bundle" "restriction")
  (by claude))

;; (by claude)
(theorem mhb-restrict-gen-sections
  (type "lemma")
  (alternate-names "Operadores Example 10.5, 1_Y d generates the sections of the restriction")
  (lookup-keys "measurable hilbert bundle" "restriction" "generating sequence")
  (by claude))

;; (by claude)
(theorem dint-module-is-module
  (type "proposition")
  (alternate-names "Operadores 10.2, the square-integrable measurable sections form a complex module")
  (lookup-keys "direct integral" "measurable hilbert bundle" "square-integrable sections" "module")
  (by claude))

;; (by claude)
(theorem dint-form-is-psd
  (type "proposition")
  (alternate-names "Operadores (10.2), the integral of <phi(x)|psi(x)> is a positive semi-definite hermitian form")
  (lookup-keys "direct integral" "semi-inner product" "hermitian form" "positive semi-definite")
  (by claude))

;; (by claude)
(theorem dint-form-diff-self
  (type "lemma")
  (alternate-names "Operadores 10.2, the form at (s - t, s - t) is the integral of ||s(x) - t(x)||^2")
  (lookup-keys "direct integral" "semi-inner product" "distance")
  (by claude))

;; (by claude)
(theorem dint-diff-integral-zero-iff-ae
  (type "proposition")
  (alternate-names "Operadores 10.2, the integral of ||s(x) - t(x)||^2 vanishes iff s = t almost everywhere")
  (lookup-keys "direct integral" "almost everywhere" "null set" "null vectors")
  (by claude))

;; (by claude)
(theorem dint-ae-setoid-is-qmod-setoid
  (type "proposition")
  (alternate-names "Operadores 10.2, equality almost everywhere is the null-difference relation of the form")
  (lookup-keys "direct integral" "almost everywhere" "quotient" "null space")
  (by claude))

;; (by claude)
(theorem dint-hilbert-vec
  (type "proposition")
  (alternate-names "Operadores 10.2, the vectors of L^2_mu(H(*)) are the classes of sections modulo equality a.e.")
  (lookup-keys "direct integral" "L2" "almost everywhere" "classes")
  (by claude))

;; (by claude)
(theorem dint-hilbert-is-cips
  (type "theorem")
  (alternate-names "Operadores 10.2, L^2_mu(H(*)) is a complex inner product space")
  (lookup-keys "direct integral" "L2" "inner product space" "measurable hilbert bundle")
  (by claude))

;; (by claude)
(theorem dint-class-eq-iff-ae
  (type "proposition")
  (alternate-names "Operadores 10.2, [s] = [t] iff s = t almost everywhere")
  (lookup-keys "direct integral" "almost everywhere" "classes")
  (by claude))

;; (by claude)
(theorem dint-zero-ext-class-indep
  (type "proposition")
  (alternate-names "Operadores 10.2, the class of a section defined off a null set does not depend on the null set")
  (lookup-keys "direct integral" "zero extension" "null set" "almost everywhere" "classes")
  (by claude))

;; (by claude)
(theorem cips-ip-vadd-self-le
  (type "lemma")
  (alternate-names "||a + b||^2 <= 2 ||a||^2 + 2 ||b||^2 in an inner product space")
  (lookup-keys "inner product space" "parallelogram law" "norm" "inequality")
  (by claude))

;; (by claude)
(theorem cips-ip-magnitude-le-sum
  (type "lemma")
  (alternate-names "|<a|b>| <= ||a||^2 + ||b||^2 in an inner product space")
  (lookup-keys "inner product space" "Cauchy-Schwarz" "inequality")
  (by claude))

;; (by claude)
(theorem dint-op-value
  (type "proposition")
  (alternate-names "Operadores 10.2, L^2_mu(T(*))[s] = [T(*) s] for a bounded homomorphism of measurable Hilbert bundles")
  (lookup-keys "direct integral" "measurable hilbert bundle" "bundle homomorphism" "induced operator")
  (by claude))

;; (by claude)
(theorem dint-op-bounded
  (type "proposition")
  (alternate-names "Operadores 10.2, the operator induced by a bundle homomorphism with sup ||T(x)|| <= c is bounded by c")
  (lookup-keys "direct integral" "bundle homomorphism" "bounded operator" "operator norm")
  (by claude))

;; (by claude)
(theorem dint-mult-value
  (type "proposition")
  (alternate-names "Operadores Definition 10.9, M(f)[psi] = [f psi]")
  (lookup-keys "direct integral" "multiplication operator" "multiplication representation" "bounded measurable function")
  (by claude))

;; (by claude)
(theorem dint-mult-bounded
  (type "proposition")
  (alternate-names "Operadores 10.2, M(f) is a bounded operator on L^2_mu(H(*)) for f bounded measurable")
  (lookup-keys "direct integral" "multiplication operator" "bounded operator")
  (by claude))

;; (by claude)
(theorem dint-mult-mul
  (type "proposition")
  (alternate-names "Operadores 10.2, M(fg) = M(f) M(g)")
  (lookup-keys "direct integral" "multiplication representation" "homomorphism")
  (by claude))

;; (by claude)
(theorem dint-mult-adjoint-ip
  (type "proposition")
  (alternate-names "Operadores 10.2, <M(f) x | y> = <x | M(conj f) y>")
  (lookup-keys "direct integral" "multiplication operator" "adjoint" "inner product")
  (by claude))

;; (by claude)
(theorem dint-basic-measure-iff
  (type "corollary")
  (alternate-names "Operadores Corollary 10.13, mu is a basic measure of the multiplication representation iff H(x) /= {0} mu-a.e.")
  (lookup-keys "direct integral" "basic measure" "multiplication representation" "spectral multiplicity")
  (by claude))

;; (by claude)
(theorem dint-hilbert-is-hilbert
  (type "theorem")
  (alternate-names "Operadores 10.2, L^2_mu(H(*)) is a Hilbert space" "direct integral of Hilbert spaces")
  (lookup-keys "direct integral" "L2" "Hilbert space" "measurable hilbert bundle" "completeness")
  (by claude))

;; (by claude)
(theorem dint-mult-adjoint
  (type "proposition")
  (alternate-names "Operadores 10.2, M(f)^* = M(conj f)")
  (lookup-keys "direct integral" "multiplication operator" "adjoint")
  (by claude))

;; (by claude)
(theorem dint-mrep-is-star-hom
  (type "proposition")
  (alternate-names "Operadores Definition 10.9, the multiplication representation of M^b(X) on L^2_mu(H(*)) is a unital *-homomorphism")
  (lookup-keys "direct integral" "multiplication representation" "*-homomorphism" "representation")
  (by claude))

;; (by claude)
(theorem dint-op-unitary
  (type "proposition")
  (alternate-names "Operadores Proposition 10.10, a unitary isomorphism of measurable Hilbert bundles induces a unitary operator of the direct integrals")
  (lookup-keys "direct integral" "measurable hilbert bundle" "unitary operator" "isomorphism of bundles")
  (by claude))

;; (by claude)
(theorem dint-op-id
  (type "proposition")
  (alternate-names "Operadores Proposition 10.10, the identity of the bundle induces the identity of L^2_mu(H(*))")
  (lookup-keys "direct integral" "functoriality" "identity")
  (by claude))

;; (by claude)
(theorem dint-op-comp
  (type "proposition")
  (alternate-names "Operadores Proposition 10.10, the operator induced by a composite of bundle homomorphisms is the composite")
  (lookup-keys "direct integral" "functoriality" "composition")
  (by claude))

;; (by claude)
(theorem dint-op-mult-intertwine
  (type "proposition")
  (alternate-names "Operadores (10.3), L^2_mu(T(*)) M_h(f) = M_k(f) L^2_mu(T(*))")
  (lookup-keys "direct integral" "intertwining operator" "multiplication representation" "equivalence of representations")
  (by claude))

;; (by claude)
(theorem complex-integral-indicator-cc
  (type "lemma")
  (alternate-names "the integral of g 1_A of an integrable complex function g over a measurable set A is a complex number")
  (lookup-keys "complex integral" "indicator function" "integrable function")
  (by claude))

;; (by claude)
(theorem complex-measure-of-indicator-integrals
  (type "proposition")
  (alternate-names "a set function equal to the integral of g 1_A, g complex integrable, is a complex measure")
  (lookup-keys "complex measure" "indefinite integral" "density" "integrable function")
  (by claude))

;; (by claude)
(theorem complex-integral-indicator-measure
  (type "proposition")
  (alternate-names "the indefinite integral A |-> int_A g dmu of an integrable complex function is a complex measure")
  (lookup-keys "complex measure" "indefinite integral" "density" "integrable function")
  (by claude))

;; (by claude)
(theorem dint-spectral-measure-complex
  (type "lemma")
  (alternate-names "Operadores Corollary 10.13, A |-> <M(1_A) xi | eta> is a complex measure on the base of the bundle")
  (lookup-keys "direct integral" "multiplication representation" "spectral measure" "complex measure")
  (by claude))

;; (by claude)
(theorem dint-mrep-is-spectral-homomorphism
  (type "corollary")
  (alternate-names "Operadores Corollary 10.13, the multiplication representation M is a spectral homomorphism of M^b(X) on L^2_mu(H(*))")
  (lookup-keys "direct integral" "multiplication representation" "spectral homomorphism")
  (by claude))

;; (by claude)
(theorem dint-restrict-sect
  (type "lemma")
  (alternate-names "Operadores 10.2, 1_Y psi is a square-integrable measurable section of the restricted bundle 1_Y H(*)")
  (lookup-keys "direct integral" "restriction of a bundle" "square-integrable sections")
  (by claude))

;; (by claude)
(theorem dint-restrict-class-in-hilbert
  (type "lemma")
  (alternate-names "Operadores 10.2, the class of 1_Y psi is a vector of L^2_mu(1_Y H(*))")
  (lookup-keys "direct integral" "restriction of a bundle")
  (by claude))

;; (by claude)
(theorem dint-restrict-class-respects
  (type "lemma")
  (alternate-names "Operadores 10.2, [psi] = [phi] implies [1_Y psi] = [1_Y phi] in L^2_mu(1_Y H(*))")
  (lookup-keys "direct integral" "restriction of a bundle" "almost everywhere")
  (by claude))

;; (by claude)
(theorem dint-restrict-ip
  (type "proposition")
  (alternate-names "Operadores 10.2, <[1_Y psi] | [1_Y phi]> in L^2_mu(1_Y H(*)) is the integral over Y of <psi(x) | phi(x)>")
  (lookup-keys "direct integral" "restriction of a bundle" "inner product" "indefinite integral")
  (by claude))

;; (by claude)
(theorem dint-partition-map-unfold
  (type "lemma")
  (alternate-names "Operadores Proposition 10.11, the partition map as DESCEND of [psi] |-> ([1_{Y_i} psi])_i")
  (lookup-keys "direct integral" "partition" "quotient map")
  (by claude))

;; (by claude)
(theorem dint-partition-rep-map-type
  (type "lemma")
  (alternate-names "Operadores Proposition 10.11, the map on representatives psi |-> ([1_{Y_i} psi])_i is a function")
  (lookup-keys "direct integral" "partition")
  (by claude))

;; (by claude)
(theorem dint-partition-rep-map-respects
  (type "lemma")
  (alternate-names "Operadores Proposition 10.11, the map on representatives respects equality almost everywhere")
  (lookup-keys "direct integral" "partition" "almost everywhere")
  (by claude))

;; (by claude)
(theorem dint-partition-map-type
  (type "proposition")
  (alternate-names "Operadores Proposition 10.11, the partition map is a function on L^2_mu(H(*)) with values families of vectors of the L^2_mu(1_{Y_i} H(*))")
  (lookup-keys "direct integral" "partition" "direct sum")
  (by claude))

;; (by claude)
(theorem dint-partition-map-value
  (type "proposition")
  (alternate-names "Operadores Proposition 10.11, the partition map sends [psi] to ([1_{Y_i} psi])_i")
  (lookup-keys "direct integral" "partition" "direct sum")
  (by claude))

;; (by claude)
(theorem dint-partition-map-component
  (type "lemma")
  (alternate-names "Operadores Proposition 10.11, the i-th component of the image of [psi] under the partition map is [1_{Y_i} psi]")
  (lookup-keys "direct integral" "partition" "direct sum")
  (by claude))

;;; ===== functional-analysis =====
;; (by claude)
(theorem cips-schwarz
  (type "theorem")
  (alternate-names "Cauchy-Schwarz inequality" "Functional analysis 1.8")
  (lookup-keys "inner product" "norm" "inequality")
  (by claude))

;; (by claude)
(theorem cips-minkowski
  (type "theorem")
  (alternate-names "Minkowski inequality" "triangle inequality" "Functional analysis 1.8")
  (lookup-keys "inner product" "norm" "triangle inequality")
  (by claude))

;; (by claude)
(theorem ses-polarization
  (type "proposition")
  (alternate-names "polarization identity" "Functional analysis 1.10")
  (lookup-keys "sesquilinear form" "complex vector space" "diagonal")
  (by claude))

;; (by claude)
(theorem nvs-operations-continuous
  (type "proposition")
  (alternate-names "Functional analysis 1.25")
  (lookup-keys "addition" "scalar multiplication" "norm" "continuity" "real normed space")
  (by claude))

;; (by claude)
(theorem cnvs-operations-continuous
  (type "proposition")
  (alternate-names "Functional analysis 1.25")
  (lookup-keys "addition" "scalar multiplication" "norm" "continuity" "complex normed space")
  (by claude))

;; (by claude)
(theorem frm-add-continuous
  (type "proposition")
  (alternate-names "Functional analysis 1.25")
  (lookup-keys "normed space" "addition" "continuity")
  (by claude))

;; (by claude)
(theorem frm-scal-continuous
  (type "proposition")
  (alternate-names "Functional analysis 1.25")
  (lookup-keys "normed space" "scalar multiplication" "continuity")
  (by claude))

;; (by claude)
(theorem sip-norm-is-norm
  (type "proposition")
  (alternate-names "Functional analysis 1.26")
  (lookup-keys "real inner product space" "inner product norm" "norm")
  (by claude))

;; (by claude)
(theorem sip-ip-continuous
  (type "proposition")
  (alternate-names "Functional analysis 1.26")
  (lookup-keys "real inner product space" "inner product" "continuity")
  (by claude))

;; (by claude)
(theorem cips-ip-continuous
  (type "proposition")
  (alternate-names "Functional analysis 1.26")
  (lookup-keys "pre-hilbert space" "inner product" "continuity")
  (by claude))

;; (by claude)
(theorem ip-normed-ag-is-normed-ag
  (type "proposition")
  (alternate-names "Functional analysis 1.26")
  (lookup-keys "pre-hilbert space" "inner product norm" "norm")
  (by claude))

;; (by claude)
(theorem absolute-summable-implies-summable
  (type "proposition")
  (alternate-names "Functional analysis 1.40")
  (lookup-keys "banach space" "absolutely summable" "summable family")
  (by claude))

;; CHECK: separability and density of C_0(X) separate (cl2d-cont-dense)
;; (by claude)
(theorem cl2d-hilbert-is-hilbert-space
  (type "proposition")
  (alternate-names "Functional analysis 1.44")
  (lookup-keys "l2" "measure space" "hilbert space" "completeness")
  (by claude))

;; (by claude)
(theorem cl2d-cont-dense
  (type "proposition")
  (alternate-names "Functional analysis 1.44")
  (lookup-keys "l2" "continuous functions" "dense")
  (by claude))

;; (by claude)
(theorem nvs-linear-continuity-equivalences
  (type "proposition")
  (alternate-names "Functional analysis 1.52")
  (lookup-keys "linear map" "bounded" "uniformly continuous" "continuous at zero" "real normed space")
  (by claude))

;; (by claude)
(theorem cnvs-linear-continuity-equivalences
  (type "proposition")
  (alternate-names "Functional analysis 1.52")
  (lookup-keys "linear map" "bounded" "uniformly continuous" "continuous at zero" "complex normed space")
  (by claude))

;; (by claude)
(theorem frm-cont-lin-iff-bound
  (type "proposition")
  (alternate-names "Functional analysis 1.52")
  (lookup-keys "linear map" "normed space" "bounded" "continuous")
  (by claude))

;; (by claude)
(theorem nvs-opnorm-is-norm
  (type "proposition")
  (alternate-names "Functional analysis 1.54")
  (lookup-keys "operator norm" "bounded operator" "norm" "real normed space")
  (by claude))

;; (by claude)
(theorem cnvs-opnorm-is-norm
  (type "proposition")
  (alternate-names "Functional analysis 1.54")
  (lookup-keys "operator norm" "bounded operator" "norm" "complex normed space")
  (by claude))

;; CHECK: the real functional case; the general one is nvs- / cnvs-opnorm-is-norm
;; (by claude)
(theorem dual-norm-spec
  (type "proposition")
  (alternate-names "Functional analysis 1.54")
  (lookup-keys "operator norm" "bounded operator" "norm")
  (by claude))

;; (by claude)
(theorem cbop-complete
  (type "proposition")
  (alternate-names "Functional analysis 1.55")
  (lookup-keys "bounded operators" "banach space" "complete")
  (by claude))

;; (by claude)
(theorem nvs-dense-linear-extension
  (type "proposition")
  (alternate-names "BLT theorem" "Functional analysis 1.61")
  (lookup-keys "bounded linear map" "dense subspace" "unique extension" "banach space" "real normed space")
  (by claude))

;; (by claude)
(theorem cnvs-dense-linear-extension
  (type "proposition")
  (alternate-names "BLT theorem" "Functional analysis 1.61")
  (lookup-keys "bounded linear map" "dense subspace" "unique extension" "banach space" "complex normed space")
  (by claude))

;; (by claude)
(theorem baire-category
  (type "theorem")
  (alternate-names "Baire-Hausdorff theorem" "Baire category theorem" "Functional analysis 1.64")
  (lookup-keys "complete metric space" "meager" "nonmeager")
  (by claude))

;; (by claude)
(theorem fspace-closed-graph
  (type "theorem")
  (alternate-names "closed graph theorem" "Topological vector spaces 4.9")
  (lookup-keys "f-space" "complete metrizable" "closed graph" "continuous linear map")
  (by claude))

;; (by claude)
(theorem nvs-closed-graph-theorem
  (type "theorem")
  (alternate-names "closed graph theorem" "Functional analysis 1.69")
  (lookup-keys "banach space" "closed graph" "continuous linear map" "real normed space")
  (by claude))

;; (by claude)
(theorem cnvs-closed-graph-theorem
  (type "theorem")
  (alternate-names "closed graph theorem" "Functional analysis 1.69")
  (lookup-keys "banach space" "closed graph" "continuous linear map" "complex normed space")
  (by claude))

;; CHECK: the Frechet space form; the notes' Banach space form is nvs- / cnvs-closed-graph-theorem
;; (by claude)
(theorem closed-graph-theorem
  (type "theorem")
  (alternate-names "closed graph theorem" "Functional analysis 1.69")
  (lookup-keys "banach space" "closed graph" "continuous linear map")
  (by claude))

;; (by claude)
(theorem fspace-open-mapping
  (type "theorem")
  (alternate-names "open mapping theorem" "Banach-Schauder theorem" "Topological vector spaces 4.7")
  (lookup-keys "f-space" "complete metrizable" "open map" "non-meager range")
  (by claude))

;; (by claude)
(theorem fspace-nonmeager
  (type "observation")
  (alternate-names "Baire category theorem" "Topological vector spaces 4.8")
  (lookup-keys "f-space" "complete metrizable" "meager")
  (by claude))

;; (by claude)
(theorem nvs-open-mapping-theorem
  (type "theorem")
  (alternate-names "open mapping theorem" "Banach-Schauder theorem" "Functional analysis 1.70")
  (lookup-keys "banach space" "surjection" "open map" "real normed space")
  (by claude))

;; (by claude)
(theorem cnvs-open-mapping-theorem
  (type "theorem")
  (alternate-names "open mapping theorem" "Banach-Schauder theorem" "Functional analysis 1.70")
  (lookup-keys "banach space" "surjection" "open map" "complex normed space")
  (by claude))

;; CHECK: the Frechet space form; the notes' Banach space form is nvs- / cnvs-open-mapping-theorem
;; (by claude)
(theorem open-mapping-theorem
  (type "theorem")
  (alternate-names "open mapping theorem" "Banach-Schauder theorem" "Functional analysis 1.70")
  (lookup-keys "banach space" "surjection" "open map")
  (by claude))

;; (by claude)
(theorem nvs-bounded-inverse-theorem
  (type "corollary")
  (alternate-names "bounded inverse theorem" "Functional analysis 1.71")
  (lookup-keys "banach space" "bijection" "continuous inverse" "real normed space")
  (by claude))

;; (by claude)
(theorem cnvs-bounded-inverse-theorem
  (type "corollary")
  (alternate-names "bounded inverse theorem" "Functional analysis 1.71")
  (lookup-keys "banach space" "bijection" "continuous inverse" "complex normed space")
  (by claude))

;; CHECK: the Frechet space form; the notes' Banach space form is nvs- / cnvs-bounded-inverse-theorem
;; (by claude)
(theorem open-mapping-bounded-inverse
  (type "corollary")
  (alternate-names "bounded inverse theorem" "Functional analysis 1.71")
  (lookup-keys "banach space" "bijection" "continuous inverse")
  (by claude))

;; (by claude)
(theorem tvs-uniform-boundedness
  (type "theorem")
  (alternate-names "Banach-Steinhaus theorem" "uniform boundedness principle" "Topological vector spaces 4.15")
  (lookup-keys "topological vector space" "equicontinuous" "pointwise bounded" "non-meager")
  (by claude))

;; (by claude)
(theorem nvs-banach-steinhaus
  (type "theorem")
  (alternate-names "Banach-Steinhaus theorem" "uniform boundedness principle" "Functional analysis 1.72")
  (lookup-keys "pointwise bounded" "operator norm" "banach space" "real normed space")
  (by claude))

;; (by claude)
(theorem cnvs-banach-steinhaus
  (type "theorem")
  (alternate-names "Banach-Steinhaus theorem" "uniform boundedness principle" "Functional analysis 1.72")
  (lookup-keys "pointwise bounded" "operator norm" "banach space" "complex normed space")
  (by claude))

;; CHECK: the Frechet space form; the notes' Banach space form is nvs- / cnvs-banach-steinhaus
;; (by claude)
(theorem frechet-banach-steinhaus
  (type "theorem")
  (alternate-names "Banach-Steinhaus theorem" "uniform boundedness principle" "Functional analysis 1.72")
  (lookup-keys "pointwise bounded" "operator norm" "banach space")
  (by claude))

;; CHECK: hahn-banach as installed is the FINITE-DIMENSIONAL extension, not the norming functional of 1.76
;; (by claude)
(theorem hahn-banach
  (type "corollary")
  (alternate-names "Hahn-Banach theorem" "Functional analysis 1.76")
  (lookup-keys "norming functional" "normed space" "extension")
  (by claude))

;; (by claude)
(theorem norm-one-functional-real
  (type "corollary")
  (alternate-names "Hahn-Banach theorem" "Functional analysis 1.76")
  (lookup-keys "norming functional" "real normed space" "norm one" "dual norm")
  (by claude))

;; (by claude)
(theorem norm-one-functional-complex
  (type "corollary")
  (alternate-names "Hahn-Banach theorem" "Functional analysis 1.76")
  (lookup-keys "norming functional" "complex normed space" "norm one" "dual norm")
  (by claude))

;; (by claude)
(theorem separable-pre-hilbert-countable-basis
  (type "proposition")
  (alternate-names "Functional analysis 2.1")
  (lookup-keys "separable" "orthonormal basis" "countable" "pre-hilbert space" "gram-schmidt")
  (by claude))

;; CHECK: the form for Hilbert spaces; the notes' statement is separable-pre-hilbert-countable-basis
;; (by claude)
(theorem hilbert-separable-iff-countable-basis
  (type "proposition")
  (alternate-names "Functional analysis 2.1")
  (lookup-keys "separable" "orthonormal basis" "countable" "hilbert space")
  (by claude))

;; (by claude)
(theorem bessel-inequality
  (type "proposition")
  (alternate-names "Bessel's inequality" "Functional analysis 2.5")
  (lookup-keys "orthonormal family" "inner product" "inequality")
  (by claude))

;; (by claude)
(theorem hilbert-projection-exists
  (type "proposition")
  (alternate-names "orthogonal projection theorem" "Functional analysis 2.19")
  (lookup-keys "hilbert space" "closed subspace" "orthogonal decomposition" "projection")
  (by claude))

;; (by claude)
(theorem hilbert-decomposition-unique
  (type "proposition")
  (alternate-names "orthogonal projection theorem" "Functional analysis 2.19")
  (lookup-keys "hilbert space" "orthogonal decomposition" "uniqueness")
  (by claude))

;; (by claude)
(theorem hilbert-dense-iff-perp-zero
  (type "corollary")
  (alternate-names "Functional analysis 2.21")
  (lookup-keys "dense subspace" "orthogonal complement" "hilbert space")
  (by claude))

;; (by claude)
(theorem riesz-representation
  (type "theorem")
  (alternate-names "Riesz representation theorem" "Riesz-Frechet theorem" "Functional analysis 2.22")
  (lookup-keys "hilbert space" "dual space" "continuous linear functional")
  (by claude))

;; (by claude)
(theorem riesz-representation-unique
  (type "theorem")
  (alternate-names "Riesz representation theorem" "Functional analysis 2.22")
  (lookup-keys "hilbert space" "dual space" "uniqueness")
  (by claude))

;; (by claude)
(theorem hs-op-compact
  (type "corollary")
  (alternate-names "Functional analysis 3.39")
  (lookup-keys "hilbert-schmidt operator" "compact operator")
  (by claude))

;; (by claude)
(theorem cl2-int-op-norm-bound
  (type "proposition")
  (alternate-names "Functional analysis 3.40")
  (lookup-keys "integral operator" "l2 kernel" "bounded operator")
  (by claude))

;; CHECK: notes print it as Example 8.1
;; (by claude)
(theorem scale-weight-equivalence
  (type "observation")
  (alternate-names "Functional analysis 8.1")
  (lookup-keys "sobolev weight" "equivalent weights" "power")
  (by claude))

;; CHECK: row Obs 8.1; cited as 8.1, confirm
;; (by claude)
(theorem cont-embed-comp
  (type "observation")
  (alternate-names "Functional analysis 8.1")
  (lookup-keys "continuous embedding" "hilbert space" "composition")
  (by claude))

;; CHECK: row 8.1-antidual; cited as 8.1, confirm
;; (by claude)
(theorem antidual-hilbert
  (type "observation")
  (alternate-names "Functional analysis 8.1")
  (lookup-keys "antidual" "hilbert space" "conjugate-linear functional")
  (by claude))

;; (by claude)
(theorem gamma0-seminorm-top
  (type "lemma")
  (alternate-names "Functional analysis 8.4")
  (lookup-keys "seminorm family" "subfamily" "same topology")
  (by claude))

;; CHECK: notes Example 8.12
;; (by claude)
(theorem diff-operator-unif-on-compacta
  (type "theorem")
  (alternate-names "Functional analysis 8.12")
  (lookup-keys "differential operator" "holomorphic functions" "compact convergence" "continuous")
  (by claude))

;; (by claude)
(theorem hilbert-weak-top-tvs
  (type "observation")
  (alternate-names "Functional analysis 8.27")
  (lookup-keys "weak topology" "seminorm" "hilbert space")
  (by claude))

;; CHECK: installed statement is for HILBERT spaces, the notes' 8.29 is for Frechet spaces
;; (by claude)
(theorem hilbert-closed-graph-theorem
  (type "theorem")
  (alternate-names "closed graph theorem" "Functional analysis 8.29")
  (lookup-keys "closed graph" "continuous linear map")
  (by claude))

;; CHECK: installed statement is for HILBERT spaces, the notes' 8.30 (open mapping) is for Frechet spaces
;; (by claude)
(theorem hilbert-bounded-inverse
  (type "theorem")
  (alternate-names "bounded inverse theorem" "Functional analysis 8.30")
  (lookup-keys "bijection" "continuous inverse")
  (by claude))

;; (by claude)
(theorem cpt-sup-seminorms-majorize
  (type "observation")
  (alternate-names "Functional analysis 8.33")
  (lookup-keys "sup seminorm" "compact exhaustion" "metrizable")
  (by claude))

;; (by claude)
(theorem ms-cc-cont-fns-frechet
  (type "proposition")
  (alternate-names "Functional analysis 8.34")
  (lookup-keys "continuous functions" "frechet space" "locally compact" "compact exhaustion")
  (by claude))

;; (by claude)
(theorem weak-star-top-is-seminorm-top
  (type "observation")
  (alternate-names "Functional analysis 8.27")
  (lookup-keys "weak-* topology" "seminorm topology" "dual space")
  (by claude))

;; (by claude)
(theorem weak-top-is-bidual-weak-star-trace
  (type "observation")
  (alternate-names "Functional analysis 8.27")
  (lookup-keys "weak topology" "weak-* topology" "bidual" "seminorm topology")
  (by claude))

;; (by claude)
(theorem cc-weak-star-top-is-seminorm-top
  (type "observation")
  (alternate-names "Functional analysis 8.27")
  (lookup-keys "weak-* topology" "seminorm topology" "dual space" "complex scalars")
  (by claude))

;; (by claude)
(theorem cc-weak-top-is-bidual-weak-star-trace
  (type "observation")
  (alternate-names "Functional analysis 8.27")
  (lookup-keys "weak topology" "weak-* topology" "bidual" "complex scalars")
  (by claude))

;; CHECK: row 8.34 remark
;; (by claude)
(theorem cpt-sup-seminorms-ascoli
  (type "observation")
  (alternate-names "Arzela-Ascoli theorem" "Functional analysis 8.34")
  (lookup-keys "equicontinuous" "pointwise bounded" "compact" "continuous functions")
  (by claude))

;; (by claude)
(theorem cc-montel-relatively-compact
  (type "proposition")
  (alternate-names "Montel's theorem" "Functional analysis 8.36")
  (lookup-keys "holomorphic functions" "bounded set" "relatively compact" "normal family")
  (by claude))

;; CHECK: row has no notes number (ref Hahn-Banach): no citation
;; (by claude)
(theorem hbs-hahn-banach-sublinear
  (type "theorem")
  (alternate-names "Hahn-Banach theorem")
  (lookup-keys "sublinear functional" "linear functional" "extension" "dominated")
  (by claude))

;; CHECK: row from notes-63, no notes number: no citation
;; (by claude)
(theorem rmc-riesz-markov-k
  (type "theorem")
  (alternate-names "Riesz-Markov theorem" "Riesz representation theorem")
  (lookup-keys "positive linear functional" "continuous functions" "compact metric space" "borel measure")
  (by claude))

;;; ===== banach-algebras =====
;; (by claude)
(theorem unitization-is-complex-normed-algebra
  (type "proposition")
  (alternate-names "Unitization" "Banach algebras 1.1")
  (lookup-keys "unitization" "adjoining a unit" "normed algebra")
  (by claude))

;; (by claude)
(theorem neumann-series
  (type "proposition")
  (alternate-names "Neumann series" "Banach algebras 1.3")
  (lookup-keys "banach algebra" "invertible element" "geometric series")
  (by claude))

;; (by claude)
(theorem invertibles-open
  (type "corollary")
  (alternate-names "Banach algebras 1.4")
  (lookup-keys "invertible elements" "open set" "banach algebra")
  (by claude))

;; (by claude)
(theorem maximal-left-ideal-closed
  (type "corollary")
  (alternate-names "Banach algebras 1.5")
  (lookup-keys "maximal ideal" "left ideal" "closed" "banach algebra")
  (by claude))

;; (by claude)
(theorem resolvent-analytic-laurent
  (type "proposition")
  (alternate-names "Banach algebras 1.6")
  (lookup-keys "resolvent" "analytic" "spectrum" "laurent series")
  (by claude))

;; (by claude)
(theorem spectral-radius-limit
  (type "lemma")
  (alternate-names "Fekete's lemma" "Banach algebras 1.7")
  (lookup-keys "spectral radius" "subadditive sequence" "norm of powers")
  (by claude))

;; (by claude)
(theorem fekete-lemma
  (type "lemma")
  (alternate-names "Fekete's lemma" "Banach algebras 1.7")
  (lookup-keys "spectral radius" "subadditive sequence" "norm of powers")
  (by claude))

;; CHECK: states only |z| <= spectral-radius(x) for z in the spectrum; "Gelfand spectral radius formula" fits only if spectral-radius is the lim ||x^n||^(1/n) form
;; (by claude)
(theorem spectrum-in-spectral-radius-disc
  (type "proposition")
  (alternate-names "Gelfand spectral radius formula" "Banach algebras 1.8")
  (lookup-keys "spectral radius" "spectrum" "banach algebra")
  (by claude))

;; (by claude)
(theorem spectrum-nonempty
  (type "proposition")
  (alternate-names "Banach algebras 1.9")
  (lookup-keys "spectrum" "nonempty" "banach algebra")
  (by claude))

;; (by claude)
(theorem gelfand-mazur
  (type "theorem")
  (alternate-names "Gelfand-Mazur theorem" "Banach algebras 1.10")
  (lookup-keys "division algebra" "field" "banach algebra" "complex numbers")
  (by claude))

;; (by claude)
(theorem maximal-quotient-field
  (type "corollary")
  (alternate-names "Banach algebras 1.11")
  (lookup-keys "maximal ideal" "quotient algebra" "commutative banach algebra" "complex numbers")
  (by claude))

;; (by claude)
(theorem characters-closed-in-product
  (type "proposition")
  (alternate-names "Banach algebras 1.14")
  (lookup-keys "character" "maximal ideal space" "weak-* topology" "compact")
  (by claude))

;; (by claude)
(theorem gelfand-space-compact
  (type "proposition")
  (alternate-names "Banach algebras 1.14")
  (lookup-keys "character" "maximal ideal space" "weak-* topology" "compact")
  (by claude))

;; (by claude)
(theorem gelfand-transform-alg-hom
  (type "proposition")
  (alternate-names "Gelfand transform" "Banach algebras 1.15")
  (lookup-keys "gelfand transform" "algebra homomorphism" "operator norm")
  (by claude))

;; (by claude)
(theorem gelfand-transform-norm-one
  (type "proposition")
  (alternate-names "Gelfand transform" "Banach algebras 1.15")
  (lookup-keys "gelfand transform" "algebra homomorphism" "operator norm")
  (by claude))

;; (by claude)
(theorem gelfand-range-spectrum
  (type "proposition")
  (alternate-names "Banach algebras 1.16")
  (lookup-keys "gelfand transform" "spectrum" "spectral radius" "sup norm")
  (by claude))

;; (by claude)
(theorem gelfand-sup-spectral-radius
  (type "proposition")
  (alternate-names "Banach algebras 1.16")
  (lookup-keys "gelfand transform" "spectrum" "spectral radius" "sup norm")
  (by claude))

;; (by claude)
(theorem unitization-is-involutive-banach-algebra
  (type "proposition")
  (alternate-names "Banach algebras 1.18")
  (lookup-keys "unitization" "involution" "banach algebra")
  (by claude))

;; (by claude)
(theorem unitization-cstar-norm-exists
  (type "proposition")
  (alternate-names "Banach algebras 1.19")
  (lookup-keys "unitization" "c*-algebra" "c*-norm")
  (by claude))

;; (by claude)
(theorem unitization-cstar-norm-unique
  (type "proposition")
  (alternate-names "Banach algebras 1.19")
  (lookup-keys "unitization" "c*-algebra" "c*-norm")
  (by claude))

;; (by claude)
(theorem bh-algebra-unital-c-star
  (type "observation")
  (alternate-names "Banach algebras 1.20")
  (lookup-keys "bounded operators" "hilbert space" "c*-algebra" "adjoint")
  (by claude))

;; (by claude)
(theorem character-preserves-involution
  (type "proposition")
  (alternate-names "Banach algebras 1.22")
  (lookup-keys "character" "involution" "commutative c*-algebra")
  (by claude))

;; (by claude)
(theorem gelfand-star-iso
  (type "theorem")
  (alternate-names "Commutative Gelfand-Naimark theorem" "Gelfand-Naimark theorem" "Banach algebras 1.23")
  (lookup-keys "commutative c*-algebra" "gelfand transform" "continuous functions" "isometric isomorphism")
  (by claude))

;; (by claude)
(theorem cstar-hom-contractive
  (type "corollary")
  (alternate-names "Banach algebras 1.24")
  (lookup-keys "*-homomorphism" "c*-algebra" "contractive" "norm one")
  (by claude))

;; (by claude)
(theorem cstar-hom-norm-one
  (type "corollary")
  (alternate-names "Banach algebras 1.24")
  (lookup-keys "*-homomorphism" "c*-algebra" "contractive" "norm one")
  (by claude))

;; (by claude)
(theorem cstar-norm-unique
  (type "corollary")
  (alternate-names "Banach algebras 1.25")
  (lookup-keys "c*-norm" "uniqueness" "involutive algebra")
  (by claude))

;; (by claude)
(theorem dual-map-continuous
  (type "proposition")
  (alternate-names "Banach algebras 1.26")
  (lookup-keys "gelfand space" "dual map" "continuous" "*-homomorphism")
  (by claude))

;; (by claude)
(theorem dual-pull-unique
  (type "proposition")
  (alternate-names "Banach algebras 1.28")
  (lookup-keys "gelfand space" "continuous map" "*-homomorphism" "duality")
  (by claude))

;; (by claude)
(theorem spectral-permanence
  (type "proposition")
  (alternate-names "Spectral permanence" "Banach algebras 1.29")
  (lookup-keys "spectrum" "c*-subalgebra" "spectral permanence")
  (by claude))

;; (by claude)
(theorem cfc-n-star-hom
  (type "proposition")
  (alternate-names "Continuous functional calculus" "Banach algebras 1.31")
  (lookup-keys "functional calculus" "normal element" "c*-algebra" "continuous functions")
  (by claude))

;; (by claude)
(theorem cfc-n-unique
  (type "proposition")
  (alternate-names "Continuous functional calculus" "Banach algebras 1.31")
  (lookup-keys "functional calculus" "normal element" "c*-algebra" "continuous functions")
  (by claude))

;; (by claude)
(theorem binom-half-abs-converges
  (type "lemma")
  (alternate-names "Banach algebras 1.32")
  (lookup-keys "binomial series" "square root" "absolute convergence")
  (by claude))

;; (by claude)
(theorem binom-sqrt-series
  (type "proposition")
  (alternate-names "Banach algebras 1.33")
  (lookup-keys "square root" "binomial series" "banach algebra" "self-adjoint")
  (by claude))

;; (by claude)
(theorem order-unit-exists
  (type "proposition")
  (alternate-names "Banach algebras 1.36")
  (lookup-keys "order unit" "self-adjoint part" "positive cone")
  (by claude))

;; (by claude)
(theorem ccont-positive-iff-nonneg
  (type "proposition")
  (alternate-names "Banach algebras 1.37")
  (lookup-keys "continuous functions" "positive" "pointwise order")
  (by claude))

;; (by claude)
(theorem pos-cone-sa-squares
  (type "proposition")
  (alternate-names "Kelley-Vaught theorem" "Banach algebras 1.38")
  (lookup-keys "positive cone" "squares" "self-adjoint" "c*-algebra")
  (by claude))

;; (by claude)
(theorem one-minus-sa-square
  (type "lemma")
  (alternate-names "Banach algebras 1.39")
  (lookup-keys "square root" "self-adjoint" "positive element" "norm")
  (by claude))

;; (by claude)
(theorem pos-norm-test-sq
  (type "lemma")
  (alternate-names "Banach algebras 1.40")
  (lookup-keys "positive element" "norm test" "self-adjoint" "c*-algebra")
  (by claude))

;; (by claude)
(theorem spectrum-mul-commute-off-zero
  (type "lemma")
  (alternate-names "Jacobson's lemma" "Banach algebras 1.41")
  (lookup-keys "spectrum" "product" "nonzero spectrum")
  (by claude))

;; (by claude)
(theorem norm-monotone
  (type "proposition")
  (alternate-names "Banach algebras 1.43")
  (lookup-keys "positive element" "norm" "order" "c*-algebra")
  (by claude))

;; (by claude)
(theorem left-ideal-approximate-identity
  (type "proposition")
  (alternate-names "Banach algebras 1.47")
  (lookup-keys "approximate identity" "left ideal" "c*-algebra")
  (by claude))

;; (by claude)
(theorem closed-ideal-self-adjoint
  (type "corollary")
  (alternate-names "Banach algebras 1.49")
  (lookup-keys "closed ideal" "two-sided ideal" "self-adjoint" "c*-algebra")
  (by claude))

;; (by claude)
(theorem left-ideal-positive-generation
  (type "corollary")
  (alternate-names "Banach algebras 1.50")
  (lookup-keys "left ideal" "positive element" "c*-algebra" "generators")
  (by claude))

;; (by claude)
(theorem proj-op-is-orthogonal-projection
  (type "theorem")
  (alternate-names "Hilbert projection theorem" "Banach algebras 1.53")
  (lookup-keys "hilbert space" "orthogonal projection" "closed subspace" "best approximation")
  (by claude))

;; (by claude)
(theorem proj-op-unique
  (type "theorem")
  (alternate-names "Hilbert projection theorem" "Banach algebras 1.53")
  (lookup-keys "hilbert space" "orthogonal projection" "closed subspace" "best approximation")
  (by claude))

;; (by claude)
(theorem projection-op-is-proj-op-of-range
  (type "proposition")
  (alternate-names "Banach algebras 1.55")
  (lookup-keys "projection" "self-adjoint" "idempotent" "closed subspace")
  (by claude))

;; (by claude)
(theorem rep-direct-sum-of-cyclic
  (type "proposition")
  (alternate-names "Banach algebras 1.60")
  (lookup-keys "representation" "cyclic vector" "direct sum")
  (by claude))

;; (by claude)
(theorem spectral-integral
  (type "proposition")
  (alternate-names "Banach algebras 1.63")
  (lookup-keys "spectral homomorphism" "spectral measure" "integral")
  (by claude))

;; CHECK: partial row; uniqueness half (spectral-hom-unique-continuous) is stated separately and existence named for the metric case only
;; (by claude)
(theorem spectral-extension-exists-metric
  (type "proposition")
  (alternate-names "Banach algebras 1.64")
  (lookup-keys "spectral homomorphism" "representation" "continuous functions" "bounded measurable functions")
  (by claude))

;; (by claude)
(theorem spectral-commutant-iff
  (type "proposition")
  (alternate-names "Banach algebras 1.65")
  (lookup-keys "commutant" "spectral homomorphism" "bounded measurable functions")
  (by claude))

;; (by claude)
(theorem borel-calculus-exists
  (type "proposition")
  (alternate-names "Borel functional calculus" "Banach algebras 1.66")
  (lookup-keys "functional calculus" "normal operator" "borel functions" "spectral homomorphism")
  (by claude))

;; (by claude)
(theorem borel-calculus-unique
  (type "proposition")
  (alternate-names "Borel functional calculus" "Banach algebras 1.66")
  (lookup-keys "functional calculus" "normal operator" "borel functions" "spectral homomorphism")
  (by claude))

;; (by claude)
(theorem borel-calculus-commutant-iff
  (type "corollary")
  (alternate-names "Banach algebras 1.67")
  (lookup-keys "commutant" "normal operator" "borel functional calculus")
  (by claude))

;; (by claude)
(theorem borel-commutant-projections-iff
  (type "corollary")
  (alternate-names "Banach algebras 1.68")
  (lookup-keys "commutant" "spectral projection" "normal operator")
  (by claude))

;; (by claude)
(theorem partial-isometry-iff-adjoint-square-projection
  (type "proposition")
  (alternate-names "Banach algebras 2.1")
  (lookup-keys "partial isometry" "projection" "adjoint")
  (by claude))

;; (by claude)
(theorem partial-isometry-support-projection
  (type "corollary")
  (alternate-names "Banach algebras 2.4")
  (lookup-keys "partial isometry" "support projection" "range projection")
  (by claude))

;; (by claude)
(theorem partial-isometry-range-projection
  (type "corollary")
  (alternate-names "Banach algebras 2.4")
  (lookup-keys "partial isometry" "support projection" "range projection")
  (by claude))

;; (by claude)
(theorem hs-sum-basis-independent
  (type "proposition")
  (alternate-names "Banach algebras 2.5")
  (lookup-keys "hilbert-schmidt operator" "orthonormal basis" "basis independence")
  (by claude))

;; (by claude)
(theorem hs-cips-is-cips
  (type "proposition")
  (alternate-names "Banach algebras 2.7")
  (lookup-keys "hilbert-schmidt operator" "inner product" "hilbert-schmidt norm")
  (by claude))

;; (by claude)
(theorem hs-comp-left
  (type "proposition")
  (alternate-names "Banach algebras 2.9")
  (lookup-keys "hilbert-schmidt operator" "two-sided ideal" "bounded operators")
  (by claude))

;; (by claude)
(theorem hs-comp-right
  (type "proposition")
  (alternate-names "Banach algebras 2.9")
  (lookup-keys "hilbert-schmidt operator" "two-sided ideal" "bounded operators")
  (by claude))

;; (by claude)
(theorem hs-opnorm-le
  (type "proposition")
  (alternate-names "Banach algebras 2.10")
  (lookup-keys "hilbert-schmidt norm" "operator norm" "inequality")
  (by claude))

;; (by claude)
(theorem hs-sum-compact-sa
  (type "proposition")
  (alternate-names "Banach algebras 2.11")
  (lookup-keys "hilbert-schmidt norm" "compact operator" "self-adjoint" "eigenvalues")
  (by claude))

;; (by claude)
(theorem op-trace-sums
  (type "lemma")
  (alternate-names "Banach algebras 2.15")
  (lookup-keys "trace" "trace class" "orthonormal basis")
  (by claude))

;; (by claude)
(theorem op-trace-add
  (type "corollary")
  (alternate-names "Banach algebras 2.17")
  (lookup-keys "trace" "additivity" "trace class")
  (by claude))

;; (by claude)
(theorem trace-class-comp-left
  (type "proposition")
  (alternate-names "Banach algebras 2.18")
  (lookup-keys "trace class" "two-sided ideal" "bounded operators")
  (by claude))

;; (by claude)
(theorem trace-class-comp-right
  (type "proposition")
  (alternate-names "Banach algebras 2.18")
  (lookup-keys "trace class" "two-sided ideal" "bounded operators")
  (by claude))

;; (by claude)
(theorem op-trace-comm
  (type "proposition")
  (alternate-names "Banach algebras 2.19")
  (lookup-keys "trace" "hilbert-schmidt operator" "commutativity of trace")
  (by claude))

;; (by claude)
(theorem op-trace-comm-bounded
  (type "proposition")
  (alternate-names "Banach algebras 2.20")
  (lookup-keys "trace" "trace class" "commutativity of trace")
  (by claude))

;; (by claude)
(theorem trace-pairing-nondeg-left
  (type "proposition")
  (alternate-names "Banach algebras 2.22")
  (lookup-keys "trace pairing" "trace class" "duality" "non-degenerate")
  (by claude))

;; (by claude)
(theorem trace-pairing-nondeg-right
  (type "proposition")
  (alternate-names "Banach algebras 2.22")
  (lookup-keys "trace pairing" "trace class" "duality" "non-degenerate")
  (by claude))

;; (by claude)
(theorem trace-class-adjoint
  (type "proposition")
  (alternate-names "Banach algebras 2.23")
  (lookup-keys "trace class" "adjoint" "trace")
  (by claude))

;; (by claude)
(theorem op-trace-adjoint
  (type "proposition")
  (alternate-names "Banach algebras 2.23")
  (lookup-keys "trace class" "adjoint" "trace")
  (by claude))

;; (by claude)
(theorem graph-adjoint-via-j
  (type "proposition")
  (alternate-names "Banach algebras 3.3")
  (lookup-keys "adjoint" "graph" "unbounded operator")
  (by claude))

;; (by claude)
(theorem graph-closure-double-adjoint
  (type "proposition")
  (alternate-names "Banach algebras 3.4")
  (lookup-keys "adjoint" "closable operator" "closure" "dense domain")
  (by claude))

;; (by claude)
(theorem closable-iff-adjoint-dense
  (type "proposition")
  (alternate-names "Banach algebras 3.4")
  (lookup-keys "adjoint" "closable operator" "closure" "dense domain")
  (by claude))

;; (by claude)
(theorem inverse-closable-iff-adjoint-dense-range
  (type "corollary")
  (alternate-names "Banach algebras 3.5")
  (lookup-keys "inverse" "adjoint" "dense range" "closable operator")
  (by claude))

;; (by claude)
(theorem cayley-symmetric-iff-isometric
  (type "proposition")
  (alternate-names "Banach algebras 3.9")
  (lookup-keys "cayley transform" "symmetric operator" "isometry")
  (by claude))

;; (by claude)
(theorem cayley-of-adjoint
  (type "proposition")
  (alternate-names "Banach algebras 3.11")
  (lookup-keys "cayley transform" "adjoint" "graph")
  (by claude))

;; (by claude)
(theorem self-adjoint-iff-cayley-unitary
  (type "corollary")
  (alternate-names "Banach algebras 3.12")
  (lookup-keys "cayley transform" "self-adjoint operator" "unitary")
  (by claude))

;; (by claude)
(theorem form-closed-iff-hilbert
  (type "proposition")
  (alternate-names "Banach algebras 3.16")
  (lookup-keys "quadratic form" "closed form" "hilbert space")
  (by claude))

;; (by claude)
(theorem form-operator-self-adjoint
  (type "proposition")
  (alternate-names "Banach algebras 3.17")
  (lookup-keys "quadratic form" "self-adjoint operator" "positive operator")
  (by claude))

;; (by claude)
(theorem friedrichs-extension
  (type "proposition")
  (alternate-names "Friedrichs extension" "Banach algebras 3.21")
  (lookup-keys "symmetric operator" "self-adjoint extension" "quadratic form" "positive operator")
  (by claude))

;; (by claude)
(theorem closed-op-adjoint-compose-self-adjoint
  (type "proposition")
  (alternate-names "Banach algebras 3.23")
  (lookup-keys "closed operator" "adjoint" "positive operator" "self-adjoint")
  (by claude))

;; (by claude)
(theorem commutes-adjoint-compose-iff
  (type "proposition")
  (alternate-names "Banach algebras 3.30")
  (lookup-keys "commutant" "closed operator" "adjoint" "graph")
  (by claude))

;; (by claude)
(theorem commutes-adjoint-compose-of
  (type "corollary")
  (alternate-names "Banach algebras 3.31")
  (lookup-keys "commutant" "closed operator" "adjoint")
  (by claude))

;; (by claude)
(theorem pos-lf-sesquilinear
  (type "lemma")
  (alternate-names "Banach algebras 4.4")
  (lookup-keys "positive functional" "sesquilinear form" "involutive algebra")
  (by claude))

;; (by claude)
(theorem pos-lf-schwarz
  (type "corollary")
  (alternate-names "Cauchy-Schwarz inequality" "Banach algebras 4.6")
  (lookup-keys "positive functional" "cauchy-schwarz" "involutive algebra")
  (by claude))

;; (by claude)
(theorem pos-lf-norm
  (type "proposition")
  (alternate-names "Banach algebras 4.7")
  (lookup-keys "positive functional" "bounded" "norm" "involutive banach algebra")
  (by claude))

;; (by claude)
(theorem pos-lf-bounded
  (type "proposition")
  (alternate-names "Banach algebras 4.7")
  (lookup-keys "positive functional" "bounded" "norm" "involutive banach algebra")
  (by claude))

;; (by claude)
(theorem states-weak-star-compact
  (type "corollary")
  (alternate-names "Banach algebras 4.9")
  (lookup-keys "state space" "weak-* compact" "positive functional")
  (by claude))

;; (by claude)
(theorem pos-lf-sandwich-bound
  (type "corollary")
  (alternate-names "Banach algebras 4.10")
  (lookup-keys "positive functional" "inequality" "involutive banach algebra")
  (by claude))

;; (by claude)
(theorem rep-functional-positive
  (type "proposition")
  (alternate-names "Banach algebras 4.11")
  (lookup-keys "vector functional" "representation" "positive functional")
  (by claude))

;; (by claude)
(theorem rep-functional-norm
  (type "proposition")
  (alternate-names "Banach algebras 4.11")
  (lookup-keys "vector functional" "representation" "positive functional")
  (by claude))

;; (by claude)
(theorem rep-contractive
  (type "corollary")
  (alternate-names "Banach algebras 4.12")
  (lookup-keys "representation" "contractive" "involutive banach algebra")
  (by claude))

;; (by claude)
(theorem gns-theorem
  (type "theorem")
  (alternate-names "GNS construction" "Gelfand-Naimark-Segal construction" "Banach algebras 4.13")
  (lookup-keys "positive functional" "representation" "cyclic vector" "hilbert space")
  (by claude))

;; (by claude)
(theorem pure-state-iff-extreme
  (type "proposition")
  (alternate-names "Banach algebras 4.24")
  (lookup-keys "pure state" "extreme point" "state space")
  (by claude))

;; (by claude)
(theorem radical-positive-vanishes
  (type "proposition")
  (alternate-names "Banach algebras 4.30")
  (lookup-keys "positive functional" "radical" "involutive banach algebra")
  (by claude))

;; (by claude)
(theorem m-riesz-extension
  (type "proposition")
  (alternate-names "M. Riesz extension theorem" "Banach algebras 4.32")
  (lookup-keys "positive functional" "extension" "ordered vector space" "cone")
  (by claude))

;; (by claude)
(theorem strong-dual-finite-sum
  (type "proposition")
  (alternate-names "Banach algebras 5.1")
  (lookup-keys "strong operator topology" "continuous functional" "bounded operators")
  (by claude))

;; (by claude)
(theorem wot-is-strong-dual-pairing
  (type "proposition")
  (alternate-names "Banach algebras 5.6")
  (lookup-keys "weak operator topology" "dual pairing" "bounded operators")
  (by claude))

;; (by claude)
(theorem strong-dual-iff-weak-dual
  (type "corollary")
  (alternate-names "Banach algebras 5.7")
  (lookup-keys "strong operator topology" "weak operator topology" "dual")
  (by claude))

;; (by claude)
(theorem op-unit-ball-wot-compact
  (type "proposition")
  (alternate-names "Banach algebras 5.10")
  (lookup-keys "unit ball" "weak operator topology" "compact")
  (by claude))

;; (by claude)
(theorem bop-right-mult-wot-continuous
  (type "proposition")
  (alternate-names "Banach algebras 5.11")
  (lookup-keys "weak operator topology" "multiplication" "adjoint" "continuity")
  (by claude))

;; (by claude)
(theorem bop-left-mult-wot-continuous
  (type "proposition")
  (alternate-names "Banach algebras 5.11")
  (lookup-keys "weak operator topology" "multiplication" "adjoint" "continuity")
  (by claude))

;; (by claude)
(theorem bop-adjoint-wot-continuous
  (type "proposition")
  (alternate-names "Banach algebras 5.11")
  (lookup-keys "weak operator topology" "multiplication" "adjoint" "continuity")
  (by claude))

;; (by claude)
(theorem tau-op-star
  (type "proposition")
  (alternate-names "Banach algebras 5.32")
  (lookup-keys "weakly continuous functional" "adjoint" "trace class")
  (by claude))

;; (by claude)
(theorem tau-op-self-adjoint-iff
  (type "proposition")
  (alternate-names "Banach algebras 5.33")
  (lookup-keys "trace class" "self-adjoint" "positive functional")
  (by claude))

;; (by claude)
(theorem tau-op-positive-iff
  (type "proposition")
  (alternate-names "Banach algebras 5.33")
  (lookup-keys "trace class" "self-adjoint" "positive functional")
  (by claude))

;; (by claude)
(theorem bicommutant-is-sot-closure
  (type "theorem")
  (alternate-names "Von Neumann bicommutant theorem" "Von Neumann density theorem" "Double commutant theorem" "Banach algebras 6.1")
  (lookup-keys "bicommutant" "strong operator topology" "von neumann algebra" "closure")
  (by claude))

;; (by claude)
(theorem cyclic-commutant-separating
  (type "proposition")
  (alternate-names "Banach algebras 6.8")
  (lookup-keys "cyclic vector" "separating vector" "commutant")
  (by claude))

;; (by claude)
(theorem separating-commutant-cyclic
  (type "proposition")
  (alternate-names "Banach algebras 6.8")
  (lookup-keys "cyclic vector" "separating vector" "commutant")
  (by claude))

;; (by claude)
(theorem von-neumann-cyclic-separating
  (type "corollary")
  (alternate-names "Banach algebras 6.9")
  (lookup-keys "cyclic vector" "separating vector" "von neumann algebra" "commutant")
  (by claude))

;;; ===== ccr =====
;; (by claude)
(theorem ultra-closed-ball-nested
  (type "proposition")
  (alternate-names "CCR 1.2")
  (lookup-keys "ultrametric" "ball" "nested balls")
  (by claude))

;; (by claude)
(theorem ultra-ball-nested
  (type "proposition")
  (alternate-names "CCR 1.2")
  (lookup-keys "ultrametric" "ball" "nested balls")
  (by claude))

;; (by claude)
(theorem ultra-closed-ball-open
  (type "proposition")
  (alternate-names "CCR 1.3")
  (lookup-keys "ultrametric" "ball" "clopen")
  (by claude))

;; (by claude)
(theorem ultra-ball-closed
  (type "proposition")
  (alternate-names "CCR 1.3")
  (lookup-keys "ultrametric" "ball" "clopen")
  (by claude))

;; (by claude)
(theorem ultra-sphere-open
  (type "corollary")
  (alternate-names "CCR 1.4")
  (lookup-keys "ultrametric" "sphere" "clopen")
  (by claude))

;; (by claude)
(theorem ultra-sphere-closed
  (type "corollary")
  (alternate-names "CCR 1.4")
  (lookup-keys "ultrametric" "sphere" "clopen")
  (by claude))

;; (by claude)
(theorem eps-rel-equivalence
  (type "proposition")
  (alternate-names "CCR 1.5")
  (lookup-keys "ultrametric" "equivalence relation")
  (by claude))

;; (by claude)
(theorem ultra-totally-bounded-iff
  (type "proposition")
  (alternate-names "CCR 1.7")
  (lookup-keys "ultrametric" "totally bounded" "equivalence classes")
  (by claude))

;; (by claude)
(theorem nv-field-normed
  (type "proposition")
  (alternate-names "CCR 1.9")
  (lookup-keys "non-archimedean valuation" "valued field" "continuity of operations")
  (by claude))

;; (by claude)
(theorem nv-domain-integral
  (type "proposition")
  (alternate-names "CCR 1.17")
  (lookup-keys "valuation ring" "integral domain" "field of fractions" "non-archimedean valuation")
  (by claude))

;; (by claude)
(theorem nv-integers-iff-divisibility
  (type "proposition")
  (alternate-names "CCR 1.17")
  (lookup-keys "valuation ring" "integral domain" "field of fractions" "non-archimedean valuation")
  (by claude))

;; (by claude)
(theorem ccr-1-19
  (type "proposition")
  (alternate-names "CCR 1.19")
  (lookup-keys "p-adic valuation" "approximation" "integers")
  (by claude))

;; (by claude)
(theorem ccr-1-20
  (type "corollary")
  (alternate-names "CCR 1.20")
  (lookup-keys "p-adic valuation" "integers" "dense")
  (by claude))

;; (by claude)
(theorem ccr-1-21
  (type "corollary")
  (alternate-names "CCR 1.21")
  (lookup-keys "p-adic metric" "valuation ring" "totally bounded")
  (by claude))

;; (by claude)
(theorem ccr-1-22
  (type "proposition")
  (alternate-names "CCR 1.22")
  (lookup-keys "residue field" "p-adic valuation" "finite field")
  (by claude))

;; (by claude)
(theorem ccr-1-24
  (type "proposition")
  (alternate-names "Ostrowski's theorem" "CCR 1.24")
  (lookup-keys "non-archimedean valuation" "rationals" "p-adic valuation")
  (by claude))

;; (by claude)
(theorem ccr-1-28
  (type "proposition")
  (alternate-names "CCR 1.28")
  (lookup-keys "p-adic integers" "integers" "dense")
  (by claude))

;; (by claude)
(theorem ccr-1-29
  (type "proposition")
  (alternate-names "CCR 1.29")
  (lookup-keys "p-adic numbers" "p-adic integers" "field of fractions")
  (by claude))

;; (by claude)
(theorem ccr-1-30
  (type "proposition")
  (alternate-names "CCR 1.30")
  (lookup-keys "p-adic integers" "open subgroup" "principal ideal")
  (by claude))

;; (by claude)
(theorem ccr-1-32
  (type "proposition")
  (alternate-names "CCR 1.32")
  (lookup-keys "p-adic order" "p-adic integers" "p-adic numbers")
  (by claude))

;; (by claude)
(theorem ccr-1-33
  (type "observation")
  (alternate-names "CCR 1.33")
  (lookup-keys "p-adic order" "quotient group" "order of an element")
  (by claude))

;; (by claude)
(theorem laurent-nf-is-nv-field
  (type "proposition")
  (alternate-names "CCR 1.35")
  (lookup-keys "formal laurent series" "order valuation" "non-archimedean valuation")
  (by claude))

;; (by claude)
(theorem nv-gauss-content-one
  (type "proposition")
  (alternate-names "Gauss's lemma" "CCR 1.43")
  (lookup-keys "content" "polynomial" "product")
  (by claude))

;; (by claude)
(theorem nv-content-multiplicative
  (type "proposition")
  (alternate-names "CCR 1.44")
  (lookup-keys "content" "polynomial" "non-archimedean valuation")
  (by claude))

;; (by claude)
(theorem nv-content-ultra
  (type "proposition")
  (alternate-names "CCR 1.44")
  (lookup-keys "content" "polynomial" "non-archimedean valuation")
  (by claude))

;; (by claude)
(theorem ccr-1-47-neumann
  (type "proposition")
  (alternate-names "Neumann series" "CCR 1.47")
  (lookup-keys "complete valued domain" "unit" "geometric series")
  (by claude))

;; (by claude)
(theorem ccr-1-47-unit
  (type "proposition")
  (alternate-names "Neumann series" "CCR 1.47")
  (lookup-keys "complete valued domain" "unit" "geometric series")
  (by claude))

;; (by claude)
(theorem nv-closed-balls-compact
  (type "proposition")
  (alternate-names "CCR 2.1")
  (lookup-keys "locally compact field" "closed ball" "compact open subgroup")
  (by claude))

;; (by claude)
(theorem nv-integers-compact
  (type "corollary")
  (alternate-names "CCR 2.2")
  (lookup-keys "valuation ring" "compact" "locally compact field")
  (by claude))

;; (by claude)
(theorem nv-compact-units-norm-one
  (type "proposition")
  (alternate-names "CCR 2.4")
  (lookup-keys "unit group" "compact domain" "absolute value")
  (by claude))

;; (by claude)
(theorem nv-compact-maximal-unique
  (type "proposition")
  (alternate-names "CCR 2.6")
  (lookup-keys "maximal ideal" "compact domain" "local ring")
  (by claude))

;; (by claude)
(theorem ccr-2-7
  (type "proposition")
  (alternate-names "CCR 2.7")
  (lookup-keys "residue field" "finite field" "compact domain")
  (by claude))

;; (by claude)
(theorem nv-compact-units-transitive
  (type "proposition")
  (alternate-names "CCR 2.10")
  (lookup-keys "unit group" "principal ideal domain" "transitive action")
  (by claude))

;; (by claude)
(theorem nv-generators-associate
  (type "proposition")
  (alternate-names "CCR 2.11")
  (lookup-keys "ideal generators" "unit group" "associates")
  (by claude))

;; (by claude)
(theorem nv-compact-pid-principal-ball
  (type "proposition")
  (alternate-names "CCR 2.12")
  (lookup-keys "principal ideal" "ball" "principal ideal domain")
  (by claude))

;; (by claude)
(theorem ccr-2-13
  (type "proposition")
  (alternate-names "CCR 2.13")
  (lookup-keys "valuation ring" "principal ideal domain" "compact domain")
  (by claude))

;; (by claude)
(theorem ccr-2-13-converse
  (type "proposition")
  (alternate-names "CCR 2.13")
  (lookup-keys "valuation ring" "principal ideal domain" "compact domain")
  (by claude))

;; (by claude)
(theorem ccr-2-14
  (type "corollary")
  (alternate-names "CCR 2.14")
  (lookup-keys "valuation ring" "principal ideal domain" "locally compact field")
  (by claude))

;; (by claude)
(theorem ccr-2-18
  (type "corollary")
  (alternate-names "CCR 2.18")
  (lookup-keys "p-adic numbers" "local field")
  (by claude))

;; (by claude)
(theorem ccr-2-24
  (type "corollary")
  (alternate-names "CCR 2.24")
  (lookup-keys "p-adic numbers" "residue field" "finite field")
  (by claude))

;; (by claude)
(theorem ccr-3-4
  (type "lemma")
  (alternate-names "CCR 3.4")
  (lookup-keys "irreducible operator" "determinant" "power bounded")
  (by claude))

;; (by claude)
(theorem ccr-3-6-multiplicative
  (type "proposition")
  (alternate-names "CCR 3.6")
  (lookup-keys "irreducible operator" "determinant" "seminorm" "ultrametric")
  (by claude))

;; (by claude)
(theorem ccr-3-6-ultrametric
  (type "proposition")
  (alternate-names "CCR 3.6")
  (lookup-keys "irreducible operator" "determinant" "seminorm" "ultrametric")
  (by claude))

;; (by claude)
(theorem ccr-4-2
  (type "proposition")
  (alternate-names "CCR 4.2")
  (lookup-keys "field extension" "extension of valuation" "equivalent valuations")
  (by claude))

;; (by claude)
(theorem ccr-remark-4-4
  (type "observation")
  (alternate-names "CCR 4.4")
  (lookup-keys "uniformizer" "unit" "local field")
  (by claude))

;; (by claude)
(theorem ccr-remark-4-5
  (type "observation")
  (alternate-names "CCR 4.5")
  (lookup-keys "uniformizer" "maximal ideal" "absolute value")
  (by claude))

;; (by claude)
(theorem c6-qp-uniformizer
  (type "observation")
  (alternate-names "CCR 4.6")
  (lookup-keys "uniformizer" "p-adic numbers")
  (by claude))

;; (by claude)
(theorem nv-uniformizer-factorization
  (type "proposition")
  (alternate-names "CCR 4.7")
  (lookup-keys "uniformizer" "factorization" "principal ideal domain" "unit")
  (by claude))

;; (by claude)
(theorem nv-uniformizer-factorization-unique
  (type "proposition")
  (alternate-names "CCR 4.7")
  (lookup-keys "uniformizer" "factorization" "principal ideal domain" "unit")
  (by claude))

;; (by claude)
(theorem ccr-4-8
  (type "proposition")
  (alternate-names "CCR 4.8")
  (lookup-keys "local field" "uniformizer" "factorization")
  (by claude))

;; (by claude)
(theorem ccr-4-8-unique
  (type "proposition")
  (alternate-names "CCR 4.8")
  (lookup-keys "local field" "uniformizer" "factorization")
  (by claude))

;; (by claude)
(theorem ccr-4-10
  (type "proposition")
  (alternate-names "CCR 4.10")
  (lookup-keys "p-adic numbers" "factorization" "unit")
  (by claude))

;; (by claude)
(theorem nv-local-module-principal
  (type "proposition")
  (alternate-names "CCR 4.12")
  (lookup-keys "local field" "submodule" "principal module")
  (by claude))

;; (by claude)
(theorem qo-open-subgroup-module
  (type "corollary")
  (alternate-names "CCR 4.13")
  (lookup-keys "p-adic numbers" "open subgroup" "principal module")
  (by claude))

;; (by claude)
(theorem nv-order-nonneg
  (type "proposition")
  (alternate-names "CCR 4.16")
  (lookup-keys "order" "uniformizer" "valuation ring")
  (by claude))

;; (by claude)
(theorem nv-order-negative
  (type "proposition")
  (alternate-names "CCR 4.16")
  (lookup-keys "order" "uniformizer" "valuation ring")
  (by claude))

;; (by claude)
(theorem ccr-remark-4-18
  (type "observation")
  (alternate-names "CCR 4.18")
  (lookup-keys "series expansion" "leading digit" "absolute value")
  (by claude))

;; (by claude)
(theorem ccr-4-19
  (type "proposition")
  (alternate-names "p-adic expansion" "CCR 4.19")
  (lookup-keys "p-adic numbers" "digits" "series expansion")
  (by claude))

;; (by claude)
(theorem ccr-4-20-collapse
  (type "observation")
  (alternate-names "CCR 4.20")
  (lookup-keys "local field" "field of fractions" "residue field")
  (by claude))

;; (by claude)
(theorem ccr-4-21
  (type "proposition")
  (alternate-names "CCR 4.21")
  (lookup-keys "local field" "base field" "subfield")
  (by claude))

;; (by claude)
(theorem ccr-4-23-char-0
  (type "proposition")
  (alternate-names "CCR 4.23")
  (lookup-keys "local field" "uniformizer" "maximal ideal" "base field")
  (by claude))

;; (by claude)
(theorem ccr-4-23-base-char-p
  (type "proposition")
  (alternate-names "CCR 4.23")
  (lookup-keys "local field" "uniformizer" "maximal ideal" "base field")
  (by claude))

;; (by claude)
(theorem ccr-5-10
  (type "proposition")
  (alternate-names "CCR 5.10")
  (lookup-keys "dual group" "character" "convergence")
  (by claude))

;; (by claude)
(theorem ccr-5-12-character
  (type "proposition")
  (alternate-names "CCR 5.12")
  (lookup-keys "character" "dual group" "local field")
  (by claude))

;; (by claude)
(theorem ccr-5-12-injective
  (type "proposition")
  (alternate-names "CCR 5.12")
  (lookup-keys "character" "dual group" "local field")
  (by claude))

;; (by claude)
(theorem ccr-5-12-continuous
  (type "proposition")
  (alternate-names "CCR 5.12")
  (lookup-keys "character" "dual group" "local field")
  (by claude))

;; (by claude)
(theorem ccr-5-13
  (type "proposition")
  (alternate-names "Self-duality of local fields" "CCR 5.13")
  (lookup-keys "local field" "character" "dual group" "self-dual")
  (by claude))

;; (by claude)
(theorem ccr-5-15
  (type "lemma")
  (alternate-names "CCR 5.15")
  (lookup-keys "character" "dual group" "local field")
  (by claude))

;; (by claude)
(theorem ccr-5-17
  (type "lemma")
  (alternate-names "p-adic fractional part" "CCR 5.17")
  (lookup-keys "p-adic numbers" "fractional part")
  (by claude))

;; (by claude)
(theorem ccr-5-20
  (type "proposition")
  (alternate-names "CCR 5.20")
  (lookup-keys "canonical character" "p-adic numbers" "character")
  (by claude))

;; (by claude)
(theorem ccr-5-22
  (type "proposition")
  (alternate-names "Pruefer p-group" "CCR 5.22")
  (lookup-keys "pruefer group" "quotient group" "p-adic numbers")
  (by claude))

;; (by claude)
(theorem ccr-5-23
  (type "proposition")
  (alternate-names "CCR 5.23")
  (lookup-keys "separating character" "pruefer group" "p-adic numbers")
  (by claude))

;; (by claude)
(theorem ccr-5-24
  (type "proposition")
  (alternate-names "CCR 5.24")
  (lookup-keys "pruefer group" "character" "order of an element")
  (by claude))

;; (by claude)
(theorem ccr-5-25
  (type "corollary")
  (alternate-names "CCR 5.25")
  (lookup-keys "pruefer group" "roots of unity" "circle group")
  (by claude))

;; (by claude)
(theorem ccr-5-26
  (type "observation")
  (alternate-names "CCR 5.26")
  (lookup-keys "primitive roots of unity" "euler phi" "counting")
  (by claude))

;; (by claude)
(theorem ccr-6-3-bicharacter
  (type "lemma")
  (alternate-names "CCR 6.3")
  (lookup-keys "bicharacter" "bilinear" "character" "local field")
  (by claude))

;; (by claude)
(theorem ccr-6-3-unique
  (type "lemma")
  (alternate-names "CCR 6.3")
  (lookup-keys "bicharacter" "bilinear" "character" "local field")
  (by claude))

;; (by claude)
(theorem ccr-6-10
  (type "proposition")
  (alternate-names "CCR 6.10")
  (lookup-keys "bicharacter" "formal laurent series" "finite field" "faithful")
  (by claude))

;; (by claude)
(theorem ccr-6-18
  (type "proposition")
  (alternate-names "CCR 6.18")
  (lookup-keys "bicharacter" "faithful" "unipolar" "local field")
  (by claude))

;; (by claude)
(theorem ccr-6-24-matrix
  (type "proposition")
  (alternate-names "CCR 6.24")
  (lookup-keys "bicharacter" "matrix" "finite-dimensional space" "basis")
  (by claude))

;; (by claude)
(theorem ccr-6-24
  (type "proposition")
  (alternate-names "CCR 6.24")
  (lookup-keys "bicharacter" "matrix" "finite-dimensional space")
  (by claude))

;; (by claude)
(theorem ccr-6-24-converse
  (type "proposition")
  (alternate-names "CCR 6.24")
  (lookup-keys "bicharacter" "matrix" "finite-dimensional space")
  (by claude))

;; (by claude)
(theorem ccr-6-28
  (type "proposition")
  (alternate-names "CCR 6.28")
  (lookup-keys "bicharacter" "integral matrix" "max norm" "unipolar")
  (by claude))

;; (by claude)
(theorem col-equiv-elem
  (type "lemma")
  (alternate-names "CCR 8.3")
  (lookup-keys "elementary matrix" "column operation" "matrix")
  (by claude))

;; (by claude)
(theorem elem-column-operations
  (type "proposition")
  (alternate-names "CCR 8.5")
  (lookup-keys "elementary matrix" "column operation" "right multiplication")
  (by claude))

;; CHECK: a determinant fact; the notes' inverses are elem-inverses-over-field
;; (by claude)
(theorem det-elem-f
  (type "corollary")
  (alternate-names "CCR 8.6")
  (lookup-keys "elementary matrix" "invertible" "determinant")
  (by claude))

;; (by claude)
(theorem elem-inverses-over-field
  (type "corollary")
  (alternate-names "CCR 8.6")
  (lookup-keys "elementary matrix" "invertible" "inverse" "field")
  (by claude))

;; (by claude)
(theorem elem-fg-diagonal
  (type "proposition")
  (alternate-names "CCR 8.7")
  (lookup-keys "row and column operations" "diagonal matrix" "elementary matrix" "field")
  (by claude))

;; (by claude)
(theorem elem-fg-pivot
  (type "lemma")
  (alternate-names "CCR 8.8")
  (lookup-keys "pivot" "row reduction" "elementary matrix" "field")
  (by claude))

;; CHECK: the Euclidean ring form; the notes' field statement is elem-fg-pivot
;; (by claude)
(theorem smith-pivot-cross-minimal
  (type "lemma")
  (alternate-names "CCR 8.8")
  (lookup-keys "pivot" "row reduction" "smith normal form")
  (by claude))

;; CHECK: the Euclidean ring form; the notes' field statement is elem-fg-pivot
;; (by claude)
(theorem smith-pivot-divides-block
  (type "lemma")
  (alternate-names "CCR 8.8")
  (lookup-keys "pivot" "row reduction" "smith normal form")
  (by claude))

;; (by claude)
(theorem generates-matact-iff
  (type "lemma")
  (alternate-names "CCR 8.19")
  (lookup-keys "generating set" "invertible matrix" "module")
  (by claude))

;; (by claude)
(theorem rel-free-matact-iff
  (type "lemma")
  (alternate-names "CCR 8.19")
  (lookup-keys "free family" "invertible matrix" "module")
  (by claude))

;; (by claude)
(theorem free-generating-action
  (type "corollary")
  (alternate-names "CCR 8.22")
  (lookup-keys "free module" "general linear group" "transitive action" "basis")
  (by claude))

;; (by claude)
(theorem ccr-8-26
  (type "corollary")
  (alternate-names "CCR 8.26")
  (lookup-keys "finitely generated module" "submodule" "number of generators" "local field")
  (by claude))

;; CHECK: partial row; name covers only one direction of the iff
;; (by claude)
(theorem col-equiv-identity-in-elem-gen
  (type "corollary")
  (alternate-names "CCR 8.17")
  (lookup-keys "invertible matrix" "elementary matrix" "valuation ring")
  (by claude))

;;; ===== complex-analysis =====
;;; ===== complex-analysis =====

;; (by claude)
(theorem cc-matrix-representation
  (type "proposition")
  (alternate-names "Complex analysis 1.3")
  (lookup-keys "complex number" "real 2x2 matrix" "field isomorphism")
  (by claude))

;; CHECK: cc-exp-add is the exponential law exp(a+b) = exp a exp b, the library's form of the polar product rule
;; (by claude)
(theorem cc-exp-add
  (type "proposition")
  (alternate-names "Complex analysis 1.12")
  (lookup-keys "polar form" "complex multiplication" "argument" "exponential")
  (by claude))

;; (by claude)
(theorem positively-oriented-iff
  (type "lemma")
  (alternate-names "Complex analysis 1.14")
  (lookup-keys "triangular path" "orientation" "angle")
  (by claude))

;; (by claude)
(theorem cc-algebraically-closed
  (type "theorem")
  (alternate-names "Fundamental theorem of algebra" "Complex analysis 1.15")
  (lookup-keys "algebraically closed" "polynomial" "root" "complex numbers")
  (by claude))

;; (by claude)
(theorem fundamental-theorem-of-algebra
  (type "theorem")
  (alternate-names "Fundamental theorem of algebra" "Complex analysis 1.15")
  (lookup-keys "polynomial" "root" "complex numbers")
  (by claude))

;; (by claude)
(theorem cc-hat-converges-iff
  (type "lemma")
  (alternate-names "Complex analysis 1.16")
  (lookup-keys "extended complex plane" "riemann sphere" "convergence" "point at infinity")
  (by claude))

;; (by claude)
(theorem mat-lft-hom
  (type "proposition")
  (alternate-names "Complex analysis 1.18")
  (lookup-keys "linear fractional transformation" "mobius transformation" "2x2 matrix" "projective line")
  (by claude))

;; (by claude)
(theorem lft-group-is-group
  (type "corollary")
  (alternate-names "Complex analysis 1.19")
  (lookup-keys "linear fractional transformation" "mobius transformation" "group")
  (by claude))

;; (by claude)
(theorem sl2-lft-onto
  (type "corollary")
  (alternate-names "Complex analysis 1.20")
  (lookup-keys "special linear group" "linear fractional transformation" "surjective homomorphism")
  (by claude))

;; (by claude)
(theorem sl2-lft-kernel
  (type "corollary")
  (alternate-names "Complex analysis 1.20")
  (lookup-keys "special linear group" "linear fractional transformation" "kernel")
  (by claude))

;; (by claude)
(theorem cayley-upper-disc
  (type "proposition")
  (alternate-names "Cayley transform" "Complex analysis 1.21")
  (lookup-keys "upper half plane" "unit disc" "linear fractional transformation")
  (by claude))

;; (by claude)
(theorem cayley-real-circle
  (type "proposition")
  (alternate-names "Cayley transform" "Complex analysis 1.21")
  (lookup-keys "real line" "unit circle" "linear fractional transformation")
  (by claude))

;; (by claude)
(theorem hopf-onto-sphere
  (type "proposition")
  (alternate-names "Complex analysis 1.22")
  (lookup-keys "hopf map" "sphere" "continuous" "surjective")
  (by claude))

;; (by claude)
(theorem hopf-factors-through-bijection
  (type "corollary")
  (alternate-names "Complex analysis 1.24")
  (lookup-keys "hopf fibration" "projective line" "sphere" "bijection")
  (by claude))

;; (by claude)
(theorem holomorphic-sum
  (type "proposition")
  (alternate-names "Sum rule" "Complex analysis 2.3")
  (lookup-keys "complex derivative" "sum" "holomorphic")
  (by claude))

;; (by claude)
(theorem holomorphic-product
  (type "proposition")
  (alternate-names "Product rule" "Complex analysis 2.3")
  (lookup-keys "complex derivative" "product" "holomorphic")
  (by claude))

;; CHECK: row is a Definition (principal branch of log); cc-log-unique is the uniqueness half that justifies it; drop if definition rows are to carry nothing
;; (by claude)
(theorem cc-log-unique
  (type "proposition")
  (alternate-names "Complex analysis 2.3.3.1")
  (lookup-keys "principal logarithm" "exponential" "injective" "strip")
  (by claude))

;; CHECK: row ref in table is 2.3.3.1-hol (a split of the definition row); cited here as 2.3.3.1
;; (by claude)
(theorem cc-log-holomorphic
  (type "proposition")
  (alternate-names "Complex analysis 2.3.3.1")
  (lookup-keys "principal logarithm" "holomorphic" "slit plane")
  (by claude))

;; (by claude)
(theorem root-test-converges
  (type "lemma")
  (alternate-names "Root test" "Complex analysis 2.5")
  (lookup-keys "series" "convergence" "limsup" "nth root")
  (by claude))

;; (by claude)
(theorem root-test-diverges
  (type "lemma")
  (alternate-names "Root test" "Complex analysis 2.5")
  (lookup-keys "series" "divergence" "limsup" "nth root")
  (by claude))

;; (by claude)
(theorem cps-radius-root
  (type "proposition")
  (alternate-names "Cauchy-Hadamard formula" "Complex analysis 2.7")
  (lookup-keys "power series" "radius of convergence" "limsup")
  (by claude))

;; (by claude)
(theorem cps-normally-convergent
  (type "lemma")
  (alternate-names "Complex analysis 2.8")
  (lookup-keys "power series" "normal convergence" "closed ball" "radius of convergence")
  (by claude))

;; (by claude)
(theorem cps-radius-factor
  (type "lemma")
  (alternate-names "Complex analysis 2.9")
  (lookup-keys "power series" "radius of convergence" "polynomial growth")
  (by claude))

;; (by claude)
(theorem cps-holomorphic-ball
  (type "proposition")
  (alternate-names "Complex analysis 2.10")
  (lookup-keys "power series" "holomorphic" "termwise differentiation" "radius of convergence")
  (by claude))

;; (by claude)
(theorem analytic-continuation
  (type "proposition")
  (alternate-names "Principle of analytic continuation" "Identity theorem" "Complex analysis 2.12")
  (lookup-keys "analytic function" "zeros" "accumulation point" "connected open set")
  (by claude))

;; (by claude)
(theorem holomorphic-identity-principle
  (type "proposition")
  (alternate-names "Identity theorem" "Complex analysis 2.12")
  (lookup-keys "holomorphic function" "zeros" "accumulation point" "connected open set")
  (by claude))

;; (by claude)
(theorem analytic-zeros-finite-in-ball
  (type "corollary")
  (alternate-names "Complex analysis 2.13")
  (lookup-keys "analytic function" "zeros" "closed ball" "finite")
  (by claude))

;; (by claude)
(theorem taylor-coefficients-at
  (type "proposition")
  (alternate-names "Complex analysis 2.14")
  (lookup-keys "taylor series" "taylor coefficients" "analytic function" "derivatives")
  (by claude))

;; (by claude)
(theorem ratio-test-converges-limsup
  (type "lemma")
  (alternate-names "Ratio test" "Complex analysis 2.15")
  (lookup-keys "series" "convergence" "ratio" "limsup")
  (by claude))

;; (by claude)
(theorem ratio-test-diverges-liminf
  (type "lemma")
  (alternate-names "Ratio test" "Complex analysis 2.15")
  (lookup-keys "series" "divergence" "ratio" "liminf")
  (by claude))

;; (by claude)
(theorem cc-exp-radius
  (type "lemma")
  (alternate-names "Complex analysis 2.16")
  (lookup-keys "exponential series" "radius of convergence" "entire")
  (by claude))

;; (by claude)
(theorem cc-exp-continuous
  (type "proposition")
  (alternate-names "Complex analysis 2.17")
  (lookup-keys "exponential" "continuous" "homomorphism" "multiplicative group")
  (by claude))

;; (by claude)
(theorem cc-exp-maps-to-nonzero
  (type "proposition")
  (alternate-names "Complex analysis 2.17")
  (lookup-keys "exponential" "nonzero" "multiplicative group")
  (by claude))

;; (by claude)
(theorem cc-exp-one-iff
  (type "lemma")
  (alternate-names "Complex analysis 2.18")
  (lookup-keys "exponential" "kernel" "2 pi i" "periodicity")
  (by claude))

;; (by claude)
(theorem cc-exp-bijection-strip
  (type "proposition")
  (alternate-names "Complex analysis 2.19")
  (lookup-keys "exponential" "bijection" "horizontal strip" "punctured plane")
  (by claude))

;; (by claude)
(theorem cc-exp-bijection-open-strip
  (type "proposition")
  (alternate-names "Complex analysis 2.19")
  (lookup-keys "exponential" "bijection" "open strip" "slit plane")
  (by claude))

;; (by claude)
(theorem cps-log-radius-one
  (type "lemma")
  (alternate-names "Complex analysis 2.20")
  (lookup-keys "logarithm series" "radius of convergence" "power series")
  (by claude))

;; (by claude)
(theorem log0-is-ln
  (type "proposition")
  (alternate-names "Complex analysis 2.21")
  (lookup-keys "logarithm series" "natural logarithm" "real interval")
  (by claude))

;; (by claude)
(theorem cc-log-one-minus-disc
  (type "lemma")
  (alternate-names "Complex analysis 2.22")
  (lookup-keys "logarithm" "power series" "unit disc")
  (by claude))

;; (by claude)
(theorem cc-log-one-plus-disc
  (type "lemma")
  (alternate-names "Complex analysis 2.22")
  (lookup-keys "logarithm" "power series" "unit disc")
  (by claude))

;; (by claude)
(theorem line-int-concat
  (type "proposition")
  (alternate-names "Complex analysis 3.1")
  (lookup-keys "line integral" "path" "concatenation" "additivity")
  (by claude))

;; (by claude)
(theorem line-int-of-derivative
  (type "proposition")
  (alternate-names "Fundamental theorem for line integrals" "Complex analysis 3.2")
  (lookup-keys "line integral" "derivative" "primitive" "path")
  (by claude))

;; (by claude)
(theorem poly-fn-closed-road-integral
  (type "corollary")
  (alternate-names "Complex analysis 3.3")
  (lookup-keys "polynomial" "closed path" "line integral" "zero")
  (by claude))

;; (by claude)
(theorem seg-int-split-at
  (type "lemma")
  (alternate-names "Complex analysis 3.4")
  (lookup-keys "segment" "line integral" "additivity")
  (by claude))

;; (by claude)
(theorem tri-int-subdivision
  (type "lemma")
  (alternate-names "Complex analysis 3.5")
  (lookup-keys "triangle" "line integral" "barycentric subdivision")
  (by claude))

;; (by claude)
(theorem goursat-triangle-except
  (type "proposition")
  (alternate-names "Goursat's theorem" "Cauchy-Goursat theorem" "Cauchy's theorem for triangles" "Complex analysis 3.6")
  (lookup-keys "triangle" "holomorphic" "line integral" "exceptional point")
  (by claude))

;; (by claude)
(theorem cauchy-convex-segments-except
  (type "corollary")
  (alternate-names "Complex analysis 3.7")
  (lookup-keys "convex set" "segment integral" "holomorphic" "exceptional point")
  (by claude))

;; (by claude)
(theorem cauchy-convex-primitive-except
  (type "proposition")
  (alternate-names "Complex analysis 3.8")
  (lookup-keys "convex set" "primitive" "holomorphic" "antiderivative")
  (by claude))

;; (by claude)
(theorem cauchy-convex-closed-except
  (type "corollary")
  (alternate-names "Cauchy's theorem" "Cauchy's theorem on a convex set" "Complex analysis 3.9")
  (lookup-keys "convex set" "closed path" "line integral" "exceptional point")
  (by claude))

;; (by claude)
(theorem cauchy-convex-closed
  (type "corollary")
  (alternate-names "Cauchy's theorem" "Cauchy's theorem on a convex set" "Complex analysis 3.9")
  (lookup-keys "convex set" "closed path" "line integral" "holomorphic")
  (by claude))

;; (by claude)
(theorem polygonal-good-approx
  (type "observation")
  (alternate-names "Complex analysis 3.11")
  (lookup-keys "polygonal path" "good approximation" "curve")
  (by claude))

;; (by claude)
(theorem good-approx-integral
  (type "proposition")
  (alternate-names "Complex analysis 3.12")
  (lookup-keys "good approximation" "line integral" "holomorphic" "path")
  (by claude))

;; (by claude)
(theorem homotopic-refl
  (type "proposition")
  (alternate-names "Complex analysis 3.16")
  (lookup-keys "homotopy" "curves" "fixed endpoints" "equivalence relation")
  (by claude))

;; (by claude)
(theorem homotopic-sym
  (type "proposition")
  (alternate-names "Complex analysis 3.16")
  (lookup-keys "homotopy" "curves" "fixed endpoints" "equivalence relation")
  (by claude))

;; (by claude)
(theorem homotopic-trans
  (type "proposition")
  (alternate-names "Complex analysis 3.16")
  (lookup-keys "homotopy" "curves" "fixed endpoints" "equivalence relation")
  (by claude))

;; (by claude)
(theorem homotopy-polygon-chain
  (type "proposition")
  (alternate-names "Complex analysis 3.17")
  (lookup-keys "homotopy" "polygonal path" "good approximation")
  (by claude))

;; (by claude)
(theorem homotopy-line-int
  (type "theorem")
  (alternate-names "Homotopy form of Cauchy's theorem" "Complex analysis 3.18")
  (lookup-keys "homotopy" "line integral" "holomorphic" "path")
  (by claude))

;; (by claude)
(theorem null-homotopic-line-int
  (type "corollary")
  (alternate-names "Cauchy's theorem" "Complex analysis 3.20")
  (lookup-keys "null homotopic" "closed path" "line integral" "holomorphic")
  (by claude))

;; (by claude)
(theorem sc-primitive
  (type "proposition")
  (alternate-names "Complex analysis 3.21")
  (lookup-keys "simply connected" "primitive" "holomorphic")
  (by claude))

;; (by claude)
(theorem holomorphic-log-sc-exists
  (type "proposition")
  (alternate-names "Complex analysis 3.22")
  (lookup-keys "logarithm" "nonvanishing" "simply connected" "holomorphic")
  (by claude))

;; (by claude)
(theorem holomorphic-log-sc
  (type "proposition")
  (alternate-names "Complex analysis 3.22")
  (lookup-keys "logarithm" "nonvanishing" "simply connected" "uniqueness")
  (by claude))

;; (by claude)
(theorem principal-log-exists-unique
  (type "corollary")
  (alternate-names "Principal branch of the logarithm" "Complex analysis 3.24")
  (lookup-keys "logarithm" "principal branch" "slit plane" "uniqueness")
  (by claude))

;; (by claude)
(theorem holomorphic-root-sc-exists
  (type "corollary")
  (alternate-names "Complex analysis 3.25")
  (lookup-keys "nth root" "nonvanishing" "simply connected" "holomorphic")
  (by claude))

;; (by claude)
(theorem holomorphic-root-sc-unique
  (type "corollary")
  (alternate-names "Complex analysis 3.25")
  (lookup-keys "nth root" "root of unity" "simply connected" "uniqueness")
  (by claude))

;; (by claude)
(theorem winding-number-integer
  (type "proposition")
  (alternate-names "Complex analysis 3.27")
  (lookup-keys "winding number" "index" "integer")
  (by claude))

;; (by claude)
(theorem winding-constant-on-connected
  (type "proposition")
  (alternate-names "Complex analysis 3.27")
  (lookup-keys "winding number" "connected component" "locally constant")
  (by claude))

;; (by claude)
(theorem principal-part-integral
  (type "proposition")
  (alternate-names "Complex analysis 3.28")
  (lookup-keys "principal part" "line integral" "winding number" "residue")
  (by claude))

;; (by claude)
(theorem winding-zero-unbounded
  (type "corollary")
  (alternate-names "Complex analysis 3.30")
  (lookup-keys "winding number" "unbounded component")
  (by claude))

;; (by claude)
(theorem homotopy-winding
  (type "corollary")
  (alternate-names "Complex analysis 3.31")
  (lookup-keys "winding number" "homotopy" "closed path")
  (by claude))

;; (by claude)
(theorem triangle-winding-interior
  (type "proposition")
  (alternate-names "Complex analysis 3.32")
  (lookup-keys "winding number" "triangle" "positively oriented" "interior")
  (by claude))

;; (by claude)
(theorem analytic-from-integral-formula
  (type "lemma")
  (alternate-names "Complex analysis 3.33")
  (lookup-keys "cauchy type integral" "analytic" "continuous density")
  (by claude))

;; (by claude)
(theorem holomorphic-analytic-at
  (type "theorem")
  (alternate-names "Complex analysis 3.35")
  (lookup-keys "holomorphic" "analytic" "power series")
  (by claude))

;; (by claude)
(theorem holomorphic-deriv-holomorphic
  (type "corollary")
  (alternate-names "Complex analysis 3.37")
  (lookup-keys "holomorphic" "derivative" "infinitely differentiable")
  (by claude))

;; (by claude)
(theorem removable-singularity
  (type "corollary")
  (alternate-names "Removable singularities" "Complex analysis 3.39")
  (lookup-keys "removable singularity" "continuous extension" "holomorphic")
  (by claude))

;; (by claude)
(theorem cauchy-type-integral-deriv
  (type "proposition")
  (alternate-names "Complex analysis 3.40")
  (lookup-keys "cauchy type integral" "derivative" "line integral")
  (by claude))

;; (by claude)
(theorem triangle-cauchy-formula
  (type "proposition")
  (alternate-names "Cauchy integral formula" "Complex analysis 3.41")
  (lookup-keys "triangle" "holomorphic" "line integral" "interior point")
  (by claude))

;; (by claude)
(theorem triangle-cauchy-deriv
  (type "corollary")
  (alternate-names "Cauchy integral formula for derivatives" "Complex analysis 3.42")
  (lookup-keys "triangle" "derivative" "holomorphic" "line integral")
  (by claude))

;; (by claude)
(theorem morera
  (type "proposition")
  (alternate-names "Morera's theorem" "Complex analysis 3.43")
  (lookup-keys "triangle" "line integral" "continuous" "holomorphic")
  (by claude))

;; (by claude)
(theorem holomorphic-limit-on-compacta
  (type "proposition")
  (alternate-names "Weierstrass convergence theorem" "Complex analysis 3.44")
  (lookup-keys "uniform convergence on compacta" "holomorphic" "limit")
  (by claude))

;; (by claude)
(theorem holomorphic-across-line
  (type "proposition")
  (alternate-names "Complex analysis 3.45")
  (lookup-keys "holomorphic" "straight line" "continuous" "removable set")
  (by claude))

;; (by claude)
(theorem schwarz-reflection
  (type "proposition")
  (alternate-names "Schwarz reflection principle" "Complex analysis 3.46")
  (lookup-keys "reflection" "upper half plane" "real on the axis" "holomorphic extension")
  (by claude))

;; (by claude)
(theorem power-series-coefficient-bound
  (type "proposition")
  (alternate-names "Complex analysis 3.47")
  (lookup-keys "power series" "coefficient bound" "maximum on a circle")
  (by claude))

;; (by claude)
(theorem cauchy-estimates
  (type "corollary")
  (alternate-names "Cauchy's estimates" "Cauchy's inequalities" "Complex analysis 3.48")
  (lookup-keys "derivative bound" "holomorphic" "ball")
  (by claude))

;; (by claude)
(theorem liouville
  (type "theorem")
  (alternate-names "Liouville's theorem" "Complex analysis 3.49")
  (lookup-keys "entire function" "bounded" "constant")
  (by claude))

;; (by claude)
(theorem cc-poly-factorization
  (type "proposition")
  (alternate-names "Complex analysis 3.51")
  (lookup-keys "polynomial" "factorization" "linear factors" "roots")
  (by claude))

;; (by claude)
(theorem entire-polynomial-growth
  (type "proposition")
  (alternate-names "Complex analysis 3.53")
  (lookup-keys "entire function" "polynomial growth" "polynomial")
  (by claude))

;; (by claude)
(theorem mvp-maximum-modulus
  (type "proposition")
  (alternate-names "Maximum modulus principle" "Complex analysis 3.55")
  (lookup-keys "mean value property" "maximum modulus" "connected open set" "constant")
  (by claude))

;; (by claude)
(theorem holomorphic-maximum-modulus
  (type "proposition")
  (alternate-names "Maximum modulus principle" "Complex analysis 3.55")
  (lookup-keys "holomorphic" "maximum modulus" "constant")
  (by claude))

;; (by claude)
(theorem mvp-maximum-modulus-closure
  (type "corollary")
  (alternate-names "Complex analysis 3.56")
  (lookup-keys "maximum modulus" "boundary" "bounded domain" "mean value property")
  (by claude))

;; (by claude)
(theorem schwarz-lemma
  (type "proposition")
  (alternate-names "Schwarz's lemma" "Complex analysis 3.57")
  (lookup-keys "unit disc" "holomorphic" "rotation" "fixed origin")
  (by claude))

;; (by claude)
(theorem gamma-holomorphic
  (type "proposition")
  (alternate-names "Complex analysis 3.59")
  (lookup-keys "gamma function" "holomorphic" "right half plane")
  (by claude))

;; (by claude)
(theorem gamma-analytic-continuation
  (type "proposition")
  (alternate-names "Complex analysis 3.60")
  (lookup-keys "gamma function" "analytic continuation" "functional equation")
  (by claude))

;; (by claude)
(theorem corollary-3-61
  (type "corollary")
  (alternate-names "Complex analysis 3.61")
  (lookup-keys "gamma function" "zeros" "nonvanishing")
  (by claude))

;; (by claude)
(theorem laurent-holomorphic
  (type "proposition")
  (alternate-names "Complex analysis 4.1")
  (lookup-keys "laurent series" "annulus" "holomorphic")
  (by claude))

;; (by claude)
(theorem laurent-coefficients
  (type "proposition")
  (alternate-names "Complex analysis 4.2")
  (lookup-keys "laurent coefficients" "circle integral" "fourier coefficients")
  (by claude))

;; (by claude)
(theorem riemann-removable-singularity
  (type "proposition")
  (alternate-names "Riemann's removable singularity theorem" "Complex analysis 4.3")
  (lookup-keys "removable singularity" "bounded" "punctured neighbourhood")
  (by claude))

;; (by claude)
(theorem outer-kernel-integral-series
  (type "lemma")
  (alternate-names "Complex analysis 4.4")
  (lookup-keys "cauchy type integral" "power series" "series in 1/(u - xi)")
  (by claude))

;; (by claude)
(theorem laurent-expansion
  (type "proposition")
  (alternate-names "Laurent's theorem" "Complex analysis 4.5")
  (lookup-keys "laurent series" "annulus" "normal convergence" "holomorphic")
  (by claude))

;; (by claude)
(theorem laurent-punctured-iff
  (type "corollary")
  (alternate-names "Complex analysis 4.6")
  (lookup-keys "laurent series" "punctured disc" "holomorphic")
  (by claude))

;; (by claude)
(theorem meromorphic-poles-finite-in-compact
  (type "proposition")
  (alternate-names "Complex analysis 4.11")
  (lookup-keys "meromorphic" "poles" "compact set" "countable")
  (by claude))

;; (by claude)
(theorem meromorphic-on-sum
  (type "proposition")
  (alternate-names "Complex analysis 4.12")
  (lookup-keys "meromorphic functions" "field" "sum")
  (by claude))

;; (by claude)
(theorem meromorphic-on-product
  (type "proposition")
  (alternate-names "Complex analysis 4.12")
  (lookup-keys "meromorphic functions" "field" "product")
  (by claude))

;; (by claude)
(theorem meromorphic-on-recip
  (type "proposition")
  (alternate-names "Complex analysis 4.12")
  (lookup-keys "meromorphic functions" "field" "reciprocal")
  (by claude))

;; (by claude)
(theorem casorati-weierstrass
  (type "theorem")
  (alternate-names "Casorati-Weierstrass theorem" "Complex analysis 4.13")
  (lookup-keys "essential singularity" "dense image" "punctured neighbourhood")
  (by claude))

;; (by claude)
(theorem residue-theorem
  (type "proposition")
  (alternate-names "Residue theorem" "Complex analysis 4.15")
  (lookup-keys "residue" "meromorphic" "closed path" "winding number")
  (by claude))

;; (by claude)
(theorem log-derivative-residue-at-zero
  (type "proposition")
  (alternate-names "Complex analysis 4.17")
  (lookup-keys "logarithmic derivative" "residue" "zero" "order")
  (by claude))

;; (by claude)
(theorem log-derivative-residue-at-pole
  (type "proposition")
  (alternate-names "Complex analysis 4.17")
  (lookup-keys "logarithmic derivative" "residue" "pole" "order")
  (by claude))

;; (by claude)
(theorem argument-principle
  (type "proposition")
  (alternate-names "Argument principle" "Complex analysis 4.19")
  (lookup-keys "zeros and poles" "logarithmic derivative" "winding number" "meromorphic")
  (by claude))

;; (by claude)
(theorem rouche-theorem
  (type "proposition")
  (alternate-names "Rouche's theorem" "Complex analysis 4.20")
  (lookup-keys "zeros and poles" "meromorphic" "winding number" "perturbation")
  (by claude))

;; (by claude)
(theorem zeros-enclosed-count
  (type "corollary")
  (alternate-names "Complex analysis 4.21")
  (lookup-keys "counting zeros" "logarithmic integral" "simple closed path")
  (by claude))

;; (by claude)
(theorem zeros-count-winding
  (type "proposition")
  (alternate-names "Complex analysis 4.24")
  (lookup-keys "counting solutions" "winding number" "multiplicity")
  (by claude))

;; (by claude)
(theorem local-n-to-one
  (type "theorem")
  (alternate-names "Complex analysis 4.25")
  (lookup-keys "local structure" "multiplicity" "n-to-one" "holomorphic map")
  (by claude))

;; (by claude)
(theorem open-mapping-theorem-holomorphic
  (type "corollary")
  (alternate-names "Open mapping theorem" "Complex analysis 4.26")
  (lookup-keys "holomorphic" "open map" "nonconstant" "connected open set")
  (by claude))

;; (by claude)
(theorem holomorphic-inverse-function-theorem
  (type "proposition")
  (alternate-names "Inverse function theorem" "Complex analysis 4.27")
  (lookup-keys "holomorphic inverse" "nonzero derivative" "local bijection")
  (by claude))

;; (by claude)
(theorem locally-compact-separable-exhaustion
  (type "lemma")
  (alternate-names "Complex analysis 5.1")
  (lookup-keys "compact exhaustion" "locally compact" "separable metric space")
  (by claude))

;; (by claude)
(theorem cc-cont-fns-frechet
  (type "proposition")
  (alternate-names "Complex analysis 5.2")
  (lookup-keys "frechet space" "continuous functions" "uniform convergence on compacta" "seminorms")
  (by claude))

;; (by claude)
(theorem diff-operator-cont-lin
  (type "observation")
  (alternate-names "Functional analysis Exercise 8.12")
  (lookup-keys "differential operator" "holomorphic coefficients" "uniform convergence on compacta" "continuous linear map")
  (by claude))

;; (by claude)
(theorem ck-net-converges-iff
  (type "proposition")
  (alternate-names "Topological vector spaces 1.8")
  (lookup-keys "c^k functions" "seminorms" "uniform convergence on compacta" "derivatives")
  (by claude))

;; (by claude)
(theorem ck-complete
  (type "proposition")
  (alternate-names "Topological vector spaces 5.2")
  (lookup-keys "c^k functions" "complete" "seminorms" "cauchy net")
  (by claude))

;; (by claude)
(theorem smooth-complete
  (type "proposition")
  (alternate-names "Topological vector spaces 5.2")
  (lookup-keys "smooth functions" "complete" "seminorms" "cauchy net")
  (by claude))

;; (by claude)
(theorem cc-hol-fns-closed
  (type "proposition")
  (alternate-names "Complex analysis 5.3")
  (lookup-keys "holomorphic functions" "closed subspace" "compact convergence")
  (by claude))

;; (by claude)
(theorem cc-montel-compact
  (type "theorem")
  (alternate-names "Montel's theorem" "Complex analysis 5.7")
  (lookup-keys "holomorphic functions" "bounded set" "compact" "normal family")
  (by claude))

;; (by claude)
(theorem cc-montel
  (type "theorem")
  (alternate-names "Montel's theorem" "Complex analysis 5.7")
  (lookup-keys "holomorphic functions" "bounded sequence" "convergent subsequence" "normal family")
  (by claude))

;; (by claude)
(theorem cc-hol-bounded-equicontinuous
  (type "proposition")
  (alternate-names "Complex analysis 5.8")
  (lookup-keys "holomorphic functions" "bounded set" "equicontinuous")
  (by claude))

;; CHECK: stated on a compact subset of C with a dense sequence, not on a general X; the notes' form is cc-equicont-dense-set-converges
;; (by claude)
(theorem cc-unif-cauchy-on-compact
  (type "lemma")
  (alternate-names "Complex analysis 5.13")
  (lookup-keys "equicontinuous sequence" "dense set" "uniform convergence" "compact")
  (by claude))

;; (by claude)
(theorem cc-montel-pointwise-limit
  (type "corollary")
  (alternate-names "Complex analysis 5.19")
  (lookup-keys "bounded sequence" "pointwise limit" "uniform convergence on compacta" "holomorphic")
  (by claude))

;; (by claude)
(theorem cc-deriv-continuous-on-hol
  (type "proposition")
  (alternate-names "Complex analysis 5.20")
  (lookup-keys "differentiation operator" "continuous" "holomorphic functions")
  (by claude))

;; (by claude)
(theorem cc-deriv-seminorm-estimate
  (type "lemma")
  (alternate-names "Complex analysis 5.21")
  (lookup-keys "seminorm" "derivative estimate" "compact set")
  (by claude))

;; (by claude)
(theorem cc-series-holomorphic
  (type "proposition")
  (alternate-names "Complex analysis 5.22")
  (lookup-keys "series of holomorphic functions" "normal convergence" "termwise differentiation")
  (by claude))

;; (by claude)
(theorem cc-hurwitz
  (type "proposition")
  (alternate-names "Hurwitz's theorem" "Complex analysis 5.23")
  (lookup-keys "nowhere vanishing" "limit" "holomorphic functions" "connected open set")
  (by claude))

;; (by claude)
(theorem cc-hurwitz-value
  (type "observation")
  (alternate-names "Hurwitz's theorem" "Complex analysis 5.24")
  (lookup-keys "omitted value" "limit" "holomorphic functions")
  (by claude))

;; (by claude)
(theorem cc-hurwitz-injective
  (type "proposition")
  (alternate-names "Complex analysis 5.25")
  (lookup-keys "injective" "limit" "holomorphic functions" "univalent")
  (by claude))

;; (by claude)
(theorem laurent-coef-cont-lin
  (type "proposition")
  (alternate-names "Complex analysis 5.26")
  (lookup-keys "laurent coefficient" "continuous linear functional" "holomorphic functions")
  (by claude))

;; (by claude)
(theorem lemma-6-4
  (type "lemma")
  (alternate-names "Complex analysis 6.4")
  (lookup-keys "infinite product" "logarithm" "convergence")
  (by claude))

;; (by claude)
(theorem abs-convergent-product
  (type "proposition")
  (alternate-names "Complex analysis 6.6")
  (lookup-keys "infinite product" "absolutely summable" "convergence")
  (by claude))

;; (by claude)
(theorem prop-6-8
  (type "proposition")
  (alternate-names "Complex analysis 6.8")
  (lookup-keys "infinite product" "logarithm" "absolute summability")
  (by claude))

;; (by claude)
(theorem corollary-6-9
  (type "corollary")
  (alternate-names "Complex analysis 6.9")
  (lookup-keys "infinite product" "absolute convergence" "rearrangement")
  (by claude))

;; (by claude)
(theorem prop-6-11
  (type "proposition")
  (alternate-names "Complex analysis 6.11")
  (lookup-keys "infinite product" "normal convergence" "zeros")
  (by claude))

;; (by claude)
(theorem prop-6-12
  (type "proposition")
  (alternate-names "Complex analysis 6.12")
  (lookup-keys "infinite product" "normal convergence" "continuous")
  (by claude))

;; (by claude)
(theorem corollary-6-13
  (type "corollary")
  (alternate-names "Complex analysis 6.13")
  (lookup-keys "infinite product" "holomorphic" "not identically zero")
  (by claude))

;; (by claude)
(theorem prop-6-14
  (type "proposition")
  (alternate-names "Complex analysis 6.14")
  (lookup-keys "infinite product" "series" "normal convergence")
  (by claude))

;; (by claude)
(theorem corollary-6-16
  (type "corollary")
  (alternate-names "Complex analysis 6.16")
  (lookup-keys "infinite product" "logarithm" "normal convergence")
  (by claude))

;; (by claude)
(theorem prop-6-17
  (type "proposition")
  (alternate-names "Complex analysis 6.17")
  (lookup-keys "infinite product" "logarithmic derivative" "holomorphic")
  (by claude))

;; (by claude)
(theorem entire-nonvanishing-iff-exp
  (type "lemma")
  (alternate-names "Complex analysis 6.19")
  (lookup-keys "entire function" "nonvanishing" "exponential")
  (by claude))

;; (by claude)
(theorem theorem-6-20
  (type "theorem")
  (alternate-names "Weierstrass product theorem" "Complex analysis 6.20")
  (lookup-keys "entire function" "prescribed zeros" "elementary factors" "infinite product")
  (by claude))

;; (by claude)
(theorem theorem-6-21
  (type "theorem")
  (alternate-names "Weierstrass factorization theorem" "Complex analysis 6.21")
  (lookup-keys "entire function" "zeros" "elementary factors" "infinite product")
  (by claude))

;; (by claude)
(theorem prop-6-22
  (type "proposition")
  (alternate-names "Complex analysis 6.22")
  (lookup-keys "canonical product" "genus" "uniqueness" "entire function")
  (by claude))

;; (by claude)
(theorem lattice-coset-power-sum-finite
  (type "lemma")
  (alternate-names "Complex analysis 6.25")
  (lookup-keys "lattice" "coset" "lattice sum" "convergence")
  (by claude))

;; (by claude)
(theorem lattice-sum-cube
  (type "lemma")
  (alternate-names "Complex analysis 6.25")
  (lookup-keys "lattice" "lattice sum" "convergence")
  (by claude))

;; (by claude)
(theorem proposition-6-28
  (type "proposition")
  (alternate-names "Complex analysis 6.28")
  (lookup-keys "gamma function" "meromorphic" "simple poles" "infinite product")
  (by claude))

;; (by claude)
(theorem proposition-6-29
  (type "proposition")
  (alternate-names "Complex analysis 6.29")
  (lookup-keys "gamma function" "euler integral" "infinite product")
  (by claude))

;; (by claude)
(theorem weierstrass-p-normal
  (type "proposition")
  (alternate-names "Weierstrass p-function" "Complex analysis 7.2")
  (lookup-keys "weierstrass p-function" "lattice" "normal convergence" "double pole")
  (by claude))

;; CHECK: existence of the function; the normal convergence of (190) is weierstrass-p-normal
;; (by claude)
(theorem weierstrass-p
  (type "proposition")
  (alternate-names "Complex analysis 7.2")
  (lookup-keys "weierstrass p-function" "lattice" "normal convergence" "poles")
  (by claude))

;; (by claude)
(theorem elliptic-exc-parallelogram-finite
  (type "proposition")
  (alternate-names "Complex analysis 7.5")
  (lookup-keys "elliptic function" "fundamental parallelogram" "zeros and poles" "finite")
  (by claude))

;; (by claude)
(theorem elliptic-degree-sum-lattice
  (type "proposition")
  (alternate-names "Complex analysis 7.7")
  (lookup-keys "elliptic function" "fundamental parallelogram" "degree" "sum of orders")
  (by claude))

;; (by claude)
(theorem elliptic-weighted-degree-sum-lattice
  (type "proposition")
  (alternate-names "Complex analysis 7.15")
  (lookup-keys "elliptic function" "fundamental parallelogram" "zeros and poles" "lattice point")
  (by claude))

;; (by claude)
(theorem elliptic-exc-fp-finite
  (type "proposition")
  (alternate-names "Complex analysis 7.5")
  (lookup-keys "elliptic function" "fundamental parallelogram" "zeros and poles" "finite")
  (by claude))

;; (by claude)
(theorem elliptic-degree-sum-any
  (type "proposition")
  (alternate-names "Complex analysis 7.7")
  (lookup-keys "elliptic function" "fundamental parallelogram" "degree" "zeros and poles")
  (by claude))

;; (by claude)
(theorem elliptic-weighted-degree-sum-any
  (type "proposition")
  (alternate-names "Complex analysis 7.15")
  (lookup-keys "elliptic function" "zeros and poles" "lattice" "weighted sum")
  (by claude))

;; (by claude)
(theorem elliptic-prescribed-degrees-at-points
  (type "observation")
  (alternate-names "Abel's theorem" "Complex analysis 7.16")
  (lookup-keys "elliptic function" "divisor" "existence" "prescribed zeros and poles")
  (by claude))

;; CHECK: Abel's theorem is the classical name of the pair of conditions and their converse; here the converse (existence) half, the degrees given by DIV-DEG; the form with distinct points is elliptic-prescribed-degrees-at-points
;; (by claude)
(theorem elliptic-divisor-exists
  (type "observation")
  (alternate-names "Abel's theorem" "Complex analysis 7.16")
  (lookup-keys "elliptic function" "divisor" "existence" "lattice")
  (by claude))

;; CHECK: row is about Riemann surfaces; diff-on-local is the plane case (open subsets of C), row partial
;; (by claude)
(theorem diff-on-local
  (type "proposition")
  (alternate-names "Complex analysis 10.5")
  (lookup-keys "holomorphic" "local property" "open cover")
  (by claude))

;; (by claude)
(theorem disc-automorphism-is-rotation
  (type "lemma")
  (alternate-names "Complex analysis 10.11")
  (lookup-keys "unit disc" "automorphism" "rotation")
  (by claude))

;; (by claude)
(theorem sc-bounded-simple
  (type "proposition")
  (alternate-names "Complex analysis 10.16")
  (lookup-keys "simply connected" "injective holomorphic" "bounded" "riemann mapping")
  (by claude))

;; (by claude)
(theorem sc-simple-into-disc
  (type "corollary")
  (alternate-names "Complex analysis 10.17")
  (lookup-keys "simply connected" "injective holomorphic" "unit disc" "riemann mapping")
  (by claude))

;; (by claude)
(theorem diff-on-implies-continuous
  (type "proposition")
  (alternate-names "Complex analysis 2.2")
  (lookup-keys "differentiable" "continuous" "open set" "normed field")
  (by claude))

;; (by claude)
(theorem diff-on-chain
  (type "proposition")
  (alternate-names "Chain rule" "Complex analysis 2.4")
  (lookup-keys "chain rule" "composition" "differentiable" "holomorphic" "normed field")
  (by claude))

;; (by claude)
(theorem equicont-set-ptwise-iff-unif-on-compacta
  (type "proposition")
  (alternate-names "Complex analysis 5.14")
  (lookup-keys "equicontinuous" "pointwise convergence" "uniform convergence on compacta" "locally compact")
  (by claude))

;;; ===== construction-of-measures =====
;; (by claude)
(theorem finite-algebra-atoms
  (type "proposition")
  (alternate-names "Construction of measures 1.2")
  (lookup-keys "algebra of sets" "finite algebra" "atoms" "partition")
  (by claude))

;; (by claude)
(theorem finite-unions-algebra
  (type "proposition")
  (alternate-names "Construction of measures 1.4")
  (lookup-keys "semi-algebra" "finite unions" "algebra of sets")
  (by claude))

;; (by claude)
(theorem rn-rectangles-finite-unions-algebra
  (type "corollary")
  (alternate-names "Construction of measures 1.6")
  (lookup-keys "rectangles" "r^n" "finite unions" "algebra of sets")
  (by claude))

;; (by claude)
(theorem algebra-monotone-union-sigma-algebra
  (type "proposition")
  (alternate-names "Construction of measures 1.11")
  (lookup-keys "algebra of sets" "monotone union" "sigma-algebra")
  (by claude))

;; (by claude)
(theorem monotone-class-theorem
  (type "theorem")
  (alternate-names "Monotone class theorem" "Construction of measures 1.13")
  (lookup-keys "monotone class" "sigma-algebra generated" "algebra of sets")
  (by claude))

;; (by claude)
(theorem pullback-sigma-algebra
  (type "proposition")
  (alternate-names "Construction of measures 1.14")
  (lookup-keys "pullback" "inverse image" "sigma-algebra" "measurable map")
  (by claude))

;; (by claude)
(theorem measure-continuity-from-below
  (type "proposition")
  (alternate-names "Construction of measures 1.17")
  (lookup-keys "measure" "continuity from below" "increasing sequence" "countably additive")
  (by claude))

;; (by claude)
(theorem measure-continuity-from-above
  (type "proposition")
  (alternate-names "Construction of measures 1.18")
  (lookup-keys "measure" "continuity from above" "decreasing sequence" "finite measure")
  (by claude))

;; (by claude)
(theorem measure-pushforward
  (type "proposition")
  (alternate-names "Construction of measures 1.19")
  (lookup-keys "push-forward" "image measure" "measurable map")
  (by claude))

;; (by claude)
(theorem pullback-measure-exists-unique
  (type "proposition")
  (alternate-names "Construction of measures 1.22")
  (lookup-keys "pullback measure" "surjection" "existence" "uniqueness")
  (by claude))

;; (by claude)
(theorem vitali-no-invariant-measure
  (type "proposition")
  (alternate-names "Construction of measures 1.23")
  (lookup-keys "vitali set" "translation invariant" "non-measurable" "all subsets of r")
  (by claude))

;; (by claude)
(theorem measurable-map-ptwise-limit
  (type "proposition")
  (alternate-names "Construction of measures 2.3")
  (lookup-keys "measurable function" "pointwise limit" "separable metric space")
  (by claude))

;; (by claude)
(theorem step-map-approximation
  (type "proposition")
  (alternate-names "Construction of measures 2.5")
  (lookup-keys "step function" "uniform limit" "measurable function" "separable metric space")
  (by claude))

;; (by claude)
(theorem measurable-continuous-combination
  (type "proposition")
  (alternate-names "Construction of measures 2.6")
  (lookup-keys "measurable function" "continuous combination" "composition")
  (by claude))

;; (by claude)
(theorem integral-unique
  (type "theorem")
  (alternate-names "Construction of measures 2.7")
  (lookup-keys "integral" "non-negative function" "uniqueness" "characterization")
  (by claude))

;; (by claude)
(theorem conull-countable-inter
  (type "proposition")
  (alternate-names "Construction of measures 2.9")
  (lookup-keys "conull set" "null set" "countable intersection" "almost everywhere")
  (by claude))

;; (by claude)
(theorem integral-ae-eq
  (type "proposition")
  (alternate-names "Construction of measures 2.10")
  (lookup-keys "integral" "almost everywhere equal" "non-negative function")
  (by claude))

;; (by claude)
(theorem integral-simple-approx
  (type "proposition")
  (alternate-names "Construction of measures 2.13")
  (lookup-keys "step function" "monotone approximation" "non-negative measurable function")
  (by claude))

;; CHECK: named in rows 2.15 (home) and 2.16 (the MCT itself); type from 2.16 is proposition in the notes, set to theorem for the standard name -- confirm
;; (by claude)
(theorem monotone-convergence
  (type "theorem")
  (alternate-names "Monotone convergence theorem" "Beppo Levi theorem" "Construction of measures 2.16" "Construction of measures 2.15")
  (lookup-keys "integral" "nondecreasing sequence" "limit of integrals" "non-negative function")
  (by claude))

;; (by claude)
(theorem hoelder
  (type "proposition")
  (alternate-names "Hoelder's inequality" "Construction of measures 2.17")
  (lookup-keys "inequality" "conjugate exponents" "integral of a product" "l^p")
  (by claude))

;; (by claude)
(theorem young-scaled
  (type "lemma")
  (alternate-names "Young's inequality" "Construction of measures 2.18")
  (lookup-keys "inequality" "conjugate exponents" "product bound")
  (by claude))

;; (by claude)
(theorem minkowski
  (type "proposition")
  (alternate-names "Minkowski's inequality" "Construction of measures 2.19")
  (lookup-keys "inequality" "triangle inequality" "l^p norm")
  (by claude))

;; (by claude)
(theorem rintegral-ae-eq
  (type "proposition")
  (alternate-names "Construction of measures 2.21")
  (lookup-keys "integral" "almost everywhere equal" "real-valued function")
  (by claude))

;; (by claude)
(theorem lp-vector-space
  (type "theorem")
  (alternate-names "Construction of measures 2.22")
  (lookup-keys "l^p" "seminorm" "vector space" "integrable power")
  (by claude))

;; (by claude)
(theorem integral-finite-ae-finite
  (type "proposition")
  (alternate-names "Construction of measures 2.23")
  (lookup-keys "integral" "finite almost everywhere" "non-negative function")
  (by claude))

;; (by claude)
(theorem rintegral-nonneg-on-sets-null
  (type "proposition")
  (alternate-names "Construction of measures 2.24")
  (lookup-keys "integral over a set" "nonnegative almost everywhere" "integrable function")
  (by claude))

;; (by claude)
(theorem fatou
  (type "theorem")
  (alternate-names "Fatou's lemma" "Construction of measures 2.26")
  (lookup-keys "liminf" "integral" "non-negative function" "inequality")
  (by claude))

;; (by claude)
(theorem dominated-convergence
  (type "proposition")
  (alternate-names "Dominated convergence theorem" "Lebesgue dominated convergence theorem" "Construction of measures 2.28")
  (lookup-keys "integral" "limit" "dominating function" "almost everywhere convergence")
  (by claude))

;; (by claude)
(theorem lp-dominated-convergence
  (type "corollary")
  (alternate-names "Construction of measures 2.29")
  (lookup-keys "dominated convergence" "l^p" "norm convergence")
  (by claude))

;; (by claude)
(theorem step-functions-dense-lp
  (type "corollary")
  (alternate-names "Construction of measures 2.30")
  (lookup-keys "step function" "dense" "l^p")
  (by claude))

;; (by claude)
(theorem linf-is-l1-dual
  (type "proposition")
  (alternate-names "Construction of measures 2.31")
  (lookup-keys "l^infinity" "l^1" "dual space" "sigma-finite" "isometric isomorphism")
  (by claude))

;; (by claude)
(theorem pfw-change-of-variables
  (type "proposition")
  (alternate-names "Construction of measures 2.32")
  (lookup-keys "change of variables" "push-forward" "integral")
  (by claude))

;; (by claude)
(theorem measure-isomorphism-lp-isomorphism
  (type "corollary")
  (alternate-names "Construction of measures 2.35")
  (lookup-keys "measure isomorphism" "l^p" "composition" "isomorphism")
  (by claude))

;; (by claude)
(theorem complete-iff-symdiff
  (type "proposition")
  (alternate-names "Construction of measures 3.2")
  (lookup-keys "complete measure" "null set" "symmetric difference")
  (by claude))

;; (by claude)
(theorem completion-sigma-algebra
  (type "proposition")
  (alternate-names "Construction of measures 3.3")
  (lookup-keys "completion" "complete measure" "null set" "extension")
  (by claude))

;; (by claude)
(theorem completion-measure-unique
  (type "proposition")
  (alternate-names "Construction of measures 3.3")
  (lookup-keys "completion" "extension" "uniqueness")
  (by claude))

;; (by claude)
(theorem complete-extends-completion
  (type "proposition")
  (alternate-names "Construction of measures 3.4")
  (lookup-keys "complete measure" "completion" "restriction" "extension")
  (by claude))

;; (by claude)
(theorem fn-x-section-measurable
  (type "proposition")
  (alternate-names "Construction of measures 3.5")
  (lookup-keys "section" "product sigma-algebra" "measurable function")
  (by claude))

;; (by claude)
(theorem fubini
  (type "theorem")
  (alternate-names "Fubini's theorem" "Tonelli's theorem" "Construction of measures 3.7")
  (lookup-keys "iterated integral" "product measure" "sigma-finite" "non-negative function")
  (by claude))

;; (by claude)
(theorem product-measure-is-measure
  (type "proposition")
  (alternate-names "Construction of measures 3.8")
  (lookup-keys "product measure" "iterated integral" "rectangle")
  (by claude))

;; (by claude)
(theorem radon-nikodym
  (type "theorem")
  (alternate-names "Radon-Nikodym theorem" "Construction of measures 3.10")
  (lookup-keys "absolutely continuous" "density" "sigma-finite" "derivative of measures")
  (by claude))

;; (by claude)
(theorem jordan-decomposition
  (type "proposition")
  (alternate-names "Jordan decomposition" "Construction of measures 3.12")
  (lookup-keys "signed measure" "positive variation" "negative variation")
  (by claude))

;; (by claude)
(theorem signed-measure-one-variation-finite
  (type "corollary")
  (alternate-names "Construction of measures 3.13")
  (lookup-keys "signed measure" "positive variation" "negative variation" "finite")
  (by claude))

;; (by claude)
(theorem polar-decomposition-exists
  (type "proposition")
  (alternate-names "Construction of measures 3.17")
  (lookup-keys "complex measure" "total variation" "polar decomposition" "density")
  (by claude))

;; (by claude)
(theorem polar-decomposition-unique
  (type "proposition")
  (alternate-names "Construction of measures 3.17")
  (lookup-keys "complex measure" "total variation" "polar decomposition" "uniqueness")
  (by claude))

;; CHECK: row ref "4.2 (corollary)": the table says the statement is not in the notes (ours, 2026-10-10); no citation given
;; (by claude)
(theorem lebesgue-translation-invariant
  (type "corollary")
  (alternate-names )
  (lookup-keys "lebesgue measure" "translation invariant" "borel measure" "multiple")
  (by claude))

;; (by claude)
(theorem caratheodory-measure
  (type "proposition")
  (alternate-names "Caratheodory's theorem" "Construction of measures 4.4")
  (lookup-keys "outer measure" "caratheodory measurable" "sigma-algebra" "countably additive")
  (by claude))

;; (by claude)
(theorem caratheodory-measurable-sigma-algebra
  (type "proposition")
  (alternate-names "Caratheodory's theorem" "Construction of measures 4.4")
  (lookup-keys "outer measure" "caratheodory measurable" "sigma-algebra")
  (by claude))

;; (by claude)
(theorem outer-measure-disjoint-additive
  (type "lemma")
  (alternate-names "Construction of measures 4.5")
  (lookup-keys "outer measure" "disjoint" "measurable sets" "additivity")
  (by claude))

;; (by claude)
(theorem method-i-outer-is-outer-measure
  (type "proposition")
  (alternate-names "Construction of measures 4.7")
  (lookup-keys "method i" "outer measure" "pre-measure" "covering")
  (by claude))

;; (by claude)
(theorem method-i-outer-extends
  (type "proposition")
  (alternate-names "Construction of measures 4.10")
  (lookup-keys "method i" "outer measure" "extension" "measurable")
  (by claude))

;; (by claude)
(theorem method-i-outer-caratheodory-complete
  (type "corollary")
  (alternate-names "Construction of measures 4.11")
  (lookup-keys "method i" "complete measure" "completion" "caratheodory")
  (by claude))

;; (by claude)
(theorem method-i-outer-sigma-finite-completion
  (type "proposition")
  (alternate-names "Construction of measures 4.12")
  (lookup-keys "method i" "sigma-finite" "completion" "caratheodory")
  (by claude))

;; (by claude)
(theorem method-i-outer-measurable-iff-finite
  (type "proposition")
  (alternate-names "Construction of measures 4.13")
  (lookup-keys "method i" "measurable" "finite measure" "test sets")
  (by claude))

;; (by claude)
(theorem local-measure-outer-extends
  (type "proposition")
  (alternate-names "Construction of measures 4.16")
  (lookup-keys "local measure" "method i" "extension" "measurable")
  (by claude))

;; (by claude)
(theorem local-measure-extensions-agree
  (type "proposition")
  (alternate-names "Construction of measures 4.17")
  (lookup-keys "local measure" "extension" "uniqueness" "sigma-ring")
  (by claude))

;; (by claude)
(theorem local-measure-max-extension
  (type "proposition")
  (alternate-names "Construction of measures 4.18")
  (lookup-keys "local measure" "extension" "maximal" "method i")
  (by claude))

;; (by claude)
(theorem local-measure-min-extension
  (type "proposition")
  (alternate-names "Construction of measures 4.22")
  (lookup-keys "local measure" "extension" "minimal" "locally null")
  (by claude))

;; (by claude)
(theorem method-ii-metric-outer-measure
  (type "proposition")
  (alternate-names "Construction of measures 4.23")
  (lookup-keys "method ii" "metric outer measure" "separated sets")
  (by claude))

;; (by claude)
(theorem borel-sets-caratheodory-measurable
  (type "proposition")
  (alternate-names "Construction of measures 4.26")
  (lookup-keys "metric outer measure" "borel set" "measurable")
  (by claude))

;; (by claude)
(theorem metric-outer-measure-separated-sum
  (type "lemma")
  (alternate-names "Construction of measures 4.27")
  (lookup-keys "metric outer measure" "positively separated" "countable additivity")
  (by claude))

;; (by claude)
(theorem metric-outer-layers-limit
  (type "lemma")
  (alternate-names "Construction of measures 4.28")
  (lookup-keys "metric outer measure" "closed set" "layers" "limit")
  (by claude))

;; (by claude)
(theorem hausdorff-compare
  (type "proposition")
  (alternate-names "Construction of measures 4.32")
  (lookup-keys "hausdorff measure" "comparable metrics" "inequality")
  (by claude))

;; (by claude)
(theorem hausdorff-phi-compare
  (type "proposition")
  (alternate-names "Construction of measures 4.38")
  (lookup-keys "hausdorff measure" "doubling function" "comparable metrics")
  (by claude))

;; (by claude)
(theorem doubling-iff-boundedly-equivalent
  (type "proposition")
  (alternate-names "Construction of measures 4.44")
  (lookup-keys "doubling function" "bounded equivalence" "gauge function")
  (by claude))

;; (by claude)
(theorem hausdorff-dim-unique
  (type "proposition")
  (alternate-names "Construction of measures 4.53")
  (lookup-keys "hausdorff dimension" "uniqueness" "hausdorff measure")
  (by claude))

;; (by claude)
(theorem hausdorff-dim-local
  (type "proposition")
  (alternate-names "Construction of measures 4.54")
  (lookup-keys "hausdorff dimension" "local" "separable" "balls")
  (by claude))

;; (by claude)
(theorem hausdorff-phi-subspace
  (type "proposition")
  (alternate-names "Construction of measures 4.55")
  (lookup-keys "hausdorff measure" "subspace" "borel subset" "restriction")
  (by claude))

;; (by claude)
(theorem borel-sets-subspace
  (type "proposition")
  (alternate-names "Construction of measures 5.2")
  (lookup-keys "borel set" "subspace" "trace sigma-algebra")
  (by claude))

;; (by claude)
(theorem borel-sets-product
  (type "proposition")
  (alternate-names "Construction of measures 5.3")
  (lookup-keys "borel set" "product" "separable metric space")
  (by claude))

;; (by claude)
(theorem nested-closed-intersection
  (type "proposition")
  (alternate-names "Construction of measures 5.6")
  (lookup-keys "sieve" "closed sets" "singleton intersection" "complete metric space")
  (by claude))

;; (by claude)
(theorem souslin-iff-baire-image
  (type "proposition")
  (alternate-names "Construction of measures 5.10")
  (lookup-keys "souslin set" "baire space" "continuous image")
  (by claude))

;; (by claude)
(theorem complete-separable-souslin
  (type "lemma")
  (alternate-names "Construction of measures 5.12")
  (lookup-keys "souslin set" "polish space" "complete separable metric space")
  (by claude))

;; (by claude)
(theorem souslin-iff-polish-image
  (type "proposition")
  (alternate-names "Construction of measures 5.14")
  (lookup-keys "souslin set" "polish space" "continuous image")
  (by claude))

;; (by claude)
(theorem souslin-continuous-image
  (type "corollary")
  (alternate-names "Construction of measures 5.15")
  (lookup-keys "souslin set" "continuous image" "complete metric space")
  (by claude))

;; (by claude)
(theorem souslin-countable-union
  (type "proposition")
  (alternate-names "Construction of measures 5.16")
  (lookup-keys "souslin set" "countable union" "closure properties")
  (by claude))

;; (by claude)
(theorem souslin-countable-intersection
  (type "proposition")
  (alternate-names "Construction of measures 5.16")
  (lookup-keys "souslin set" "countable intersection" "closure properties")
  (by claude))

;; (by claude)
(theorem borel-polish-souslin
  (type "corollary")
  (alternate-names "Construction of measures 5.17")
  (lookup-keys "borel set" "souslin set" "polish space")
  (by claude))

;; (by claude)
(theorem polish-open-souslin
  (type "lemma")
  (alternate-names "Construction of measures 5.18")
  (lookup-keys "open set" "polish space" "souslin set")
  (by claude))

;; (by claude)
(theorem lusin-disjoint-union
  (type "proposition")
  (alternate-names "Construction of measures 5.20")
  (lookup-keys "lusin set" "disjoint union" "closure properties")
  (by claude))

;; (by claude)
(theorem lusin-countable-intersection
  (type "proposition")
  (alternate-names "Construction of measures 5.20")
  (lookup-keys "lusin set" "countable intersection" "closure properties")
  (by claude))

;; (by claude)
(theorem borel-polish-lusin
  (type "corollary")
  (alternate-names "Construction of measures 5.21")
  (lookup-keys "borel set" "lusin set" "polish space")
  (by claude))

;; CHECK: home row is 5.21 (borel-from-inter-disjoint-union listed there as a helper); labelled with the 5.23 citation, which is the statement it proves
;; (by claude)
(theorem borel-from-inter-disjoint-union
  (type "lemma")
  (alternate-names "Construction of measures 5.23")
  (lookup-keys "borel set" "open sets" "countable intersection" "disjoint union")
  (by claude))

;; (by claude)
(theorem souslin-separation
  (type "proposition")
  (alternate-names "Lusin separation theorem" "Construction of measures 5.25")
  (lookup-keys "souslin set" "borel separation" "disjoint")
  (by claude))

;; (by claude)
(theorem souslin-theorem
  (type "corollary")
  (alternate-names "Souslin's theorem" "Suslin's theorem" "Construction of measures 5.26")
  (lookup-keys "borel set" "souslin set" "complement")
  (by claude))

;; (by claude)
(theorem souslin-disjoint-envelopes
  (type "corollary")
  (alternate-names "Construction of measures 5.27")
  (lookup-keys "souslin set" "disjoint" "borel envelope" "separation")
  (by claude))

;; CHECK: 5.28 has 9 names (dense-piece-*, dense-cell-*) with no single main statement; dense-piece-borel chosen as the representative
;; (by claude)
(theorem dense-piece-borel
  (type "proposition")
  (alternate-names "Construction of measures 5.28")
  (lookup-keys "sieve" "borel partition" "diameter" "separable metric space")
  (by claude))

;; (by claude)
(theorem lusin-souslin
  (type "proposition")
  (alternate-names "Lusin-Souslin theorem" "Construction of measures 5.30")
  (lookup-keys "injective continuous image" "borel set" "complete metric space")
  (by claude))

;; (by claude)
(theorem polish-borel-iff-lusin
  (type "corollary")
  (alternate-names "Construction of measures 5.31")
  (lookup-keys "borel set" "lusin set" "polish space")
  (by claude))

;; (by claude)
(theorem injective-borel-image
  (type "theorem")
  (alternate-names "Lusin-Souslin theorem" "Construction of measures 5.32")
  (lookup-keys "injective borel map" "borel image" "polish space")
  (by claude))

;; (by claude)
(theorem graph-measurable
  (type "lemma")
  (alternate-names "Construction of measures 5.33")
  (lookup-keys "graph" "measurable map" "countably separated" "product sigma-algebra")
  (by claude))

;; (by claude)
(theorem standard-measurable-subset
  (type "proposition")
  (alternate-names "Construction of measures 5.34")
  (lookup-keys "standard borel space" "measurable subset")
  (by claude))

;; (by claude)
(theorem standard-disjoint-union
  (type "proposition")
  (alternate-names "Construction of measures 5.35")
  (lookup-keys "standard borel space" "disjoint union" "countable")
  (by claude))

;; (by claude)
(theorem countably-separated-iff
  (type "proposition")
  (alternate-names "Construction of measures 5.36")
  (lookup-keys "countably separated" "embedding" "separable metric space")
  (by claude))

;; (by claude)
(theorem standard-injection-images
  (type "corollary")
  (alternate-names "Construction of measures 5.37")
  (lookup-keys "standard borel space" "injective measurable map" "measurable isomorphism")
  (by claude))

;; (by claude)
(theorem souslin-iff-closed-family
  (type "proposition")
  (alternate-names "Construction of measures 5.38")
  (lookup-keys "souslin operation" "closed sets" "polish space")
  (by claude))

;; (by claude)
(theorem borel-closed-open-approx
  (type "proposition")
  (alternate-names "Construction of measures 5.44")
  (lookup-keys "regularity" "closed set" "open set" "approximation" "borel probability measure")
  (by claude))

;; (by claude)
(theorem borel-outer-regular
  (type "proposition")
  (alternate-names "Construction of measures 5.46")
  (lookup-keys "outer regular" "borel measure" "open set" "locally finite")
  (by claude))

;; (by claude)
(theorem borel-measure-compare-open
  (type "corollary")
  (alternate-names "Construction of measures 5.47")
  (lookup-keys "borel measure" "comparison" "open sets")
  (by claude))

;; (by claude)
(theorem regular-iff-tight
  (type "proposition")
  (alternate-names "Construction of measures 5.49")
  (lookup-keys "regular measure" "tight" "compact sets" "finite measure")
  (by claude))

;; (by claude)
(theorem polish-probability-regular
  (type "proposition")
  (alternate-names "Ulam's theorem" "Construction of measures 5.51")
  (lookup-keys "polish space" "probability measure" "regular" "tight")
  (by claude))

;; (by claude)
(theorem regular-iff-separable-support
  (type "corollary")
  (alternate-names "Construction of measures 5.52")
  (lookup-keys "regular measure" "separable support" "complete metric space")
  (by claude))

;; (by claude)
(theorem content-borel-measurable
  (type "theorem")
  (alternate-names "Construction of measures 6.8")
  (lookup-keys "content" "outer measure" "borel set" "measurable")
  (by claude))

;; (by claude)
(theorem compact-split-open-cover
  (type "lemma")
  (alternate-names "Construction of measures 6.12")
  (lookup-keys "compact set" "open cover" "hausdorff space" "splitting")
  (by claude))

;; (by claude)
(theorem riesz-markov-lc
  (type "theorem")
  (alternate-names "Riesz-Markov theorem" "Riesz representation theorem" "Construction of measures 6.21")
  (lookup-keys "radon measure" "positive linear functional" "locally compact metric space" "integral")
  (by claude))

;; CHECK: partial: compact metric case only, existence only; listed as home in 6.21, cited here for 8.24/8.32
;; (by claude)
(theorem rmz-riesz-markov
  (type "theorem")
  (alternate-names "Riesz-Markov theorem" "Riesz representation theorem" "Construction of measures 8.24" "Construction of measures 8.32")
  (lookup-keys "positive linear functional" "compact metric space" "integral" "continuous functions")
  (by claude))

;; (by claude)
(theorem riesz-markov-unique-lc
  (type "theorem")
  (alternate-names "Construction of measures 6.22")
  (lookup-keys "radon measure" "uniqueness" "borel measure" "separable locally compact")
  (by claude))

;; (by claude)
(theorem measure-ball-separable
  (type "corollary")
  (alternate-names "Construction of measures 7.6")
  (lookup-keys "ball measure" "separable" "metric measure space")
  (by claude))

;; (by claude)
(theorem ball-finite-sigma-finite
  (type "proposition")
  (alternate-names "Construction of measures 7.7")
  (lookup-keys "sigma-finite" "ball measure" "separable metric space")
  (by claude))

;; (by claude)
(theorem self-similar-dimension
  (type "proposition")
  (alternate-names "Construction of measures 7.38")
  (lookup-keys "self-similar" "dimension equation" "ahlfors regular" "sequence space")
  (by claude))

;; (by claude)
(theorem compact-closed-positive-distance
  (type "proposition")
  (alternate-names "Construction of measures A.6")
  (lookup-keys "compact set" "closed set" "positive distance" "disjoint")
  (by claude))

;; (by claude)
(theorem lipschitz-bound-iff-balls
  (type "proposition")
  (alternate-names "Construction of measures A.8")
  (lookup-keys "lipschitz comparison" "metrics" "balls")
  (by claude))

;; (by claude)
(theorem snowflake-is-metric-space
  (type "proposition")
  (alternate-names "Construction of measures A.9")
  (lookup-keys "snowflake metric" "power of a metric" "metric space")
  (by claude))

;; (by claude)
(theorem rpow-subadditive
  (type "lemma")
  (alternate-names "Construction of measures A.10")
  (lookup-keys "real power" "subadditive" "inequality")
  (by claude))

;; (by claude)
(theorem seq-space-converges-iff
  (type "proposition")
  (alternate-names "Construction of measures A.11")
  (lookup-keys "sequence space" "convergence" "coordinates" "eventually equal")
  (by claude))

;; (by claude)
(theorem coord-permute-transitive
  (type "proposition")
  (alternate-names "Construction of measures A.14")
  (lookup-keys "sequence space" "permutation group" "transitive action")
  (by claude))

;; (by claude)
(theorem ultra-seq-is-ultrametric
  (type "proposition")
  (alternate-names "Construction of measures A.15")
  (lookup-keys "ultrametric" "sequence space" "prefix metric")
  (by claude))

;; (by claude)
(theorem ultra-seq-converges-iff
  (type "proposition")
  (alternate-names "Construction of measures A.16")
  (lookup-keys "ultrametric" "sequence space" "convergence" "coordinates")
  (by claude))

;; CHECK: row ref "Lebesgue" has no notes number (the table says the result is not proven in the notes); no citation
;; (by claude)
(theorem lebesgue-metric-outer-measure
  (type "theorem")
  (alternate-names )
  (lookup-keys "lebesgue outer measure" "metric outer measure" "borel set" "interval")
  (by claude))

;; CHECK: row ref "Lebesgue" has no notes number; no citation
;; (by claude)
(theorem lebesgue-borel-measurable
  (type "theorem")
  (alternate-names )
  (lookup-keys "lebesgue measure" "borel set" "measurable")
  (by claude))

;; CHECK: row ref "Lebesgue" has no notes number; no citation
;; (by claude)
(theorem lebesgue-measure-ccint
  (type "theorem")
  (alternate-names )
  (lookup-keys "lebesgue measure" "interval" "length")
  (by claude))

;; CHECK: row ref "Lebesgue" has no notes number; no citation
;; (by claude)
(theorem lebesgue-outer-translate
  (type "theorem")
  (alternate-names )
  (lookup-keys "lebesgue outer measure" "translation invariant")
  (by claude))

;; CHECK: row ref "Lebesgue" has no notes number; no citation
;; (by claude)
(theorem lebesgue-measurable-translate
  (type "theorem")
  (alternate-names )
  (lookup-keys "lebesgue measure" "translation" "measurable set")
  (by claude))

;; CHECK: row ref "Lebesgue" has no notes number (not in the notes); no citation
;; (by claude)
(theorem lebesgue-measure-unique
  (type "theorem")
  (alternate-names )
  (lookup-keys "lebesgue measure" "uniqueness" "borel sets" "interval length")
  (by claude))

;; (by claude)
(theorem content-empty
  (type "observation")
  (alternate-names "Construction of measures 6.2")
  (lookup-keys "content" "empty set")
  (by claude))

;; (by claude)
(theorem content-inner-countably-additive
  (type "proposition")
  (alternate-names "Construction of measures 6.4")
  (lookup-keys "inner content" "open sets" "countably additive")
  (by claude))

;; (by claude)
(theorem content-inner-countably-subadditive
  (type "proposition")
  (alternate-names "Construction of measures 6.4")
  (lookup-keys "inner content" "open sets" "countably subadditive")
  (by claude))

;; (by claude)
(theorem content-outer-open
  (type "observation")
  (alternate-names "Construction of measures 6.5")
  (lookup-keys "content" "outer measure" "inner content" "open set")
  (by claude))

;; (by claude)
(theorem content-outer-is-outer-measure
  (type "proposition")
  (alternate-names "Construction of measures 6.6")
  (lookup-keys "content" "outer measure")
  (by claude))

;; (by claude)
(theorem content-outer-metric-outer-measure
  (type "proposition")
  (alternate-names "Construction of measures 6.7")
  (lookup-keys "content" "metric outer measure")
  (by claude))

;; (by claude)
(theorem content-outer-sandwich
  (type "lemma")
  (alternate-names "Construction of measures 6.9")
  (lookup-keys "content" "outer measure" "compact set" "interior")
  (by claude))

;; (by claude)
(theorem regular-content-outer-extends
  (type "proposition")
  (alternate-names "Construction of measures 6.11")
  (lookup-keys "regular content" "outer measure" "compact set")
  (by claude))

;; (by claude)
(theorem dirac-radon-functional
  (type "observation")
  (alternate-names "Construction of measures 6.14")
  (lookup-keys "dirac functional" "radon measure" "point evaluation" "locally compact")
  (by claude))

;; (by claude)
(theorem integral-radon-functional
  (type "observation")
  (alternate-names "Construction of measures 6.15")
  (lookup-keys "radon measure" "borel measure" "integral" "compactly supported functions")
  (by claude))

;; (by claude)
(theorem radon-content-regular
  (type "proposition")
  (alternate-names "Construction of measures 6.16")
  (lookup-keys "radon measure" "content" "regular content")
  (by claude))

;; (by claude)
(theorem radon-functional-uniform-limit
  (type "lemma")
  (alternate-names "Construction of measures 6.17")
  (lookup-keys "radon measure" "uniform limit" "compact support")
  (by claude))

;; (by claude)
(theorem radon-content-inner-open
  (type "proposition")
  (alternate-names "Construction of measures 6.18")
  (lookup-keys "radon measure" "inner content" "open set" "supremum")
  (by claude))

;; (by claude)
(theorem radon-functional-le-content-supp
  (type "lemma")
  (alternate-names "Construction of measures 6.19")
  (lookup-keys "radon measure" "content" "support" "inequality")
  (by claude))

;; (by claude)
(theorem riesz-markov-measure
  (type "proposition")
  (alternate-names "Construction of measures 6.20")
  (lookup-keys "radon measure" "metric outer measure" "borel measure" "riesz-markov")
  (by claude))

;; (by claude)
(theorem measure-relatively-compact-iff
  (type "proposition")
  (alternate-names "Construction of measures 7.1")
  (lookup-keys "relatively compact" "ball measure" "complete metric space")
  (by claude))

;; (by claude)
(theorem measure-ball-ratio-sup
  (type "observation")
  (alternate-names "Construction of measures 7.2")
  (lookup-keys "ball measure" "ratio bound")
  (by claude))

;; (by claude)
(theorem measure-closed-balls-compact
  (type "corollary")
  (alternate-names "Construction of measures 7.3")
  (lookup-keys "closed ball" "compact" "locally compact" "ball measure")
  (by claude))

;; (by claude)
(theorem measure-finite-on-compacts
  (type "corollary")
  (alternate-names "Construction of measures 7.5")
  (lookup-keys "ball measure" "finite on compacts")
  (by claude))

;; (by claude)
(theorem bounded-compression-iff-ball-bounds
  (type "proposition")
  (alternate-names "Construction of measures 7.10")
  (lookup-keys "compression profile" "bounded" "ball measure" "two-sided bounds")
  (by claude))

;; (by claude)
(theorem unit-compression-iff-equal-balls
  (type "observation")
  (alternate-names "Construction of measures 7.11")
  (lookup-keys "compression profile" "unit" "equal ball measures")
  (by claude))

;; (by claude)
(theorem bounded-equivalence-iff-density-bounds
  (type "proposition")
  (alternate-names "Construction of measures 7.14")
  (lookup-keys "bounded equivalence" "radon-nikodym derivative" "density bounds" "null sets")
  (by claude))

;; (by claude)
(theorem bounded-compression-boundedly-equivalent
  (type "theorem")
  (alternate-names "Construction of measures 7.15")
  (lookup-keys "compression profile" "bounded equivalence" "separable metric space")
  (by claude))

;; (by claude)
(theorem unit-compression-proportional
  (type "proposition")
  (alternate-names "Construction of measures 7.16")
  (lookup-keys "compression profile" "unit" "proportional measures")
  (by claude))

;; (by claude)
(theorem bounded-compression-iff-volume-growth
  (type "proposition")
  (alternate-names "Construction of measures 7.17")
  (lookup-keys "compression profile" "volume growth function" "ball measure")
  (by claude))

;; (by claude)
(theorem volume-growth-unique
  (type "observation")
  (alternate-names "Construction of measures 7.19")
  (lookup-keys "volume growth function" "uniqueness" "bounded equivalence")
  (by claude))

;; (by claude)
(theorem volume-growth-equal-bounds-unit
  (type "observation")
  (alternate-names "Construction of measures 7.20")
  (lookup-keys "volume growth function" "unit compression profile")
  (by claude))

;; (by claude)
(theorem closed-ball-volume-bounds
  (type "corollary")
  (alternate-names "Construction of measures 7.21")
  (lookup-keys "closed ball" "volume growth" "right limit")
  (by claude))

;; (by claude)
(theorem doubling-ball-bounds-hausdorff-equivalent
  (type "theorem")
  (alternate-names "Construction of measures 7.22")
  (lookup-keys "doubling function" "hausdorff measure" "bounded equivalence" "compression profile")
  (by claude))

;; (by claude)
(theorem maximal-sigma-separated-exists
  (type "proposition")
  (alternate-names "Construction of measures 7.23")
  (lookup-keys "separated set" "maximal" "zorn's lemma")
  (by claude))

;; (by claude)
(theorem hausdorff-phi-ball-measure-bound
  (type "lemma")
  (alternate-names "Construction of measures 7.24")
  (lookup-keys "hausdorff measure" "ball" "doubling function" "tripled ball")
  (by claude))

;; (by claude)
(theorem ahlfors-regular-iff-measure
  (type "observation")
  (alternate-names "Construction of measures 7.26")
  (lookup-keys "ahlfors regular" "measure" "ball bounds")
  (by claude))

;; (by claude)
(theorem ahlfors-regular-open-hausdorff-dim
  (type "proposition")
  (alternate-names "Construction of measures 7.28")
  (lookup-keys "ahlfors regular" "hausdorff dimension" "open set")
  (by claude))

;; (by claude)
(theorem rn-open-hausdorff-dim
  (type "corollary")
  (alternate-names "Construction of measures 7.29")
  (lookup-keys "hausdorff dimension" "open set" "r^n" "euclidean space")
  (by claude))

;; (by claude)
(theorem snowflake-ahlfors-regular
  (type "observation")
  (alternate-names "Construction of measures 7.30")
  (lookup-keys "snowflake metric" "ahlfors regular" "doubling function")
  (by claude))

;; (by claude)
(theorem ahlfors-regular-lipschitz-invariant
  (type "proposition")
  (alternate-names "Construction of measures 7.31")
  (lookup-keys "ahlfors regular" "lipschitz equivalence" "invariance")
  (by claude))

;; (by claude)
(theorem ahlfors-regular-product
  (type "proposition")
  (alternate-names "Construction of measures 7.32")
  (lookup-keys "ahlfors regular" "product space" "doubling function")
  (by claude))

;; (by claude)
(theorem doubling-product
  (type "observation")
  (alternate-names "Construction of measures 7.33")
  (lookup-keys "doubling function" "product")
  (by claude))

;; (by claude)
(theorem ultra-seq-ahlfors-regular-constant
  (type "proposition")
  (alternate-names "Construction of measures 7.35")
  (lookup-keys "ahlfors regular" "sequence space" "ultrametric" "dimension")
  (by claude))

;; (by claude)
(theorem ahlfors-bounds-from-scales
  (type "lemma")
  (alternate-names "Construction of measures 7.36")
  (lookup-keys "ahlfors regular" "ball bounds" "geometric sequence" "radii")
  (by claude))

;; (by claude)
(theorem volume-series-converge-together
  (type "lemma")
  (alternate-names "Construction of measures 7.39")
  (lookup-keys "ball measure" "series" "convergence" "volume growth")
  (by claude))

;; (by claude)
(theorem vitali-covering-theorem
  (type "theorem")
  (alternate-names "Vitali covering theorem" "Construction of measures 7.40")
  (lookup-keys "covering" "disjoint balls" "null set" "greedy sequence")
  (by claude))

;; (by claude)
(theorem covn-subadditive
  (type "proposition")
  (alternate-names "Construction of measures 7.43")
  (lookup-keys "covering number" "subadditive" "monotone")
  (by claude))

;; (by claude)
(theorem covn-separated-additive
  (type "proposition")
  (alternate-names "Construction of measures 7.44")
  (lookup-keys "covering number" "separated sets" "additive")
  (by claude))

;; (by claude)
(theorem ulim-eplus
  (type "proposition")
  (alternate-names "Construction of measures 7.47")
  (lookup-keys "ultrafilter limit" "additive" "extended reals")
  (by claude))

;; (by claude)
(theorem cov-content-additive-compact
  (type "proposition")
  (alternate-names "Construction of measures 7.48")
  (lookup-keys "covering content" "content" "compact sets" "additive")
  (by claude))

;; (by claude)
(theorem cov-profile-mono
  (type "observation")
  (alternate-names "Construction of measures 7.50")
  (lookup-keys "covering number" "covering profile" "nondecreasing")
  (by claude))

;; (by claude)
(theorem bounded-covering-iff
  (type "observation")
  (alternate-names "Construction of measures 7.52")
  (lookup-keys "covering profile" "bounded" "covering numbers" "ratio bounds")
  (by claude))

;; (by claude)
(theorem covering-finite-iff-tb
  (type "observation")
  (alternate-names "Construction of measures 7.53")
  (lookup-keys "covering number" "totally bounded" "closed ball" "compact")
  (by claude))

;; (by claude)
(theorem left-invariant-group-unit-covering
  (type "observation")
  (alternate-names "Construction of measures 7.54")
  (lookup-keys "locally compact group" "left-invariant metric" "unit covering profile")
  (by claude))

;; (by claude)
(theorem transitive-isometries-unit-covering
  (type "observation")
  (alternate-names "Construction of measures 7.55")
  (lookup-keys "isometry group" "transitive action" "unit covering profile")
  (by claude))

;; (by claude)
(theorem cov-content-closed-ball-bounded-ratio
  (type "proposition")
  (alternate-names "Construction of measures 7.56")
  (lookup-keys "covering content" "closed ball" "ratio bounds")
  (by claude))

;; CHECK: home row is 7.56; labelled with the 7.57 citation (constants passed explicitly)
;; (by claude)
(theorem cov-content-closed-ball-compare
  (type "observation")
  (alternate-names "Construction of measures 7.57")
  (lookup-keys "covering content" "constants" "closed ball")
  (by claude))

;; (by claude)
(theorem cov-content-closed-ball-positive
  (type "observation")
  (alternate-names "Construction of measures 7.58")
  (lookup-keys "covering content" "closed ball" "positive")
  (by claude))

;; (by claude)
(theorem cov-content-totally-bounded-finite
  (type "observation")
  (alternate-names "Construction of measures 7.59")
  (lookup-keys "covering content" "totally bounded" "finite")
  (by claude))

;; (by claude)
(theorem covering-outer-closed-ball-finite
  (type "proposition")
  (alternate-names "Construction of measures 7.60")
  (lookup-keys "covering outer measure" "closed ball" "finite" "positive")
  (by claude))

;; (by claude)
(theorem covering-measure-bounded-compression
  (type "theorem")
  (alternate-names "Construction of measures 7.61")
  (lookup-keys "covering measure" "compression profile" "bounded")
  (by claude))

;; (by claude)
(theorem bounded-covering-measure-exists
  (type "theorem")
  (alternate-names "Construction of measures 7.64")
  (lookup-keys "covering profile" "compression profile" "existence" "bounded equivalence")
  (by claude))

;; (by claude)
(theorem unit-covering-measure-exists
  (type "theorem")
  (alternate-names "Construction of measures 7.65")
  (lookup-keys "unit covering profile" "unit compression profile" "existence" "proportional")
  (by claude))

;; (by claude)
(theorem covering-separation-sandwich
  (type "proposition")
  (alternate-names "Construction of measures 7.67")
  (lookup-keys "covering number" "separation number" "inequality")
  (by claude))

;; (by claude)
(theorem volume-growth-measure-le-covering
  (type "proposition")
  (alternate-names "Construction of measures 7.68")
  (lookup-keys "covering number" "measure" "volume growth")
  (by claude))

;; (by claude)
(theorem covering-ratio-measure-bound
  (type "corollary")
  (alternate-names "Construction of measures 7.69")
  (lookup-keys "covering number" "ratio" "measure")
  (by claude))

;; (by claude)
(theorem closed-ball-covering-ratio-bound
  (type "corollary")
  (alternate-names "Construction of measures 7.70")
  (lookup-keys "covering number" "closed ball" "compression profile" "ratio")
  (by claude))

;; (by claude)
(theorem bounded-limit-covering-measure-exists
  (type "theorem")
  (alternate-names "Construction of measures 7.71")
  (lookup-keys "compression profile" "covering profile" "existence" "equivalence")
  (by claude))

;; CHECK: the notes' title cites Loomis -- no standard name added
;; (by claude)
(theorem unit-limit-covering-measure-exists
  (type "theorem")
  (alternate-names "Construction of measures 7.72")
  (lookup-keys "unit compression profile" "unit covering profile" "existence")
  (by claude))

;; (by claude)
(theorem closed-ball-compact-complete
  (type "observation")
  (alternate-names "Construction of measures 7.73")
  (lookup-keys "closed ball" "compact" "complete metric space")
  (by claude))

;; (by claude)
(theorem closed-ball-compact-invariant-measure
  (type "corollary")
  (alternate-names "Construction of measures 7.74")
  (lookup-keys "invariant measure" "transitive action" "isometry" "closed-ball compact")
  (by claude))

;; (by claude)
(theorem equivariant-push-forward-dichotomy
  (type "proposition")
  (alternate-names "Construction of measures 7.75")
  (lookup-keys "push-forward" "equivariant map" "invariant measure" "dichotomy")
  (by claude))

;; (by claude)
(theorem birkhoff-kakutani-gt
  (type "proposition")
  (alternate-names "Birkhoff-Kakutani theorem" "Construction of measures 7.76")
  (lookup-keys "topological group" "metrizable" "left-invariant metric" "first countable")
  (by claude))

;; (by claude)
(theorem proper-left-invariant-metric
  (type "proposition")
  (alternate-names "Construction of measures 7.77")
  (lookup-keys "left-invariant metric" "proper metric" "locally compact group" "sigma-compact")
  (by claude))

;; (by claude)
(theorem lc-group-haar-measure
  (type "proposition")
  (alternate-names "Haar's theorem" "Construction of measures 7.78")
  (lookup-keys "haar measure" "locally compact group" "existence" "uniqueness")
  (by claude))

;; (by claude)
(theorem left-invariant-ball-translate
  (type "observation")
  (alternate-names "Construction of measures 9.7")
  (lookup-keys "left-invariant pseudometric" "balls" "transitive" "group")
  (by claude))

;;; ===== calculus =====
;; (by claude)
(theorem zz-lt-add-right
  (type "proposition")
  (alternate-names "Calculus 1.1")
  (lookup-keys "integers" "order" "addition" "multiplication")
  (by claude))

;; (by claude)
(theorem zz-lt-mul-right
  (type "proposition")
  (alternate-names "Calculus 1.1")
  (lookup-keys "integers" "order" "addition" "multiplication")
  (by claude))

;; CHECK: zz-trichotomy is only the case against 0; rr-lt-trichotomy is over RR, not ZZ
;; (by claude)
(theorem zz-trichotomy
  (type "proposition")
  (alternate-names "Trichotomy" "Calculus 1.2")
  (lookup-keys "integers" "order" "trichotomy")
  (by claude))

;; CHECK: zz-trichotomy is only the case against 0; rr-lt-trichotomy is over RR, not ZZ
;; (by claude)
(theorem rr-lt-trichotomy
  (type "proposition")
  (alternate-names "Trichotomy" "Calculus 1.2")
  (lookup-keys "integers" "order" "trichotomy")
  (by claude))

;; (by claude)
(theorem nn-one-le-nonzero
  (type "proposition")
  (alternate-names "Calculus 1.3")
  (lookup-keys "natural numbers" "least element" "order")
  (by claude))

;; (by claude)
(theorem zz-discrete
  (type "corollary")
  (alternate-names "Calculus 1.4")
  (lookup-keys "integers" "successor" "discreteness")
  (by claude))

;; (by claude)
(theorem rr-lub-unique
  (type "proposition")
  (alternate-names "Calculus 1.9")
  (lookup-keys "least upper bound" "supremum" "uniqueness")
  (by claude))

;; (by claude)
(theorem rr-nested-intervals
  (type "proposition")
  (alternate-names "Nested interval property" "Calculus 1.11")
  (lookup-keys "nested intervals" "closed interval" "completeness" "intersection")
  (by claude))

;; (by claude)
(theorem ooint-rr-order-iso
  (type "proposition")
  (alternate-names "Calculus 1.13")
  (lookup-keys "order isomorphism" "open interval" "extended reals" "bijection")
  (by claude))

;; (by claude)
(theorem ccint-rr-star-order-iso
  (type "proposition")
  (alternate-names "Calculus 1.13")
  (lookup-keys "order isomorphism" "open interval" "extended reals" "bijection")
  (by claude))

;; (by claude)
(theorem rr-limit-unique
  (type "proposition")
  (alternate-names "Calculus 1.17")
  (lookup-keys "limit" "sequence" "uniqueness")
  (by claude))

;; (by claude)
(theorem rr-bolzano-weierstrass
  (type "theorem")
  (alternate-names "Bolzano-Weierstrass theorem" "Calculus 1.19")
  (lookup-keys "bounded sequence" "convergent subsequence" "closed interval")
  (by claude))

;; (by claude)
(theorem deriv-power
  (type "proposition")
  (alternate-names "Power rule" "Calculus 2.1")
  (lookup-keys "derivative" "monomial" "polynomial")
  (by claude))

;; (by claude)
(theorem nth-deriv-monomial
  (type "proposition")
  (alternate-names "Calculus 2.3")
  (lookup-keys "higher derivative" "monomial" "factorial")
  (by claude))

;; (by claude)
(theorem diff-implies-continuous
  (type "proposition")
  (alternate-names "Calculus 2.4")
  (lookup-keys "differentiable" "continuous" "one-sided derivative")
  (by claude))

;; (by claude)
(theorem deriv-sum
  (type "proposition")
  (alternate-names "Sum rule" "Calculus 2.5")
  (lookup-keys "derivative" "sum" "one-sided derivative")
  (by claude))

;; (by claude)
(theorem deriv-product
  (type "proposition")
  (alternate-names "Product rule" "Leibniz rule" "Calculus 2.6")
  (lookup-keys "derivative" "product" "one-sided derivative")
  (by claude))

;; (by claude)
(theorem has-deriv-at-chain
  (type "proposition")
  (alternate-names "Chain rule" "Calculus 2.8")
  (lookup-keys "derivative" "composition")
  (by claude))

;; (by claude)
(theorem deriv-chain
  (type "proposition")
  (alternate-names "Chain rule" "Calculus 2.8")
  (lookup-keys "derivative" "composition")
  (by claude))

;; (by claude)
(theorem interior-max-deriv-zero
  (type "proposition")
  (alternate-names "Fermat's theorem" "Calculus 2.10")
  (lookup-keys "local maximum" "derivative" "extremum" "critical point")
  (by claude))

;; (by claude)
(theorem generalized-mvt
  (type "theorem")
  (alternate-names "Generalized Mean Value Theorem" "Cauchy mean value theorem" "Calculus 2.11")
  (lookup-keys "mean value" "derivative" "quotient of increments")
  (by claude))

;; (by claude)
(theorem rolle
  (type "lemma")
  (alternate-names "Rolle's Lemma" "Rolle's theorem" "Calculus 2.12")
  (lookup-keys "derivative" "equal endpoint values" "zero of derivative")
  (by claude))

;; (by claude)
(theorem mvt
  (type "theorem")
  (alternate-names "Mean Value Theorem" "Lagrange mean value theorem" "Calculus 2.13")
  (lookup-keys "derivative" "increment" "mean value")
  (by claude))

;; (by claude)
(theorem mvt-upper-bound
  (type "corollary")
  (alternate-names "Calculus 2.14")
  (lookup-keys "mean value inequality" "derivative bound" "increment")
  (by claude))

;; (by claude)
(theorem mvt-lower-bound
  (type "corollary")
  (alternate-names "Calculus 2.14")
  (lookup-keys "mean value inequality" "derivative bound" "increment")
  (by claude))

;; (by claude)
(theorem deriv-zero-implies-constant
  (type "corollary")
  (alternate-names "Calculus 2.15")
  (lookup-keys "zero derivative" "constant function" "interval")
  (by claude))

;; (by claude)
(theorem taylor-interpolant-at-zero
  (type "proposition")
  (alternate-names "Calculus 2.16")
  (lookup-keys "taylor polynomial" "interpolation" "uniqueness" "derivatives at zero")
  (by claude))

;; (by claude)
(theorem taylor-lagrange
  (type "theorem")
  (alternate-names "Taylor's formula" "Calculus 2.18")
  (lookup-keys "taylor remainder" "auxiliary function" "mean value")
  (by claude))

;; (by claude)
(theorem taylor-lagrange-on-interval
  (type "corollary")
  (alternate-names "Taylor's formula with Lagrange remainder" "Lagrange remainder" "Calculus 2.19")
  (lookup-keys "taylor remainder" "lagrange form" "mean value")
  (by claude))

;; (by claude)
(theorem taylor-remainder-sup-bound
  (type "corollary")
  (alternate-names "Calculus 2.20")
  (lookup-keys "taylor remainder" "supremum bound" "estimate")
  (by claude))

;; (by claude)
(theorem taylor-remainder-factor
  (type "corollary")
  (alternate-names "Calculus 2.21")
  (lookup-keys "taylor remainder" "continuous factor")
  (by claude))

;; (by claude)
(theorem taylor-exact-polynomial
  (type "proposition")
  (alternate-names "Calculus 2.22")
  (lookup-keys "taylor formula" "polynomial" "exact expansion")
  (by claude))

;; (by claude)
(theorem dir-deriv-mvt
  (type "proposition")
  (alternate-names "Mean Value Theorem for directional derivatives" "Calculus 2.24")
  (lookup-keys "directional derivative" "mean value" "segment")
  (by claude))

;; (by claude)
(theorem dir-deriv-homogeneous
  (type "lemma")
  (alternate-names "Calculus 2.25")
  (lookup-keys "directional derivative" "homogeneity")
  (by claude))

;; (by claude)
(theorem dir-deriv-additive
  (type "lemma")
  (alternate-names "Calculus 2.26")
  (lookup-keys "directional derivative" "additivity" "continuity")
  (by claude))

;; (by claude)
(theorem dir-deriv-span-linear
  (type "proposition")
  (alternate-names "Calculus 2.27")
  (lookup-keys "directional derivative" "linearity" "span")
  (by claude))

;; (by claude)
(theorem continuous-partials-dir-deriv
  (type "proposition")
  (alternate-names "Calculus 2.28")
  (lookup-keys "partial derivatives" "continuous" "directional derivative")
  (by claude))

;; (by claude)
(theorem continuous-partials-estimate
  (type "proposition")
  (alternate-names "Calculus 2.29")
  (lookup-keys "partial derivatives" "continuous" "differentiability" "estimate")
  (by claude))

;; (by claude)
(theorem union-of-opens-open
  (type "proposition")
  (alternate-names "Calculus 3.3")
  (lookup-keys "open set" "union" "finite intersection" "metric space")
  (by claude))

;; (by claude)
(theorem inter-of-finite-opens-open
  (type "proposition")
  (alternate-names "Calculus 3.3")
  (lookup-keys "open set" "union" "finite intersection" "metric space")
  (by claude))

;; (by claude)
(theorem monotone-converges-to-sup
  (type "proposition")
  (alternate-names "Monotone convergence theorem for sequences" "Calculus 3.7")
  (lookup-keys "monotone sequence" "bounded" "supremum" "limit")
  (by claude))

;; (by claude)
(theorem monotone-converges-to-inf-literal
  (type "proposition")
  (alternate-names "Monotone convergence theorem for sequences" "Calculus 3.7")
  (lookup-keys "monotone sequence" "bounded" "supremum" "limit")
  (by claude))

;; (by claude)
(theorem closed-iff-sequentially-closed
  (type "proposition")
  (alternate-names "Calculus 3.9")
  (lookup-keys "closed set" "sequence" "limit" "metric space")
  (by claude))

;; (by claude)
(theorem closed-iff-contains-accumulation-points
  (type "proposition")
  (alternate-names "Calculus 3.10")
  (lookup-keys "closed set" "accumulation point" "metric space")
  (by claude))

;; (by claude)
(theorem compact-iff-fip
  (type "proposition")
  (alternate-names "Calculus 3.12")
  (lookup-keys "compact" "finite intersection property" "totally bounded" "complete" "cluster point")
  (by claude))

;; (by claude)
(theorem compact-iff-cluster-point
  (type "proposition")
  (alternate-names "Calculus 3.12")
  (lookup-keys "compact" "finite intersection property" "totally bounded" "complete" "cluster point")
  (by claude))

;; (by claude)
(theorem compact-iff-seq-compact
  (type "proposition")
  (alternate-names "Calculus 3.12")
  (lookup-keys "compact" "finite intersection property" "totally bounded" "complete" "cluster point")
  (by claude))

;; (by claude)
(theorem compact-iff-tb-complete
  (type "proposition")
  (alternate-names "Calculus 3.12")
  (lookup-keys "compact" "finite intersection property" "totally bounded" "complete" "cluster point")
  (by claude))

;; (by claude)
(theorem continuous-at-iff-sequential
  (type "proposition")
  (alternate-names "Calculus 3.14")
  (lookup-keys "continuity" "sequential continuity" "metric space")
  (by claude))

;; (by claude)
(theorem continuous-implies-open-preimage
  (type "proposition")
  (alternate-names "Calculus 3.15")
  (lookup-keys "continuity" "preimage" "open set" "closed set")
  (by claude))

;; (by claude)
(theorem open-preimage-implies-continuous
  (type "proposition")
  (alternate-names "Calculus 3.15")
  (lookup-keys "continuity" "preimage" "open set" "closed set")
  (by claude))

;; (by claude)
(theorem subsequence-principle
  (type "lemma")
  (alternate-names "Subsequence principle" "Calculus 3.16")
  (lookup-keys "subsequence" "convergence" "sequence")
  (by claude))

;; (by claude)
(theorem continuous-image-of-compact
  (type "proposition")
  (alternate-names "Calculus 3.19")
  (lookup-keys "compact" "continuous image")
  (by claude))

;; (by claude)
(theorem compact-continuous-bijection-is-homeomorphism
  (type "corollary")
  (alternate-names "Calculus 3.20")
  (lookup-keys "compact" "homeomorphism" "continuous bijection")
  (by claude))

;; (by claude)
(theorem compact-continuous-uniformly-continuous
  (type "proposition")
  (alternate-names "Heine-Cantor theorem" "Calculus 3.21")
  (lookup-keys "compact" "uniform continuity" "continuous function")
  (by claude))

;; (by claude)
(theorem uniformly-continuous-off-compact
  (type "proposition")
  (alternate-names "Calculus 3.22")
  (lookup-keys "uniform continuity" "compact set" "continuous function")
  (by claude))

;; (by claude)
(theorem constant-off-compact-uniformly-continuous
  (type "corollary")
  (alternate-names "Calculus 3.23")
  (lookup-keys "uniform continuity" "compact support" "continuous function")
  (by claude))

;; (by claude)
(theorem continuous-extension-iff-cauchy-nets
  (type "lemma")
  (alternate-names "Construction of measures 10.14")
  (lookup-keys "continuous extension" "dense subset" "cauchy net" "pseudometric space")
  (by claude))

;; (by claude)
(theorem uniformly-continuous-extension-from-dense
  (type "proposition")
  (alternate-names "Calculus 3.26")
  (lookup-keys "uniform continuity" "extension" "dense subspace" "complete metric space")
  (by claude))

;; (by claude)
(theorem trunc-metric-is-metric-space
  (type "proposition")
  (alternate-names "Calculus 3.27")
  (lookup-keys "bounded metric" "truncated metric" "convergence")
  (by claude))

;; (by claude)
(theorem trunc-metric-converges-iff
  (type "proposition")
  (alternate-names "Calculus 3.27")
  (lookup-keys "bounded metric" "truncated metric" "convergence")
  (by claude))

;; (by claude)
(theorem compact-countable-product
  (type "proposition")
  (alternate-names "Tychonov Theorem for Metric Spaces" "Tychonoff theorem" "Calculus 3.28")
  (lookup-keys "product" "compact" "countable product" "metric space")
  (by claude))

;; (by claude)
(theorem equicont-compact-ptwise-iff-uniform
  (type "proposition")
  (alternate-names "Calculus 3.33")
  (lookup-keys "equicontinuous" "pointwise convergence" "uniform convergence" "compact")
  (by claude))

;; (by claude)
(theorem ascoli-arzela-compactly-generated
  (type "theorem")
  (alternate-names "Arzela-Ascoli theorem" "Ascoli theorem" "Topological vector spaces A.13")
  (lookup-keys "equicontinuous" "pointwise bounded" "relatively compact" "compactly generated space")
  (by claude))

;; (by claude)
(theorem ascoli-arzela-locally-compact
  (type "theorem")
  (alternate-names "Arzela-Ascoli theorem" "Ascoli theorem" "Topological vector spaces A.13")
  (lookup-keys "equicontinuous" "pointwise bounded" "relatively compact" "locally compact space")
  (by claude))

;; (by claude)
(theorem ascoli-arzela-metric
  (type "theorem")
  (alternate-names "Arzela-Ascoli theorem" "Ascoli theorem" "Topological vector spaces A.13")
  (lookup-keys "equicontinuous" "pointwise bounded" "relatively compact" "metric space")
  (by claude))

;; (by claude)
(theorem ascoli-arzela
  (type "proposition")
  (alternate-names "Ascoli-Arzela theorem" "Arzela-Ascoli theorem" "Calculus 3.34")
  (lookup-keys "equicontinuous" "relatively compact" "uniform convergence" "function space")
  (by claude))

;; (by claude)
(theorem equicont-dense-subset-limit-continuous
  (type "lemma")
  (alternate-names "Calculus 3.36")
  (lookup-keys "equicontinuous" "dense set" "pointwise limit")
  (by claude))

;; (by claude)
(theorem isometry-group-compact
  (type "proposition")
  (alternate-names "Calculus 3.37")
  (lookup-keys "isometry group" "compact metric space" "sup metric")
  (by claude))

;; (by claude)
(theorem isometry-group-uniform-iff-ptwise
  (type "proposition")
  (alternate-names "Calculus 3.38")
  (lookup-keys "isometry group" "uniform convergence" "pointwise convergence")
  (by claude))

;; (by claude)
(theorem regulated-on-iff-step-limit
  (type "proposition")
  (alternate-names "Calculus 4.5")
  (lookup-keys "regulated function" "step function" "uniform limit")
  (by claude))

;; (by claude)
(theorem antiderivable-fns-vector-space
  (type "proposition")
  (alternate-names "Calculus 4.8")
  (lookup-keys "antiderivative" "vector space" "integral")
  (by claude))

;; (by claude)
(theorem antiderivative-differ-by-constant
  (type "proposition")
  (alternate-names "Calculus 4.10")
  (lookup-keys "antiderivative" "constant" "uniqueness")
  (by claude))

;; (by claude)
(theorem antiderivative-endpoint-difference
  (type "corollary")
  (alternate-names "Calculus 4.11")
  (lookup-keys "antiderivative" "definite integral" "endpoint difference")
  (by claude))

;; (by claude)
(theorem pw-antiderivative-linear
  (type "proposition")
  (alternate-names "Calculus 4.12")
  (lookup-keys "definite integral" "linear functional" "antiderivative")
  (by claude))

;; (by claude)
(theorem antiderivative-add
  (type "proposition")
  (alternate-names "Calculus 4.13")
  (lookup-keys "antiderivative" "sum" "definite integral")
  (by claude))

;; (by claude)
(theorem deriv-uniform-limit-on-ccint
  (type "proposition")
  (alternate-names "Calculus 4.16")
  (lookup-keys "uniform convergence" "derivative" "sequence of functions" "term-by-term differentiation")
  (by claude))

;; (by claude)
(theorem bernstein-uniform-approximation
  (type "theorem")
  (alternate-names "Bernstein approximation theorem" "Calculus 5.2")
  (lookup-keys "bernstein polynomials" "uniform approximation" "continuous function")
  (by claude))

;; (by claude)
(theorem bernstein-partition
  (type "proposition")
  (alternate-names "Calculus 5.4")
  (lookup-keys "bernstein polynomials" "estimate" "variance")
  (by claude))

;; (by claude)
(theorem bernstein-variance-bound
  (type "proposition")
  (alternate-names "Calculus 5.4")
  (lookup-keys "bernstein polynomials" "estimate" "variance")
  (by claude))

;; (by claude)
(theorem bernstein-moment-1
  (type "lemma")
  (alternate-names "Calculus 5.5")
  (lookup-keys "bernstein polynomials" "moments" "identities")
  (by claude))

;; (by claude)
(theorem bernstein-moment-2
  (type "lemma")
  (alternate-names "Calculus 5.5")
  (lookup-keys "bernstein polynomials" "moments" "identities")
  (by claude))

;; (by claude)
(theorem bernstein-variance
  (type "lemma")
  (alternate-names "Calculus 5.5")
  (lookup-keys "bernstein polynomials" "moments" "identities")
  (by claude))

;; (by claude)
(theorem weierstrass-approximation
  (type "corollary")
  (alternate-names "Weierstrass approximation theorem" "Calculus 5.7")
  (lookup-keys "polynomial approximation" "uniform limit" "continuous function")
  (by claude))

;; (by claude)
(theorem antiderivable-uniform-limit
  (type "corollary")
  (alternate-names "Calculus 4.17")
  (lookup-keys "antiderivable" "uniform limit" "continuous function" "interval")
  (by claude))

;;; ===== linear-algebra =====
;; (by claude)
(theorem matunit-col-shift
  (type "lemma")
  (alternate-names "Linear algebra 3.3")
  (lookup-keys "matrix unit" "column" "matrix multiplication")
  (by claude))

;; (by claude)
(theorem elem-f-action
  (type "proposition")
  (alternate-names "Linear algebra 3.5")
  (lookup-keys "elementary matrix" "column operation" "right multiplication")
  (by claude))

;; (by claude)
(theorem elem-g-action
  (type "proposition")
  (alternate-names "Linear algebra 3.5")
  (lookup-keys "elementary matrix" "column operation" "right multiplication")
  (by claude))

;; (by claude)
(theorem elem-h-action
  (type "proposition")
  (alternate-names "Linear algebra 3.5")
  (lookup-keys "elementary matrix" "column operation" "right multiplication")
  (by claude))

;; (by claude)
(theorem elem-f-inverse
  (type "corollary")
  (alternate-names "Linear algebra 3.6")
  (lookup-keys "elementary matrix" "invertible" "inverse" "commutative ring")
  (by claude))

;; (by claude)
(theorem elem-g-inverse
  (type "corollary")
  (alternate-names "Linear algebra 3.6")
  (lookup-keys "elementary matrix" "invertible" "inverse" "commutative ring")
  (by claude))

;; (by claude)
(theorem elem-h-inverse
  (type "corollary")
  (alternate-names "Linear algebra 3.6")
  (lookup-keys "elementary matrix" "invertible" "inverse" "commutative ring")
  (by claude))

;; (by claude)
(theorem col-reduce-first-row
  (type "lemma")
  (alternate-names "Linear algebra 3.8")
  (lookup-keys "column reduction" "pivot" "field")
  (by claude))

;; (by claude)
(theorem column-step-reduced
  (type "proposition")
  (alternate-names "Linear algebra 3.10")
  (lookup-keys "column reduction" "column equivalence" "echelon form")
  (by claude))

;; (by claude)
(theorem invertible-iff-col-equiv-identity
  (type "corollary")
  (alternate-names "Linear algebra 3.12")
  (lookup-keys "invertible matrix" "column equivalence" "identity matrix" "field")
  (by claude))

;; (by claude)
(theorem invertible-iff-elem-gen
  (type "corollary")
  (alternate-names "Linear algebra 3.13")
  (lookup-keys "elementary matrix" "general linear group" "generators" "field")
  (by claude))

;; (by claude)
(theorem var-permute-is-ring-iso
  (type "proposition")
  (alternate-names "Linear algebra 3.15")
  (lookup-keys "polynomial ring" "permutation of variables" "ring automorphism")
  (by claude))

;; (by claude)
(theorem det-row-linear
  (type "proposition")
  (alternate-names "Linear algebra 3.18")
  (lookup-keys "determinant" "multilinear" "alternating" "transpose")
  (by claude))

;; (by claude)
(theorem det-col-linear
  (type "proposition")
  (alternate-names "Linear algebra 3.18")
  (lookup-keys "determinant" "multilinear" "alternating" "transpose")
  (by claude))

;; (by claude)
(theorem det-swap-rows
  (type "proposition")
  (alternate-names "Linear algebra 3.18")
  (lookup-keys "determinant" "multilinear" "alternating" "transpose")
  (by claude))

;; (by claude)
(theorem det-transpose
  (type "proposition")
  (alternate-names "Linear algebra 3.18")
  (lookup-keys "determinant" "multilinear" "alternating" "transpose")
  (by claude))

;; (by claude)
(theorem det-mul-elem-f-col
  (type "corollary")
  (alternate-names "Linear algebra 3.19")
  (lookup-keys "determinant" "elementary matrix" "column operation")
  (by claude))

;; (by claude)
(theorem det-mul-elem-g-col
  (type "corollary")
  (alternate-names "Linear algebra 3.19")
  (lookup-keys "determinant" "elementary matrix" "column operation")
  (by claude))

;; (by claude)
(theorem det-mul-elem-h-col
  (type "corollary")
  (alternate-names "Linear algebra 3.19")
  (lookup-keys "determinant" "elementary matrix" "column operation")
  (by claude))

;; (by claude)
(theorem det-mul-invertible
  (type "corollary")
  (alternate-names "Linear algebra 3.20")
  (lookup-keys "determinant" "product" "invertible matrix" "field")
  (by claude))

;; (by claude)
(theorem det-expand-row
  (type "proposition")
  (alternate-names "Laplace expansion" "Cofactor expansion" "Linear algebra 3.22")
  (lookup-keys "determinant" "minors" "cofactor")
  (by claude))

;; (by claude)
(theorem det-expand-col
  (type "proposition")
  (alternate-names "Laplace expansion" "Cofactor expansion" "Linear algebra 3.22")
  (lookup-keys "determinant" "minors" "cofactor")
  (by claude))

;; (by claude)
(theorem det-lower-triangular
  (type "corollary")
  (alternate-names "Linear algebra 3.23")
  (lookup-keys "determinant" "triangular matrix" "diagonal entries")
  (by claude))

;; (by claude)
(theorem det-upper-triangular
  (type "corollary")
  (alternate-names "Linear algebra 3.23")
  (lookup-keys "determinant" "triangular matrix" "diagonal entries")
  (by claude))

;; (by claude)
(theorem adj-mul
  (type "proposition")
  (alternate-names "Cramer's rule" "Linear algebra 3.25")
  (lookup-keys "adjugate" "determinant" "inverse matrix")
  (by claude))

;; (by claude)
(theorem mul-adj
  (type "proposition")
  (alternate-names "Cramer's rule" "Linear algebra 3.25")
  (lookup-keys "adjugate" "determinant" "inverse matrix")
  (by claude))

;; (by claude)
(theorem cramer-inverse
  (type "proposition")
  (alternate-names "Cramer's rule" "Linear algebra 3.25")
  (lookup-keys "adjugate" "determinant" "inverse matrix")
  (by claude))

;; (by claude)
(theorem invertible-iff-det-nonzero
  (type "corollary")
  (alternate-names "Linear algebra 3.26")
  (lookup-keys "invertible matrix" "determinant" "field")
  (by claude))

;; CHECK: the table row names det-alternating-form (the characterization lemma); det-multiplicative, listed under 3.20, is the 3.27 statement itself
;; (by claude)
(theorem det-multiplicative
  (type "proposition")
  (alternate-names "Linear algebra 3.27")
  (lookup-keys "determinant" "product" "commutative ring")
  (by claude))

;; (by claude)
(theorem sdet-col-swap
  (type "proposition")
  (alternate-names "Linear algebra 3.29")
  (lookup-keys "subdeterminants" "minors" "elementary operations")
  (by claude))

;; (by claude)
(theorem sdet-col-add
  (type "proposition")
  (alternate-names "Linear algebra 3.29")
  (lookup-keys "subdeterminants" "minors" "elementary operations")
  (by claude))

;; (by claude)
(theorem sdet-col-scale
  (type "proposition")
  (alternate-names "Linear algebra 3.29")
  (lookup-keys "subdeterminants" "minors" "elementary operations")
  (by claude))

;; (by claude)
(theorem sdet-gcd-invariant
  (type "corollary")
  (alternate-names "Linear algebra 3.31")
  (lookup-keys "subdeterminants" "gcd" "invariant" "integer matrix")
  (by claude))

;; (by claude)
(theorem integer-normal-form
  (type "proposition")
  (alternate-names "Smith normal form" "Linear algebra 3.36")
  (lookup-keys "integer matrix" "diagonal form" "divisibility chain" "uniqueness")
  (by claude))

;; (by claude)
(theorem diagonal-normal-form-unique
  (type "proposition")
  (alternate-names "Smith normal form" "Linear algebra 3.36")
  (lookup-keys "integer matrix" "diagonal form" "divisibility chain" "uniqueness")
  (by claude))

;; (by claude)
(theorem integer-normal-form-elementary
  (type "corollary")
  (alternate-names "Linear algebra 3.37")
  (lookup-keys "integer matrix" "elementary matrix" "smith normal form")
  (by claude))

;; (by claude)
(theorem zz-invertible-iff-elementary-product
  (type "corollary")
  (alternate-names "Linear algebra 3.38")
  (lookup-keys "integer matrix" "invertible" "elementary matrix")
  (by claude))

;; (by claude)
(theorem generates-transport
  (type "lemma")
  (alternate-names "Linear algebra 3.40")
  (lookup-keys "change of basis" "generating set" "free" "abelian group")
  (by claude))

;; (by claude)
(theorem free-transport
  (type "lemma")
  (alternate-names "Linear algebra 3.40")
  (lookup-keys "change of basis" "generating set" "free" "abelian group")
  (by claude))

;; (by claude)
(theorem free-length-le-generators
  (type "proposition")
  (alternate-names "Linear algebra 3.41")
  (lookup-keys "free abelian group" "rank" "generators")
  (by claude))

;; (by claude)
(theorem free-generating-length-unique
  (type "proposition")
  (alternate-names "Linear algebra 3.41")
  (lookup-keys "free abelian group" "rank" "generators")
  (by claude))

;; (by claude)
(theorem free-generating-action-free
  (type "corollary")
  (alternate-names "Linear algebra 3.43")
  (lookup-keys "free abelian group" "general linear group" "basis" "transitive action")
  (by claude))

;; (by claude)
(theorem free-generating-action-transitive
  (type "corollary")
  (alternate-names "Linear algebra 3.43")
  (lookup-keys "free abelian group" "general linear group" "basis" "transitive action")
  (by claude))

;; (by claude)
(theorem free-submodule-adapted-basis
  (type "proposition")
  (alternate-names "Stacked bases theorem" "Galois theory 1.31")
  (lookup-keys "free module" "submodule" "euclidean domain" "adapted basis")
  (by claude))

;; (by claude)
(theorem ccr-8-23
  (type "proposition")
  (alternate-names "Stacked bases theorem" "CCR 8.23")
  (lookup-keys "free module" "submodule" "integers of a valued field" "adapted basis")
  (by claude))

;; (by claude)
(theorem ccr-8-25
  (type "corollary")
  (alternate-names "CCR 8.25")
  (lookup-keys "free module" "submodule" "integers of a valued field")
  (by claude))

;; (by claude)
(theorem ccr-8-27
  (type "proposition")
  (alternate-names "CCR 8.27")
  (lookup-keys "principal sequence" "uniqueness up to units" "integers of a valued field")
  (by claude))

;; (by claude)
(theorem principal-sequence-exists
  (type "proposition")
  (alternate-names "Stacked bases theorem" "Linear algebra 3.44")
  (lookup-keys "free abelian group" "subgroup" "adapted basis" "divisibility chain")
  (by claude))

;; (by claude)
(theorem norm-independent
  (type "corollary")
  (alternate-names "Linear algebra 3.45")
  (lookup-keys "determinant" "change of basis" "index" "free abelian group")
  (by claude))

;; (by claude)
(theorem submodule-of-free-is-free
  (type "corollary")
  (alternate-names "Linear algebra 3.46")
  (lookup-keys "free abelian group" "subgroup" "rank")
  (by claude))

;; (by claude)
(theorem submodule-fg
  (type "corollary")
  (alternate-names "Linear algebra 3.47")
  (lookup-keys "finitely generated" "subgroup" "abelian group")
  (by claude))

;; (by claude)
(theorem principal-sequence-unique
  (type "proposition")
  (alternate-names "Linear algebra 3.48")
  (lookup-keys "free abelian group" "subgroup" "invariant factors" "uniqueness")
  (by claude))

;; (by claude)
(theorem quotient-by-diagonal-subgroup
  (type "lemma")
  (alternate-names "Linear algebra 3.49")
  (lookup-keys "quotient group" "free abelian group" "cyclic groups")
  (by claude))

;; (by claude)
(theorem free-quotient-is-sum-of-cyclic-modules
  (type "lemma")
  (alternate-names "Galois theory 1.32")
  (lookup-keys "free module" "quotient" "cyclic module" "direct sum")
  (by claude))

;; (by claude)
(theorem fg-module-is-sum-of-cyclic-modules
  (type "proposition")
  (alternate-names "Structure theorem for finitely generated modules" "Galois theory 1.33")
  (lookup-keys "finitely generated module" "euclidean domain" "cyclic module" "invariant factors" "existence")
  (by claude))

;; (by claude)
(theorem fg-module-cyclic-factors-unique
  (type "proposition")
  (alternate-names "Structure theorem for finitely generated modules" "Galois theory 1.33")
  (lookup-keys "finitely generated module" "euclidean domain" "invariant factors" "uniqueness")
  (by claude))

;; (by claude)
(theorem fg-abelian-group-structure-exists
  (type "proposition")
  (alternate-names "Structure theorem for finitely generated abelian groups" "Linear algebra 3.50")
  (lookup-keys "finitely generated abelian group" "cyclic group" "direct sum" "invariant factors")
  (by claude))

;; (by claude)
(theorem fg-abelian-group-structure-unique
  (type "proposition")
  (alternate-names "Structure theorem for finitely generated abelian groups" "Linear algebra 3.50")
  (lookup-keys "finitely generated abelian group" "cyclic group" "direct sum" "invariant factors")
  (by claude))

;; (by claude)
(theorem fg-abelian-group-cyclic-decomposition
  (type "corollary")
  (alternate-names "Linear algebra 3.51")
  (lookup-keys "finitely generated abelian group" "cyclic group" "direct sum")
  (by claude))

;; (by claude)
(theorem quotient-card-norm
  (type "corollary")
  (alternate-names "Linear algebra 3.52")
  (lookup-keys "index" "quotient group" "determinant" "free abelian group")
  (by claude))

;;; ===== topological-vector-spaces =====
;; (by claude)
(theorem seminorm-top-is-tvs
  (type "proposition")
  (alternate-names "Topological vector spaces 1.4")
  (lookup-keys "seminorm" "separating family" "vector space topology" "locally convex")
  (by claude))

;; (by claude)
(theorem rn-is-tvs
  (type "corollary")
  (alternate-names "Topological vector spaces 1.5")
  (lookup-keys "r^n" "topological vector space" "product topology")
  (by claude))

;; (by claude)
(theorem sn-cont-iff-bound
  (type "proposition")
  (alternate-names "Topological vector spaces 1.12")
  (lookup-keys "continuous linear map" "seminorm bound" "seminormed space")
  (by claude))

;; (by claude)
(theorem functional-cont-iff-bound
  (type "corollary")
  (alternate-names "Topological vector spaces 1.13")
  (lookup-keys "continuous linear functional" "seminorm bound")
  (by claude))

;; CHECK: the row's two names are structure-level (normed group, metric space); confirm sip-normed-ag-is-normed-ag is the statement "the inner-product norm is a norm"
;; (by claude)
(theorem sip-normed-ag-is-normed-ag
  (type "proposition")
  (alternate-names "Topological vector spaces 1.19")
  (lookup-keys "pre-hilbert space" "inner product" "norm")
  (by claude))

;; (by claude)
(theorem real-convex-closest-point-unique
  (type "proposition")
  (alternate-names "Topological vector spaces 1.20")
  (lookup-keys "closest point" "closed convex set" "real hilbert space" "projection")
  (by claude))

;; CHECK: the result is a three-way implication split over three names; one representative labelled
;; (by claude)
(theorem sip-isometric-of-antisym-sq
  (type "proposition")
  (alternate-names "Topological vector spaces 1.24")
  (lookup-keys "antisymmetric" "isometric" "complex structure" "real pre-hilbert space")
  (by claude))

;; (by claude)
(theorem cphs-is-complex-inner-product-space
  (type "proposition")
  (alternate-names "Topological vector spaces 1.25")
  (lookup-keys "complex structure" "real pre-hilbert space" "complex pre-hilbert space" "complexification")
  (by claude))

;; (by claude)
(theorem hyperplane-functionals-proportional
  (type "proposition")
  (alternate-names "Topological vector spaces 2.10")
  (lookup-keys "hyperplane" "linear functional" "proportional" "kernel")
  (by claude))

;; (by claude)
(theorem functional-continuous-iff-kernel-closed
  (type "proposition")
  (alternate-names "Topological vector spaces 2.11")
  (lookup-keys "linear functional" "continuous" "closed kernel" "hyperplane")
  (by claude))

;; (by claude)
(theorem open-cone-misses-subspace
  (type "proposition")
  (alternate-names "Topological vector spaces 2.12")
  (lookup-keys "open convex cone" "linear subspace" "disjoint")
  (by claude))

;; (by claude)
(theorem closed-hyperplane-through-subspace
  (type "proposition")
  (alternate-names "Geometric Hahn-Banach theorem" "Mazur's theorem" "Topological vector spaces 2.13")
  (lookup-keys "closed hyperplane" "open convex set" "subspace" "separation")
  (by claude))

;; (by claude)
(theorem extend-positive-functional
  (type "corollary")
  (alternate-names "Topological vector spaces 2.14")
  (lookup-keys "continuous linear functional" "extension" "open convex set" "positive")
  (by claude))

;; (by claude)
(theorem open-convex-positive-functional
  (type "corollary")
  (alternate-names "Topological vector spaces 2.15")
  (lookup-keys "continuous linear functional" "open convex set" "separation from zero" "positive")
  (by claude))

;; (by claude)
(theorem minkowski-functional-is-seminorm
  (type "proposition")
  (alternate-names "Topological vector spaces 2.29")
  (lookup-keys "minkowski functional" "gauge" "absorbing convex set" "seminorm")
  (by claude))

;; (by claude)
(theorem strict-epigraph-open-convex
  (type "proposition")
  (alternate-names "Topological vector spaces 2.35")
  (lookup-keys "epigraph" "convex functional" "open convex set")
  (by claude))

;; (by claude)
(theorem hahn-banach-convex
  (type "corollary")
  (alternate-names "Hahn-Banach theorem" "Topological vector spaces 2.36")
  (lookup-keys "linear functional" "extension" "convex dominating functional" "subspace")
  (by claude))

;; (by claude)
(theorem extremal-subset-trans
  (type "proposition")
  (alternate-names "Topological vector spaces 2.40")
  (lookup-keys "extremal subset" "transitivity" "convex set")
  (by claude))

;; (by claude)
(theorem extremal-subset-inter
  (type "proposition")
  (alternate-names "Topological vector spaces 2.40")
  (lookup-keys "extremal subset" "intersection" "convex set")
  (by claude))

;; (by claude)
(theorem banach-alaoglu
  (type "corollary")
  (alternate-names "Banach-Alaoglu theorem" "Topological vector spaces 3.27")
  (lookup-keys "polar" "weak-star compact" "locally convex space" "neighbourhood of zero")
  (by claude))

;; (by claude)
(theorem dual-unit-ball-weak-star-compact
  (type "proposition")
  (alternate-names "Banach-Alaoglu theorem" "Topological vector spaces 3.29")
  (lookup-keys "dual unit ball" "weak-star compact" "normed space")
  (by claude))

;; (by claude)
(theorem bidual-eval-isometry
  (type "proposition")
  (alternate-names "Topological vector spaces 3.31")
  (lookup-keys "bidual" "canonical embedding" "isometry" "normed space")
  (by claude))

;; (by claude)
(theorem seminorm-extension
  (type "lemma")
  (alternate-names "Topological vector spaces 4.20")
  (lookup-keys "seminorm" "extension" "subspace" "dominated")
  (by claude))

;; (by claude)
(theorem top-group-pseudometrics-define-topology
  (type "theorem")
  (alternate-names "Topological vector spaces A.4")
  (lookup-keys "topological group" "left-invariant pseudometric" "topology")
  (by claude))

;; (by claude)
(theorem subadd-reg-subadditive
  (type "proposition")
  (alternate-names "Topological vector spaces A.5")
  (lookup-keys "subadditive regularization" "monoid" "infimum over factorizations")
  (by claude))

;; (by claude)
(theorem birkhoff-kakutani
  (type "proposition")
  (alternate-names "Birkhoff-Kakutani theorem" "Topological vector spaces A.6")
  (lookup-keys "topological group" "metrizable" "left-invariant metric" "first countable")
  (by claude))

;; (by claude)
(theorem ptwise-limits-equicontinuous
  (type "lemma")
  (alternate-names "Topological vector spaces A.14")
  (lookup-keys "equicontinuous" "pointwise limit" "directed family")
  (by claude))

;; (by claude)
(theorem equicontinuous-ptwise-implies-compact-unif
  (type "proposition")
  (alternate-names "Topological vector spaces A.15")
  (lookup-keys "equicontinuous" "pointwise convergence" "uniform convergence on compacta")
  (by claude))

;; (by claude)
(theorem sip-schwarz
  (type "proposition")
  (alternate-names "Cauchy-Schwarz inequality" "Topological vector spaces 1.18")
  (lookup-keys "semi-inner product" "pre-hilbert space" "inner product" "inequality")
  (by claude))

;; (by claude)
(theorem hahn-banach-seminorm
  (type "proposition")
  (alternate-names "Hahn-Banach theorem" "Topological vector spaces 2.33")
  (lookup-keys "seminorm" "linear functional" "extension" "dominated extension" "real or complex")
  (by claude))

;;; ===== strand-spaces =====
;;; ===== strand-spaces =====

;; (by claude)
(theorem precedes-partial-order
  (type "lemma")
  (alternate-names "Strand spaces 2.7")
  (lookup-keys "bundle" "causal precedence" "partial order")
  (by claude))

;; (by claude)
(theorem bundle-minimal
  (type "lemma")
  (alternate-names "Strand spaces 2.7")
  (lookup-keys "bundle" "minimal node" "well-founded")
  (by claude))

;; (by claude)
(theorem bundle-minimal-sent
  (type "lemma")
  (alternate-names "Strand spaces 2.8")
  (lookup-keys "bundle" "minimal node" "positive node")
  (by claude))

;; (by claude)
(theorem bundle-minimal-originates
  (type "lemma")
  (alternate-names "Strand spaces 2.9")
  (lookup-keys "bundle" "minimal node" "origination")
  (by claude))

;; (by claude)
(theorem subterm-encr-other-key
  (type "proposition")
  (alternate-names "Strand spaces 2.12")
  (lookup-keys "subterm" "encryption" "key")
  (by claude))

;; (by claude)
(theorem adversary-bound
  (type "proposition")
  (alternate-names "Strand spaces 3.3")
  (lookup-keys "penetrator" "key" "origination" "regular node")
  (by claude))

;; (by claude)
(theorem nsl-responder-agreement
  (type "proposition")
  (alternate-names "Strand spaces 5.2")
  (lookup-keys "needham-schroeder-lowe" "responder" "agreement" "authentication")
  (by claude))

;; (by claude)
(theorem nsl-resp-nonce-originates
  (type "lemma")
  (alternate-names "Strand spaces 5.3")
  (lookup-keys "needham-schroeder-lowe" "nonce" "origination" "responder")
  (by claude))

;; (by claude)
(theorem nsl-lemma-5-4
  (type "lemma")
  (alternate-names "Strand spaces 5.4")
  (lookup-keys "needham-schroeder-lowe" "minimal node" "regular node" "nonce")
  (by claude))

;; (by claude)
(theorem nsl-lemma-5-6
  (type "lemma")
  (alternate-names "Strand spaces 5.6")
  (lookup-keys "needham-schroeder-lowe" "strand" "encryption")
  (by claude))

;; (by claude)
(theorem nsl-lemma-5-7
  (type "lemma")
  (alternate-names "Strand spaces 5.7")
  (lookup-keys "needham-schroeder-lowe" "initiator strand" "bundle")
  (by claude))

;; (by claude)
(theorem nsl-init-unique
  (type "proposition")
  (alternate-names "Strand spaces 5.8")
  (lookup-keys "needham-schroeder-lowe" "initiator strand" "uniquely originating" "injectivity")
  (by claude))

;; (by claude)
(theorem nso-lemma-5-9
  (type "lemma")
  (alternate-names "Strand spaces 5.9")
  (lookup-keys "needham-schroeder" "original protocol" "regular strand")
  (by claude))

;; (by claude)
(theorem nsl-responder-secrecy
  (type "proposition")
  (alternate-names "Strand spaces 5.10")
  (lookup-keys "needham-schroeder-lowe" "secrecy" "responder nonce")
  (by claude))

;; (by claude)
(theorem nsl-lemma-5-11
  (type "lemma")
  (alternate-names "Strand spaces 5.11")
  (lookup-keys "needham-schroeder-lowe" "secrecy" "minimal node" "regular node")
  (by claude))

;; (by claude)
(theorem nsl-lemma-5-12
  (type "lemma")
  (alternate-names "Strand spaces 5.12")
  (lookup-keys "needham-schroeder-lowe" "secrecy" "minimal node" "penetrator")
  (by claude))

;; (by claude)
(theorem nsl-initiator-secrecy-general
  (type "proposition")
  (alternate-names "Strand spaces 5.13")
  (lookup-keys "needham-schroeder-lowe" "secrecy" "initiator nonce")
  (by claude))

;; (by claude)
(theorem nsl-initiator-agreement-general
  (type "proposition")
  (alternate-names "Strand spaces 5.14")
  (lookup-keys "needham-schroeder-lowe" "initiator" "agreement" "authentication")
  (by claude))

;; (by claude)
(theorem key-ideal-gen-union
  (type "proposition")
  (alternate-names "Strand spaces 6.3")
  (lookup-keys "ideal" "generated ideal" "principal ideal" "terms")
  (by claude))

;; (by claude)
(theorem key-ideal-gen-stages
  (type "lemma")
  (alternate-names "Strand spaces 6.4")
  (lookup-keys "ideal" "generated ideal" "encryption" "stages")
  (by claude))

;; (by claude)
(theorem key-ideal-gen-decrypt
  (type "proposition")
  (alternate-names "Strand spaces 6.6")
  (lookup-keys "ideal" "decryption" "simple terms")
  (by claude))

;; (by claude)
(theorem key-ideal-gen-encr-key
  (type "proposition")
  (alternate-names "Strand spaces 6.7")
  (lookup-keys "ideal" "encryption" "keys" "simple terms")
  (by claude))

;; (by claude)
(theorem key-ideal-gen-list-component
  (type "proposition")
  (alternate-names "Strand spaces 6.8")
  (lookup-keys "ideal" "concatenation" "simple terms")
  (by claude))

;; (by claude)
(theorem bundle-minimal-entry-point
  (type "proposition")
  (alternate-names "Strand spaces 6.9")
  (lookup-keys "bundle" "minimal node" "entry point" "ideal")
  (by claude))

;; (by claude)
(theorem key-ideal-gen-honest
  (type "theorem")
  (alternate-names "Strand spaces 6.11")
  (lookup-keys "honest ideal" "bundle" "penetrator" "keys")
  (by claude))

;; (by claude)
(theorem key-ideal-gen-regular-entry
  (type "corollary")
  (alternate-names "Strand spaces 6.12")
  (lookup-keys "honest ideal" "secret key" "regular node" "entry point")
  (by claude))

;; (by claude)
(theorem key-ideal-gen-no-adversary-origin
  (type "corollary")
  (alternate-names "Strand spaces 6.13")
  (lookup-keys "encryption" "uncompromised key" "penetrator" "origination")
  (by claude))

;; (by claude)
(theorem or-init-resp-disjoint
  (type "lemma")
  (alternate-names "Strand spaces 7.2")
  (lookup-keys "otway-rees" "strands" "disjoint")
  (by claude))

;; (by claude)
(theorem or-init-serv-disjoint
  (type "lemma")
  (alternate-names "Strand spaces 7.2")
  (lookup-keys "otway-rees" "strands" "disjoint")
  (by claude))

;; (by claude)
(theorem or-resp-serv-disjoint
  (type "lemma")
  (alternate-names "Strand spaces 7.2")
  (lookup-keys "otway-rees" "strands" "disjoint")
  (by claude))

;; (by claude)
(theorem or-session-key-secrecy
  (type "theorem")
  (alternate-names "Strand spaces 7.4")
  (lookup-keys "otway-rees" "session key" "secrecy")
  (by claude))

;; (by claude)
(theorem or-ltkey-no-adversary-origin
  (type "proposition")
  (alternate-names "Strand spaces 7.5")
  (lookup-keys "otway-rees" "long-term key" "penetrator" "origination")
  (by claude))

;; (by claude)
(theorem or-regular-encr-shapes
  (type "proposition")
  (alternate-names "Strand spaces 7.6")
  (lookup-keys "otway-rees" "regular strand" "encrypted term" "origination")
  (by claude))

;; (by claude)
(theorem or-77-server
  (type "corollary")
  (alternate-names "Strand spaces 7.7")
  (lookup-keys "otway-rees" "server strand" "origination")
  (by claude))

;; (by claude)
(theorem or-77-initiator
  (type "corollary")
  (alternate-names "Strand spaces 7.7")
  (lookup-keys "otway-rees" "initiator strand" "origination")
  (by claude))

;; (by claude)
(theorem or-77-responder
  (type "corollary")
  (alternate-names "Strand spaces 7.7")
  (lookup-keys "otway-rees" "responder strand" "origination")
  (by claude))

;; (by claude)
(theorem or-initiator-guarantee
  (type "theorem")
  (alternate-names "Strand spaces 7.8")
  (lookup-keys "otway-rees" "initiator" "authentication" "guarantee")
  (by claude))

;; (by claude)
(theorem or-responder-guarantee
  (type "theorem")
  (alternate-names "Strand spaces 7.9")
  (lookup-keys "otway-rees" "responder" "authentication" "guarantee")
  (by claude))

;;; ===== galois-theory =====
;;; ===== galois-theory =====

;; (by claude)
(theorem euclidean-ideal-has-generator
  (type "proposition")
  (alternate-names "Galois theory 1.3")
  (lookup-keys "euclidean domain" "ideal" "principal ideal")
  (by claude))

;; (by claude)
(theorem euclid-lemma
  (type "corollary")
  (alternate-names "Euclid's lemma" "Galois theory 1.5")
  (lookup-keys "euclidean domain" "prime" "divides product")
  (by claude))

;; (by claude)
(theorem prime-divides-prime-product
  (type "corollary")
  (alternate-names "Galois theory 1.6")
  (lookup-keys "prime" "associate" "product of primes")
  (by claude))

;; (by claude)
(theorem degree-proper-divisor
  (type "lemma")
  (alternate-names "Galois theory 1.7")
  (lookup-keys "euclidean domain" "gauge" "proper divisor")
  (by claude))

;; (by claude)
(theorem euclidean-domain-is-ufd
  (type "proposition")
  (alternate-names "Galois theory 1.8")
  (lookup-keys "euclidean domain" "unique factorization domain" "factorization")
  (by claude))

;; (by claude)
(theorem poly-division-with-remainder
  (type "proposition")
  (alternate-names "Division algorithm" "Galois theory 1.9")
  (lookup-keys "polynomial" "division with remainder" "field")
  (by claude))

;; (by claude)
(theorem poly-is-pid-and-ufd
  (type "corollary")
  (alternate-names "Galois theory 1.10")
  (lookup-keys "polynomial ring" "principal ideal domain" "unique factorization domain")
  (by claude))

;; (by claude)
(theorem prime-divides-binomial
  (type "lemma")
  (alternate-names "Galois theory 1.12")
  (lookup-keys "binomial coefficient" "prime" "divisibility")
  (by claude))

;; (by claude)
(theorem frobenius-field-hom
  (type "proposition")
  (alternate-names "Frobenius endomorphism" "Galois theory 1.14")
  (lookup-keys "frobenius map" "characteristic p" "field" "injective homomorphism")
  (by claude))

;; (by claude)
(theorem frobenius-additive
  (type "proposition")
  (alternate-names "Galois theory 1.14")
  (lookup-keys "frobenius map" "characteristic p" "additive")
  (by claude))

;; (by claude)
(theorem frobenius-injective
  (type "proposition")
  (alternate-names "Galois theory 1.14")
  (lookup-keys "frobenius map" "characteristic p" "injective")
  (by claude))

;; (by claude)
(theorem sdet-gcd-associated
  (type "corollary")
  (alternate-names "Galois theory 1.24")
  (lookup-keys "minors" "determinantal divisor" "gcd" "elementary operations")
  (by claude))

;; (by claude)
(theorem ccr-8-15-printed-order
  (type "proposition")
  (alternate-names "Smith normal form" "CCR 8.15")
  (lookup-keys "integers of a valued field" "matrix" "diagonal form" "elementary operations")
  (by claude))

;; (by claude)
(theorem ccr-8-15
  (type "proposition")
  (alternate-names "Smith normal form" "CCR 8.15")
  (lookup-keys "integers of a valued field" "matrix" "diagonal form" "divisibility chain" "elementary operations")
  (by claude))

;; (by claude)
(theorem ccr-8-16-printed-order
  (type "corollary")
  (alternate-names "Smith normal form" "CCR 8.16")
  (lookup-keys "integers of a valued field" "matrix" "elementary matrices")
  (by claude))

;; (by claude)
(theorem ccr-8-16
  (type "corollary")
  (alternate-names "Smith normal form" "CCR 8.16")
  (lookup-keys "integers of a valued field" "matrix" "divisibility chain" "elementary matrices")
  (by claude))

;; (by claude)
(theorem ccr-8-17
  (type "corollary")
  (alternate-names "CCR 8.17")
  (lookup-keys "integers of a valued field" "invertible matrix" "elementary matrices")
  (by claude))

;; (by claude)
(theorem smith-normal-form
  (type "proposition")
  (alternate-names "Smith normal form" "Galois theory 1.27")
  (lookup-keys "euclidean domain" "matrix" "normal form" "existence")
  (by claude))

;; (by claude)
(theorem smith-normal-form-unique
  (type "proposition")
  (alternate-names "Smith normal form" "Galois theory 1.27")
  (lookup-keys "euclidean domain" "matrix" "normal form" "uniqueness")
  (by claude))

;; (by claude)
(theorem cyclic-vector-companion
  (type "proposition")
  (alternate-names "Galois theory 1.36")
  (lookup-keys "cyclic vector" "companion matrix" "annihilating polynomial")
  (by claude))

;; (by claude)
(theorem charpoly-of-companion
  (type "proposition")
  (alternate-names "Galois theory 1.37")
  (lookup-keys "characteristic polynomial" "companion matrix")
  (by claude))

;; (by claude)
(theorem nilpotent-cyclic-vector
  (type "observation")
  (alternate-names "Galois theory 1.39")
  (lookup-keys "nilpotent operator" "cyclic vector")
  (by claude))

;; (by claude)
(theorem cyclic-decomposition-exists
  (type "proposition")
  (alternate-names "cyclic decomposition theorem" "rational canonical form" "Galois theory 1.40")
  (lookup-keys "linear operator" "cyclic subspace" "annihilating polynomial" "existence")
  (by claude))

;; (by claude)
(theorem cyclic-decomposition-unique
  (type "proposition")
  (alternate-names "cyclic decomposition theorem" "rational canonical form" "Galois theory 1.40")
  (lookup-keys "linear operator" "cyclic subspace" "invariant factors" "uniqueness")
  (by claude))

;; (by claude)
(theorem minimal-poly-is-last-cyclic-factor
  (type "corollary")
  (alternate-names "Galois theory 1.41")
  (lookup-keys "minimum polynomial" "cyclic decomposition")
  (by claude))

;; (by claude)
(theorem char-poly-is-product-of-cyclic-factors
  (type "corollary")
  (alternate-names "Galois theory 1.41")
  (lookup-keys "characteristic polynomial" "cyclic decomposition")
  (by claude))

;; (by claude)
(theorem minimal-poly-divides-char-poly
  (type "corollary")
  (alternate-names "Galois theory 1.41")
  (lookup-keys "minimum polynomial" "characteristic polynomial")
  (by claude))

;; (by claude)
(theorem cayley-hamilton
  (type "corollary")
  (alternate-names "Cayley-Hamilton theorem" "Galois theory 1.41")
  (lookup-keys "characteristic polynomial" "minimum polynomial" "linear operator")
  (by claude))

;; (by claude)
(theorem poly-root-iff-x-minus-divides
  (type "proposition")
  (alternate-names "Factor theorem" "Galois theory 1.43")
  (lookup-keys "polynomial" "root" "linear factor" "divisibility")
  (by claude))

;; (by claude)
(theorem poly-roots-at-most-degree
  (type "corollary")
  (alternate-names "Galois theory 1.45")
  (lookup-keys "polynomial" "roots" "degree")
  (by claude))

;; (by claude)
(theorem poly-vanishing-iff-zero
  (type "corollary")
  (alternate-names "Galois theory 1.46")
  (lookup-keys "polynomial" "vanishing" "finite field" "degree")
  (by claude))

;; (by claude)
(theorem eval-at-points-bijective-iff-distinct
  (type "proposition")
  (alternate-names "Galois theory 1.47")
  (lookup-keys "polynomial" "evaluation" "distinct points" "bijective")
  (by claude))

;; (by claude)
(theorem poly-interpolation-exists
  (type "proposition")
  (alternate-names "Lagrange interpolation" "Galois theory 1.47")
  (lookup-keys "polynomial" "interpolation" "distinct points")
  (by claude))

;; (by claude)
(theorem poly-determined-by-values
  (type "corollary")
  (alternate-names "Galois theory 1.48")
  (lookup-keys "polynomial" "infinite field" "polynomial function")
  (by claude))

;; (by claude)
(theorem finite-field-maps-are-polynomials
  (type "corollary")
  (alternate-names "Galois theory 1.49")
  (lookup-keys "finite field" "function" "polynomial function")
  (by claude))

;; (by claude)
(theorem unity-roots-card
  (type "proposition")
  (alternate-names "Galois theory 1.64")
  (lookup-keys "roots of unity" "field" "number of roots")
  (by claude))

;; (by claude)
(theorem finite-field-units-cyclic
  (type "proposition")
  (alternate-names "Galois theory 1.64")
  (lookup-keys "finite field" "multiplicative group" "cyclic group" "generator")
  (by claude))

;; (by claude)
(theorem unity-roots-at-most-d
  (type "proposition")
  (alternate-names "Galois theory 1.64")
  (lookup-keys "roots of unity" "field" "number of roots")
  (by claude))

;;; ===== algebraic-numbers =====
;;; ===== algebraic-numbers =====

;; CHECK: stated over RR, the notes' statement is over Z with c in N; a general real-order law, may be better left unlabelled here
;; (by claude)
(theorem rr-lt-add
  (type "proposition")
  (alternate-names "Algebraic numbers 1.1")
  (lookup-keys "order" "addition" "inequality")
  (by claude))

;; CHECK: stated over RR, the notes' statement is over Z with c in N
;; (by claude)
(theorem rr-lt-scale-pos
  (type "proposition")
  (alternate-names "Algebraic numbers 1.1")
  (lookup-keys "order" "multiplication" "inequality")
  (by claude))

;; (by claude)
(theorem nn-least-element
  (type "proposition")
  (alternate-names "Well-ordering principle" "Algebraic numbers 1.3")
  (lookup-keys "natural numbers" "least element" "well-ordering")
  (by claude))

;; (by claude)
(theorem nn-one-le-succ
  (type "proposition")
  (alternate-names "Algebraic numbers 1.4")
  (lookup-keys "natural numbers" "order" "successor")
  (by claude))

;; (by claude)
(theorem prime-factorization-exists
  (type "proposition")
  (alternate-names "Fundamental theorem of arithmetic" "Algebraic numbers 1.9")
  (lookup-keys "prime factorization" "existence" "integers")
  (by claude))

;; (by claude)
(theorem prime-factorization-unique
  (type "proposition")
  (alternate-names "Fundamental theorem of arithmetic" "Algebraic numbers 1.9")
  (lookup-keys "prime factorization" "uniqueness" "integers")
  (by claude))

;; (by claude)
(theorem prime-divides-product
  (type "proposition")
  (alternate-names "Euclid's lemma" "Algebraic numbers 1.10")
  (lookup-keys "prime" "divides product" "integers")
  (by claude))

;; (by claude)
(theorem nn-floor-unique
  (type "lemma")
  (alternate-names "Algebraic numbers 1.11")
  (lookup-keys "floor" "natural numbers" "division")
  (by claude))

;; (by claude)
(theorem nn-division-remainder
  (type "proposition")
  (alternate-names "Division algorithm" "Algebraic numbers 1.12")
  (lookup-keys "division with remainder" "quotient" "remainder")
  (by claude))

;; (by claude)
(theorem nn-division-remainder-unique
  (type "proposition")
  (alternate-names "Division algorithm" "Algebraic numbers 1.12")
  (lookup-keys "division with remainder" "uniqueness")
  (by claude))

;; (by claude)
(theorem zz-gcd-remainder
  (type "proposition")
  (alternate-names "Algebraic numbers 1.13")
  (lookup-keys "gcd" "remainder" "euclidean algorithm")
  (by claude))

;; (by claude)
(theorem euclid-two-steps-halve
  (type "lemma")
  (alternate-names "Algebraic numbers 1.15")
  (lookup-keys "euclidean algorithm" "running time" "gcd")
  (by claude))

;; (by claude)
(theorem zz-gcd-in-bezout-set
  (type "corollary")
  (alternate-names "Bezout's identity" "Algebraic numbers 1.17")
  (lookup-keys "gcd" "ideal" "linear combination")
  (by claude))

;; (by claude)
(theorem zz-bezout
  (type "corollary")
  (alternate-names "Bezout's identity" "Algebraic numbers 1.17")
  (lookup-keys "gcd" "linear combination" "integers")
  (by claude))

;; (by claude)
(theorem euler-phi-product
  (type "proposition")
  (alternate-names "Euler's product formula" "Algebraic numbers 1.19")
  (lookup-keys "euler totient" "prime divisors" "product formula")
  (by claude))

;; (by claude)
(theorem inclusion-exclusion
  (type "proposition")
  (alternate-names "Inclusion-exclusion principle" "Algebraic numbers 1.20")
  (lookup-keys "finite sets" "cardinality" "counting")
  (by claude))

;; (by claude)
(theorem inclusion-exclusion-union
  (type "corollary")
  (alternate-names "Inclusion-exclusion principle" "Algebraic numbers 1.21")
  (lookup-keys "finite sets" "union" "cardinality")
  (by claude))

;; (by claude)
(theorem euler-phi-multiplicative
  (type "proposition")
  (alternate-names "Algebraic numbers 1.23")
  (lookup-keys "euler totient" "multiplicative function" "coprime")
  (by claude))

;; (by claude)
(theorem multiplicative-bounded
  (type "lemma")
  (alternate-names "Algebraic numbers 1.24")
  (lookup-keys "multiplicative function" "bounded" "prime powers")
  (by claude))

;; (by claude)
(theorem euler-phi-ratio-limit
  (type "proposition")
  (alternate-names "Algebraic numbers 1.25")
  (lookup-keys "euler totient" "growth" "limit")
  (by claude))

;; (by claude)
(theorem euler-phi-lower-bound
  (type "corollary")
  (alternate-names "Algebraic numbers 1.26")
  (lookup-keys "euler totient" "lower bound" "growth")
  (by claude))

;; (by claude)
(theorem lagrange
  (type "proposition")
  (alternate-names "Lagrange's theorem" "Algebraic numbers 1.28")
  (lookup-keys "finite group" "subgroup" "cosets" "index")
  (by claude))

;; (by claude)
(theorem lagrange-element-order
  (type "corollary")
  (alternate-names "Algebraic numbers 1.29")
  (lookup-keys "finite group" "order of an element" "divides group order")
  (by claude))

;; (by claude)
(theorem zz-chinese-remainder
  (type "theorem")
  (alternate-names "Chinese remainder theorem" "Algebraic numbers 1.31")
  (lookup-keys "congruences" "coprime moduli" "integers")
  (by claude))

;; (by claude)
(theorem zz-linear-congruences
  (type "corollary")
  (alternate-names "Algebraic numbers 1.34")
  (lookup-keys "linear congruences" "system" "solvable")
  (by claude))

;; (by claude)
(theorem zz-cyclic-universal
  (type "proposition")
  (alternate-names "Algebraic numbers 1.36")
  (lookup-keys "cyclic group" "integers" "universal property")
  (by claude))

;; (by claude)
(theorem generator-count
  (type "proposition")
  (alternate-names "Algebraic numbers 1.38")
  (lookup-keys "cyclic group" "generators" "euler totient")
  (by claude))

;; (by claude)
(theorem cyclic-product-generator
  (type "proposition")
  (alternate-names "Algebraic numbers 1.39")
  (lookup-keys "cyclic group" "product" "coprime orders")
  (by claude))

;; (by claude)
(theorem algebraic-iff-invariant-module
  (type "proposition")
  (alternate-names "Algebraic numbers 4.18")
  (lookup-keys "algebraic element" "finitely generated module" "invariant submodule")
  (by claude))

;; (by claude)
(theorem algebraic-numbers-subring
  (type "corollary")
  (alternate-names "Algebraic numbers 4.19")
  (lookup-keys "algebraic elements" "subring" "integral elements")
  (by claude))

;; (by claude)
(theorem algebraic-degree-iff-invariant-space
  (type "proposition")
  (alternate-names "Algebraic numbers 4.22")
  (lookup-keys "algebraic element" "degree" "invariant subspace")
  (by claude))

;; (by claude)
(theorem algebraic-numbers-over-subfield-field
  (type "corollary")
  (alternate-names "Algebraic numbers 4.23")
  (lookup-keys "algebraic numbers" "field")
  (by claude))

;; (by claude)
(theorem algebraic-numbers-countable
  (type "corollary")
  (alternate-names "Algebraic numbers 4.23")
  (lookup-keys "algebraic numbers" "countable")
  (by claude))

;; (by claude)
(theorem algebraic-numbers-algebraically-closed
  (type "proposition")
  (alternate-names "Algebraic numbers 4.24")
  (lookup-keys "algebraic numbers" "algebraically closed" "field")
  (by claude))

;; (by claude)
(theorem algebraic-over-fractions-scaled
  (type "proposition")
  (alternate-names "Algebraic numbers 4.25")
  (lookup-keys "algebraic element" "integral element" "denominator")
  (by claude))

;; (by claude)
(theorem algebraic-over-qq-iff-fraction-of-algebraic-integers
  (type "corollary")
  (alternate-names "Algebraic numbers 4.26")
  (lookup-keys "algebraic numbers" "algebraic integers" "fractions" "rationals")
  (by claude))

;; (by claude)
(theorem finite-group-cyclic-criterion
  (type "lemma")
  (alternate-names "Algebraic numbers 5.44")
  (lookup-keys "finite abelian group" "cyclic" "elements of order dividing d")
  (by claude))

;; (by claude)
(theorem h2-loc-frechet
  (type "corollary")
  (alternate-names "Fourier integrals 11.8")
  (lookup-keys "entire function" "several complex variables" "Frechet space" "H2 loc" "L^2 norm over a polydisk")
  (by claude))

;; (by claude)
(theorem riemann-surface-localization
  (type "proposition")
  (alternate-names "Complex analysis 10.5" "Localization")
  (lookup-keys "Riemann surface" "holomorphic map" "open cover" "local property")
  (by claude))

;; (by claude)
(theorem riemann-surface-holomorphic-compose
  (type "proposition")
  (alternate-names "Complex analysis 10.6")
  (lookup-keys "Riemann surface" "holomorphic map" "composition" "chart")
  (by claude))

;; (by claude)
(theorem carleman-everywhere-defined-bounded
  (type "corollary")
  (alternate-names "CCR 10.34")
  (lookup-keys "Carleman operator" "bounded operator" "closed graph theorem" "everywhere defined")
  (by claude))

;; (by claude)
(theorem ess-sa-iff-unique-sa-operator
  (type "theorem")
  (alternate-names "Operadores 5.27(b)")
  (lookup-keys "essentially self-adjoint" "self-adjoint extension" "unique extension" "symmetric operator")
  (by claude))

;; (by claude)
(theorem ccr-6-18-local
  (type "proposition")
  (alternate-names "CCR 6.18")
  (lookup-keys "bicharacter" "faithful" "unipolar" "local field")
  (by claude))

;; (by claude)
(theorem local-nv-field-nontrivial-character-exists
  (type "theorem")
  (lookup-keys "additive character" "local field" "non-trivial character" "ring of integers")
  (by claude))

;; (by claude)
(theorem subgroup-character-extends
  (type "theorem")
  (alternate-names "Extension of characters")
  (lookup-keys "character" "abelian group" "subgroup" "unit circle" "Zorn's lemma")
  (by claude))

;; (by claude)
(theorem gns-construction
  (type "theorem")
  (alternate-names "GNS construction, existence and uniqueness")
  (lookup-keys "positive functional" "cyclic vector" "representation" "unitary equivalence")
  (by claude))

;; (by claude)
(theorem ultraweakly-continuous-functionals
  (type "theorem")
  (alternate-names "Ultraweakly continuous functionals on L(H) are trace functionals")
  (lookup-keys "ultraweak topology" "trace class" "finite rank" "weakly continuous functional" "predual")
  (by claude))

;; (by claude)
(theorem functional-star-ultraweakly-continuous
  (type "theorem")
  (alternate-names "The adjoint of an ultraweakly continuous functional")
  (lookup-keys "ultraweak topology" "adjoint functional" "trace class")
  (by claude))

;; (by claude)
(theorem functional-star-weakly-continuous
  (type "theorem")
  (alternate-names "The adjoint of a weakly continuous functional")
  (lookup-keys "weak operator topology" "adjoint functional" "finite rank")
  (by claude))

;; (by claude)
(theorem bounded-polar-decomposition
  (type "theorem")
  (alternate-names "Polar decomposition of a bounded operator")
  (lookup-keys "polar decomposition" "partial isometry" "absolute value" "positive square root")
  (by claude))

;; (by claude)
(theorem weak-dual-iff-hs-finite-rank
  (type "theorem")
  (alternate-names "Weakly continuous functionals on L(H) are Hilbert-Schmidt pairings with finite rank operators")
  (lookup-keys "weak operator topology" "finite rank" "Hilbert-Schmidt inner product")
  (by claude))

;; (by claude)
(theorem ultraweak-dual-iff-hilbert-schmidt
  (type "theorem")
  (alternate-names "Ultraweakly continuous functionals on L(H) are Hilbert-Schmidt pairings")
  (lookup-keys "ultraweak topology" "Hilbert-Schmidt operators" "predual")
  (by claude))

;; (by claude)
(theorem trace-functional-norm
  (type "theorem")
  (alternate-names "The norm of a trace functional is the trace norm")
  (lookup-keys "trace norm" "trace class" "dual of L(H)")
  (by claude))

;; (by claude)
(theorem trace-class-normed-space
  (type "theorem")
  (alternate-names "The trace norm is a norm on the trace class operators")
  (lookup-keys "trace norm" "trace class" "normed space")
  (by claude))

;; (by claude)
(theorem compact-ops-dual-trace-class
  (type "theorem")
  (alternate-names "The dual of the compact operators is the trace class")
  (lookup-keys "compact operators" "trace class" "dual space" "trace norm")
  (by claude))

;; (by claude)
(theorem finite-rank-projection-trace-bound
  (type "theorem")
  (alternate-names "A trace bound over finite rank projections")
  (lookup-keys "positive operator" "finite rank projection" "trace class")
  (by claude))

;; (by claude)
(theorem bounded-ops-are-the-dual-of-the-predual
  (type "theorem")
  (alternate-names "L(H) is the dual of the space of ultraweakly continuous functionals")
  (lookup-keys "predual" "ultraweak topology" "isometric isomorphism" "dual space")
  (by claude))

;; (by claude)
(theorem convex-set-weakly-closed-iff-strongly-closed
  (type "theorem")
  (alternate-names "A convex set of operators is weakly closed if and only if it is strongly closed")
  (lookup-keys "weak operator topology" "strong operator topology" "convex set")
  (by claude))

;; (by claude)
(theorem ultrastrongly-continuous-functionals
  (type "theorem")
  (alternate-names "Ultrastrongly continuous functionals on L(H) are given by two square summable sequences")
  (lookup-keys "ultrastrong topology" "continuous linear functional" "square summable")
  (by claude))

;; (by claude)
(theorem ultraweak-topology-is-pairing-topology
  (type "theorem")
  (alternate-names "The ultraweak topology is the weak topology of the pairing of L(H) with its predual")
  (lookup-keys "ultraweak topology" "predual" "pairing")
  (by claude))

;; (by claude)
(theorem ultrastrong-dual-equals-ultraweak-dual
  (type "theorem")
  (alternate-names "The ultrastrong and the ultraweak topology have the same continuous linear functionals")
  (lookup-keys "ultrastrong topology" "ultraweak topology" "dual space")
  (by claude))

;; (by claude)
(theorem convex-set-ultraweakly-closed-iff-ultrastrongly-closed
  (type "theorem")
  (alternate-names "A convex set of operators is ultraweakly closed if and only if it is ultrastrongly closed")
  (lookup-keys "ultraweak topology" "ultrastrong topology" "convex set")
  (by claude))

;; (by claude)
(theorem operator-topologies-coincide-on-bounded-sets
  (type "theorem")
  (alternate-names "The strong and ultrastrong, and the weak and ultraweak, topologies coincide on bounded sets")
  (lookup-keys "bounded set of operators" "ultrastrong topology" "ultraweak topology")
  (by claude))

;; (by claude)
(theorem ultraweak-topology-by-hilbert-schmidt-pairings
  (type "theorem")
  (alternate-names "The ultraweak topology is given by the pairings with Hilbert-Schmidt operators")
  (lookup-keys "ultraweak topology" "Hilbert-Schmidt inner product" "seminorm")
  (by claude))

;; (by claude)
(theorem ultrastrong-topology-by-hilbert-schmidt-norms
  (type "theorem")
  (alternate-names "The ultrastrong topology is given by the seminorms ||A T||_HS")
  (lookup-keys "ultrastrong topology" "Hilbert-Schmidt norm" "seminorm")
  (by claude))

;; (by claude)
(theorem functionals-below-correspondence
  (type "theorem")
  (alternate-names "The positive functionals below f correspond to operators of the commutant")
  (lookup-keys "positive functional" "commutant" "cyclic representation" "Radon-Nikodym")
  (by claude))

;; (by claude)
(theorem irreducible-iff-commutant-scalar
  (type "theorem")
  (alternate-names "Schur's lemma for representations of involutive Banach algebras")
  (lookup-keys "Schur's lemma" "irreducible representation" "commutant")
  (by claude))

;; (by claude)
(theorem irreducible-iff-pure-state
  (type "theorem")
  (alternate-names "A cyclic representation is irreducible if and only if its state is pure")
  (lookup-keys "irreducible representation" "pure state" "GNS representation")
  (by claude))

;; (by claude)
(theorem state-attaining-norm
  (type "theorem")
  (alternate-names "A state attains the norm of a positive element")
  (lookup-keys "state" "C*-algebra" "positive element" "norm")
  (by claude))

;; (by claude)
(theorem norming-states-closed-extremal
  (type "theorem")
  (alternate-names "The states attaining the norm of a positive element are a closed extremal set")
  (lookup-keys "state" "extremal subset" "weak* topology")
  (by claude))

;; (by claude)
(theorem irreducible-representation-attaining-norm
  (type "theorem")
  (alternate-names "An irreducible representation attains the norm of an element")
  (lookup-keys "irreducible representation" "C*-algebra" "norm")
  (by claude))

;; (by claude)
(theorem gelfand-naimark
  (type "theorem")
  (alternate-names "Gelfand-Naimark theorem: a C*-algebra is isometrically *-isomorphic to a norm closed *-algebra of operators")
  (lookup-keys "Gelfand-Naimark" "C*-algebra" "isometric representation" "GNS representation" "direct sum of representations")
  (by claude))

;; (by claude)
(theorem pure-state-extends-from-subalgebra
  (type "theorem")
  (alternate-names "A pure state of a closed *-subalgebra extends to a pure state")
  (lookup-keys "pure state" "extension" "closed *-subalgebra" "Krein-Milman")
  (by claude))

;; (by claude)
(theorem radical-is-joint-kernel-of-irreducible-representations
  (type "theorem")
  (alternate-names "The radical is the joint kernel of the irreducible representations")
  (lookup-keys "radical" "irreducible representation" "pure state" "Krein-Milman")
  (by claude))

;; (by claude)
(theorem bicommutant-is-ultrastrong-closure
  (type "theorem")
  (alternate-names "The bicommutant of an involutive algebra of operators is its ultrastrong closure")
  (lookup-keys "bicommutant" "ultrastrong topology" "double commutant theorem")
  (by claude))

;; (by claude)
(theorem kaplansky-density
  (type "theorem")
  (alternate-names "Kaplansky density theorem")
  (lookup-keys "Kaplansky density theorem" "unit ball" "strong operator topology" "self-adjoint operator")
  (by claude))

;; (by claude)
(theorem von-neumann-algebra-iff-unit-ball-weakly-closed
  (type "theorem")
  (alternate-names "An involutive algebra of operators is a von Neumann algebra if and only if its unit ball is weakly closed")
  (lookup-keys "von Neumann algebra" "unit ball" "weak operator topology")
  (by claude))

;; (by claude)
(theorem closed-operator-abs-domain
  (type "theorem")
  (alternate-names "A closed operator and its absolute value have the same domain")
  (lookup-keys "closed operator" "absolute value of an operator" "domain")
  (by claude))

;; (by claude)
(theorem closed-operator-polar-decomposition
  (type "theorem")
  (alternate-names "Polar decomposition of a closed operator")
  (lookup-keys "polar decomposition" "closed operator" "partial isometry")
  (by claude))

;; (by claude)
(theorem closed-operator-bounded-transform
  (type "theorem")
  (alternate-names "The bounded transform of a closed, densely defined operator")
  (lookup-keys "bounded transform" "closed operator" "resolvent")
  (by claude))

;; (by claude)
(theorem representation-extends-from-subalgebra
  (type "theorem")
  (alternate-names "A representation of a closed involutive subalgebra with the same order extends to the whole algebra")
  (lookup-keys "extension of a representation" "isometry" "GNS construction")
  (by claude))

;; (by claude)
(theorem irreducible-representation-extends-from-subalgebra
  (type "theorem")
  (alternate-names "An irreducible representation of a closed involutive subalgebra with the same order extends to an irreducible representation")
  (lookup-keys "irreducible representation" "pure state" "extension of a representation")
  (by claude))

;; (by claude)
(theorem self-adjoint-part-embeds-in-continuous-functions-on-states
  (type "theorem")
  (alternate-names "The self-adjoint part of a C*-algebra embeds isometrically and in order in the continuous functions on its state space")
  (lookup-keys "state space" "weak* topology" "order isomorphism" "isometry")
  (by claude))

;; (by claude)
(theorem elliptic-root-count
  (type "corollary")
  (alternate-names "The number of roots of f = c for an elliptic function")
  (lookup-keys "elliptic function" "fundamental parallelogram" "counting multiplicities")
  (by claude))

;; (by claude)
(theorem elliptic-nonconstant-zero-and-pole
  (type "theorem")
  (alternate-names "A nonconstant elliptic function has a zero and a pole")
  (lookup-keys "elliptic function" "pole" "zero")
  (by claude))

;; (by claude)
(theorem weierstrass-p-two-roots
  (type "theorem")
  (alternate-names "The Weierstrass p-function takes every value twice")
  (lookup-keys "Weierstrass p-function" "elliptic function" "double root")
  (by claude))

;; (by claude)
(theorem weierstrass-p-half-periods
  (type "theorem")
  (alternate-names "The values of the Weierstrass p-function at the half periods are distinct")
  (lookup-keys "Weierstrass p-function" "half period")
  (by claude))

;; (by claude)
(theorem weierstrass-p-derivative-zeros
  (type "theorem")
  (alternate-names "The zeros of the derivative of the Weierstrass p-function are the half periods")
  (lookup-keys "Weierstrass p-function" "half period" "derivative")
  (by claude))

;; (by claude)
(theorem lattice-sum-abs-converges
  (type "theorem")
  (alternate-names "The lattice sums of weight at least 3 converge absolutely")
  (lookup-keys "lattice sum" "Eisenstein series" "absolute convergence")
  (by claude))

;; (by claude)
(theorem weierstrass-p-differential-equation
  (type "theorem")
  (alternate-names "The differential equation of the Weierstrass p-function")
  (lookup-keys "Weierstrass p-function" "differential equation" "Eisenstein series")
  (by claude))

;; (by claude)
(theorem weierstrass-p-laurent-expansion
  (type "theorem")
  (alternate-names "The Laurent expansion of the Weierstrass p-function at 0")
  (lookup-keys "Weierstrass p-function" "Laurent expansion" "Eisenstein series")
  (by claude))

;; (by claude)
(theorem weierstrass-cubic-parametrization
  (type "theorem")
  (alternate-names "The Weierstrass p-function and its derivative parametrize a cubic curve")
  (lookup-keys "Weierstrass p-function" "elliptic curve" "cubic curve")
  (by claude))

;; (by claude)
(theorem weierstrass-cubic-roots
  (type "theorem")
  (alternate-names "The roots of the Weierstrass cubic")
  (lookup-keys "Weierstrass p-function" "cubic curve" "half period")
  (by claude))

;; (by claude)
(theorem even-periodic-polynomial-in-p
  (type "theorem")
  (alternate-names "An even elliptic function with poles on the lattice only is a polynomial in the Weierstrass p-function")
  (lookup-keys "Weierstrass p-function" "elliptic function" "even function" "polynomial")
  (by claude))

;; (by claude)
(theorem even-elliptic-rational-in-p
  (type "theorem")
  (alternate-names "An even elliptic function is a rational function of the Weierstrass p-function")
  (lookup-keys "Weierstrass p-function" "elliptic function" "even function")
  (by claude))

;; (by claude)
(theorem elliptic-rational-in-p-and-derivative
  (type "theorem")
  (alternate-names "The elliptic functions are the rational functions of p and p'")
  (lookup-keys "Weierstrass p-function" "elliptic function" "field of elliptic functions")
  (by claude))

;; (by claude)
(theorem urep-char-operations
  (type "theorem")
  (alternate-names "Characters of the direct sum, the tensor product, the Hilbert-Schmidt product, the conjugate and the trivial representation")
  (lookup-keys "character of a representation" "tensor product of representations" "trace")
  (by claude))

;; (by claude)
(theorem character-functions-closed
  (type "theorem")
  (alternate-names "The character functions of a compact group are closed under addition, multiplication and conjugation")
  (lookup-keys "character function" "compact group")
  (by claude))

;; (by claude)
(theorem intertwiner-dimension-formula
  (type "theorem")
  (alternate-names "The dimension of the space of intertwining operators is the inner product of the characters")
  (lookup-keys "intertwining operator" "character" "Haar measure")
  (by claude))

;; (by claude)
(theorem urep-irreducible-iff-character-norm-one
  (type "theorem")
  (alternate-names "A finite-dimensional representation of a compact group is irreducible if and only if its character has norm 1")
  (lookup-keys "irreducible representation" "character" "irreducibility criterion")
  (by claude))

;; (by claude)
(theorem multiplicity-formula
  (type "theorem")
  (alternate-names "The multiplicity of an irreducible representation is the inner product of the characters")
  (lookup-keys "multiplicity" "irreducible representation" "character")
  (by claude))

;; (by claude)
(theorem irreducible-multiplicities-unique
  (type "theorem")
  (alternate-names "The decomposition of a finite-dimensional representation into irreducible ones is unique up to equivalence")
  (lookup-keys "multiplicity" "irreducible representation" "decomposition")
  (by claude))

;; (by claude)
(theorem op-trace-hilbert-sum
  (type "theorem")
  (alternate-names "The trace is the sum of the traces on the invariant summands")
  (lookup-keys "trace" "orthogonal direct sum")
  (by claude))

;; (by claude)
(theorem equal-characters-unitarily-equivalent
  (type "theorem")
  (alternate-names "Finite-dimensional representations with the same character are unitarily equivalent")
  (lookup-keys "character" "unitary equivalence" "compact group")
  (by claude))

;; (by claude)
(theorem irreducible-subrepresentation-of-multiple
  (type "corollary")
  (alternate-names "An irreducible subrepresentation of a multiple of an irreducible representation is equivalent to it")
  (lookup-keys "subrepresentation" "irreducible representation")
  (by claude))

;; (by claude)
(theorem abelian-irreducible-character
  (type "theorem")
  (alternate-names "An irreducible unitary representation of a compact abelian group is one-dimensional and given by a character")
  (lookup-keys "abelian group" "character" "irreducible representation")
  (by claude))

;; (by claude)
(theorem continuous-characters-separate-points
  (type "theorem")
  (alternate-names "The continuous characters of a compact abelian group separate its points")
  (lookup-keys "abelian group" "character" "separation of points")
  (by claude))

;; (by claude)
(theorem distinct-group-characters-orthogonal
  (type "theorem")
  (alternate-names "Distinct continuous characters of a compact group are orthogonal")
  (lookup-keys "character" "Haar measure" "orthogonality")
  (by claude))

;; (by claude)
(theorem separating-characters-are-all
  (type "theorem")
  (alternate-names "A set of characters closed under product and conjugation which separates points is the set of all characters")
  (lookup-keys "character" "Stone-Weierstrass" "abelian group")
  (by claude))

;; (by claude)
(theorem primary-decomposition
  (type "theorem")
  (alternate-names "A unitary representation of a compact group is the Hilbert sum of its primary components")
  (lookup-keys "primary component" "irreducible representation" "orthogonal direct sum")
  (by claude))

;; (by claude)
(theorem primary-component-least
  (type "theorem")
  (alternate-names "The primary component is the least closed subspace that contains the irreducible subspaces of the given character")
  (lookup-keys "primary component" "invariant subspace")
  (by claude))

;; (by claude)
(theorem characters-span-class-functions
  (type "theorem")
  (alternate-names "The irreducible characters of a compact group are an orthonormal basis of the square-integrable class functions")
  (lookup-keys "irreducible character" "class function" "orthonormal basis")
  (by claude))

;; (by claude)
(theorem class-function-orthogonal-to-characters-is-zero
  (type "theorem")
  (alternate-names "A square-integrable class function orthogonal to every irreducible character is zero")
  (lookup-keys "irreducible character" "class function")
  (by claude))

;; (by claude)
(theorem orthonormal-family-spans-closed-subspace
  (type "theorem")
  (alternate-names "An orthonormal family total in a closed subspace of a Hilbert space spans it densely")
  (lookup-keys "orthonormal family" "closed subspace" "Hilbert space")
  (by claude))

;; (by claude)
(theorem l2-class-functions-iff-invariant-almost-everywhere
  (type "theorem")
  (alternate-names "The class of f is a class function iff f is invariant under conjugation almost everywhere")
  (lookup-keys "class function" "conjugation")
  (by claude))

;; (by claude)
(theorem conjugation-preserves-haar
  (type "theorem")
  (alternate-names "Conjugation preserves the Haar measure of a compact group")
  (lookup-keys "Haar measure" "conjugation")
  (by claude))

;; (by claude)
(theorem outer-tensor-of-irreducibles-irreducible
  (type "theorem")
  (alternate-names "The outer tensor product of irreducible representations of two compact groups is irreducible")
  (lookup-keys "outer tensor product" "irreducible representation" "product of groups")
  (by claude))

;; (by claude)
(theorem outer-tensors-of-inequivalent-irreducibles-inequivalent
  (type "theorem")
  (alternate-names "Outer tensor products of inequivalent irreducible representations are inequivalent")
  (lookup-keys "outer tensor product" "irreducible representation" "equivalence of representations")
  (by claude))

;; (by claude)
(theorem haar-integral-of-product-function
  (type "theorem")
  (alternate-names "The Haar integral of u(a) v(b) on a product of compact groups is the product of the Haar integrals")
  (lookup-keys "Haar integral" "product of groups" "Fubini")
  (by claude))

;; (by claude)
(theorem metric-group-prod-is-metric-group
  (type "theorem")
  (alternate-names "The product of two metric groups is a metric group")
  (lookup-keys "metric group" "product of groups")
  (by claude))

;; (by claude)
(theorem countable-discrete-group-isomorphic-to-bidual
  (type "theorem")
  (alternate-names "Pontryagin duality for a countable discrete abelian group")
  (lookup-keys "Pontryagin duality" "dual group" "bidual" "discrete abelian group")
  (by claude))

;; (by claude)
(theorem evaluation-map-natural-compact-groups
  (type "theorem")
  (alternate-names "Naturality of the bidual embedding, compact abelian groups")
  (lookup-keys "Pontryagin duality" "natural transformation" "dual homomorphism")
  (by claude))

;; (by claude)
(theorem evaluation-map-natural-discrete-groups
  (type "theorem")
  (alternate-names "Naturality of the bidual embedding, countable discrete abelian groups")
  (lookup-keys "Pontryagin duality" "natural transformation" "dual homomorphism")
  (by claude))

;; (by claude)
(theorem dual-group-convergence
  (type "theorem")
  (alternate-names "Convergence in the dual group is uniform convergence on compact sets")
  (lookup-keys "dual group" "compact-open topology" "uniform convergence on compacta")
  (by claude))

;; (by claude)
(theorem dual-of-compact-abelian-group-countable
  (type "theorem")
  (alternate-names "A compact metrizable abelian group has countably many characters")
  (lookup-keys "dual group" "countable" "characters")
  (by claude))

;; (by claude)
(theorem dual-object-of-compact-abelian-group
  (type "theorem")
  (alternate-names "The irreducible characters of a compact abelian group are its continuous characters")
  (lookup-keys "dual object" "irreducible characters" "abelian group")
  (by claude))

;; (by claude)
(theorem compact-abelian-group-isomorphic-to-bidual
  (type "theorem")
  (alternate-names "Pontryagin duality for a compact abelian group")
  (lookup-keys "Pontryagin duality" "dual group" "bidual" "compact abelian group")
  (by claude))

;; (by claude)
(theorem closed-subgroup-with-trivial-annihilator-is-all
  (type "theorem")
  (alternate-names "A closed subgroup of a compact abelian group with trivial annihilator is the whole group")
  (lookup-keys "annihilator" "closed subgroup" "character")
  (by claude))

;; (by claude)
(theorem unitary-metric-group-is-metric-group
  (type "theorem")
  (alternate-names "The unitary group with the operator-norm distance is a metric group")
  (lookup-keys "unitary group" "operator norm" "metric group")
  (by claude))

;; (by claude)
(theorem compact-group-closed-subgroup-of-unitary-product
  (type "theorem")
  (alternate-names "A compact group is a closed subgroup of a product of finite-dimensional unitary groups")
  (lookup-keys "compact group" "unitary group" "closed subgroup" "product of groups" "embedding")
  (by claude))

;; (by claude)
(theorem metric-group-seq-prod-is-metric-group
  (type "theorem")
  (alternate-names "A countable product of metric groups is a metric group")
  (lookup-keys "product of groups" "countable product" "metric group")
  (by claude))

;; (by claude)
(theorem compact-group-injective-homomorphism-embedding
  (type "theorem")
  (alternate-names "A continuous injective homomorphism of a compact group is a homeomorphism onto a closed subgroup")
  (lookup-keys "compact group" "homomorphism" "closed subgroup" "homeomorphism")
  (by claude))

;; (by claude)
(theorem collinear-points-sum-to-lattice-point
  (type "lemma")
  (alternate-names "Collinear points of the Weierstrass cubic sum to a lattice point")
  (lookup-keys "Weierstrass p-function" "elliptic curve" "addition theorem")
  (by claude))

;; (by claude)
(theorem weierstrass-p-addition-formula
  (type "theorem")
  (alternate-names "The addition theorem of the Weierstrass p-function")
  (lookup-keys "Weierstrass p-function" "addition theorem" "elliptic curve")
  (by claude))

;; (by claude)
(theorem weierstrass-p-duplication-formula
  (type "theorem")
  (alternate-names "The duplication formula of the Weierstrass p-function")
  (lookup-keys "Weierstrass p-function" "duplication formula")
  (by claude))

;; (by claude)
(theorem weierstrass-sigma-product
  (type "proposition")
  (alternate-names "The Weierstrass sigma function")
  (lookup-keys "Weierstrass sigma function" "infinite product" "canonical product" "lattice")
  (by claude))

;; (by claude)
(theorem same-automorphy-factor-quotient-constant
  (type "observation")
  (alternate-names "Functions with one automorphy factor and no zeros are proportional")
  (lookup-keys "automorphy factor" "elliptic function" "theta function")
  (by claude))

;; (by claude)
(theorem theta-translate-automorphy
  (type "observation")
  (alternate-names "The automorphy factor of a translated theta function")
  (lookup-keys "theta function" "automorphy factor" "translation")
  (by claude))

;; (by claude)
(theorem theta-translate-quasi-period
  (type "observation")
  (alternate-names "The quasi-periods of a translated theta function")
  (lookup-keys "theta function" "quasi-period" "translation")
  (by claude))

;; (by claude)
(theorem normal-series-complex-integral
  (type "lemma")
  (alternate-names "Termwise integration of a normally convergent complex series")
  (lookup-keys "series" "integral" "dominated convergence")
  (by claude))

;; (by claude)
(theorem fourier-telescoping-sum
  (type "lemma")
  (alternate-names "A telescoping sum of Fourier transform values")
  (lookup-keys "Fourier transform" "Poisson summation" "Riemann-Lebesgue lemma")
  (by claude))

;; (by claude)
(theorem lattice-step-function
  (type "lemma")
  (alternate-names "The step function of a sequence on the cells of a lattice")
  (lookup-keys "Poisson summation" "step function" "integral")
  (by claude))

;; (by claude)
(theorem poisson-summation
  (type "proposition")
  (alternate-names "Poisson summation formula")
  (lookup-keys "Poisson summation" "Fourier transform" "Schwartz space" "theta function")
  (by claude))

;; (by claude)
(theorem theta-functional-equation
  (type "proposition")
  (alternate-names "functional equation of the theta function")
  (lookup-keys "theta function" "Poisson summation" "Jacobi identity" "principal square root")
  (by claude))

;; (by claude)
(theorem elliptic-residue-sum
  (type "proposition")
  (alternate-names "residue sum of an elliptic function")
  (lookup-keys "elliptic function" "residue" "period parallelogram")
  (by claude))

;; (by claude)
(theorem residue-affine-pullback
  (type "lemma")
  (alternate-names "residue under an affine change of variable")
  (lookup-keys "residue" "change of variable" "meromorphic function")
  (by claude))

;; (by claude)
(theorem diff-ops-commute-mod-lower-order
  (type "lemma")
  (alternate-names "Operadores Lemma 6.9" "differential operators commute modulo lower order")
  (lookup-keys "differential operator" "commutator" "order")
  (by claude))

;; (by claude)
(theorem diff-op-min-iff-some-order
  (type "observation")
  (lookup-keys "differential operator" "order")
  (by claude))

;; (by claude)
(theorem gen-sing-support-add-smooth
  (type "proposition")
  (alternate-names "singular support modulo smooth functions")
  (lookup-keys "singular support" "generalized function" "smooth function")
  (by claude))

;; (by claude)
(theorem sing-support-sine-plus-dirac
  (type "observation")
  (alternate-names "Operadores Exercise 6.3 (c)")
  (lookup-keys "dirac delta" "singular support" "sine")
  (by claude))

;; (by claude)
(theorem unitary-test-extends-to-generalized
  (type "proposition")
  (alternate-names "Operadores Exercise 6.4 (a)")
  (lookup-keys "unitary operator" "generalized function" "test function" "extension")
  (by claude))

;; (by claude)
(theorem power-of-coordinate-smooth
  (type "proposition")
  (alternate-names "real powers are smooth on the half-line")
  (lookup-keys "real power" "smooth function" "half-line")
  (by claude))

;; (by claude)
(theorem local-field-finite-over-base
  (type "theorem")
  (alternate-names "A local field is a finite extension of its base field B(K)")
  (lookup-keys "local field" "finite extension" "base field" "non-archimedean")
  (by claude))

;; (by claude)
(theorem local-field-base-is-padic
  (type "theorem")
  (alternate-names "The base field of a local field of characteristic 0 is the field of p-adic numbers")
  (lookup-keys "local field" "p-adic numbers" "base field")
  (by claude))

;; (by claude)
(theorem local-field-base-is-laurent-series
  (type "theorem")
  (alternate-names "The base field of a local field of characteristic p is the field of Laurent series over F_p")
  (lookup-keys "local field" "Laurent series" "base field")
  (by claude))

;; (by claude)
(theorem fields-with-common-digits-isomorphic
  (type "theorem")
  (alternate-names "Complete fields with the same digits are isomorphic")
  (lookup-keys "non-archimedean" "complete field" "isomorphism")
  (by claude))

;; (by claude)
(theorem norm-power-isomorphism-isometry
  (type "theorem")
  (alternate-names "An isomorphism which carries the powers of the parameter to the powers of the parameter preserves the norm")
  (lookup-keys "non-archimedean" "isometry")
  (by claude))

;; (by claude)
(theorem local-field-degree-over-base-char-0
  (type "theorem")
  (alternate-names "The degree of a local field of characteristic 0 over the field of p-adic numbers")
  (lookup-keys "local field" "degree" "ramification index" "residue field")
  (by claude))

;; (by claude)
(theorem local-field-degree-over-base-char-p
  (type "theorem")
  (alternate-names "The degree of a local field of characteristic p over its base field")
  (lookup-keys "local field" "degree" "residue field")
  (by claude))

;; (by claude)
(theorem sing-support-abs-power
  (type "proposition")
  (alternate-names "Operadores Exercicio 6.3 (b)" "singular support of a power of the absolute value")
  (lookup-keys "singular support" "generalized function" "power function" "locally integrable")
  (by claude))

;; (by claude)
(theorem abs-power-locally-integrable
  (type "proposition")
  (alternate-names "a power of the absolute value with exponent above -1 is locally integrable")
  (lookup-keys "locally integrable" "power function" "Lebesgue integral")
  (by claude))

;; (by claude)
(theorem smooth-two-sided-power
  (type "lemma")
  (lookup-keys "smooth function" "power function" "one-sided")
  (by claude))

;; (by claude)
(theorem smooth-zero-of-lambda-zero
  (type "lemma")
  (alternate-names "a smooth function that is zero as a generalized function is zero")
  (lookup-keys "generalized function" "smooth function" "test function")
  (by claude))

;; (by claude)
(theorem gen-lambda-local-representative
  (type "lemma")
  (lookup-keys "generalized function" "locally integrable" "restriction")
  (by claude))

;; (by claude)
(theorem real-power-deriv
  (type "lemma")
  (alternate-names "derivative of a real power")
  (lookup-keys "derivative" "power function")
  (by claude))

;; (by claude)
(theorem integrable-of-bounded-truncations
  (type "lemma")
  (lookup-keys "Lebesgue integral" "monotone convergence" "truncation")
  (by claude))

;; (by claude)
(theorem spectral-hom-bounded-convergence-wot
  (type "proposition")
  (alternate-names "BanachAlgebras Proposition 5.12" "bounded pointwise convergence gives weak operator convergence")
  (lookup-keys "spectral homomorphism" "weak operator topology" "bounded convergence" "pointwise convergence")
  (by claude))

;; (by claude)
(theorem complex-measure-dominated-convergence
  (type "theorem")
  (alternate-names "dominated convergence theorem for complex measures")
  (lookup-keys "dominated convergence" "complex measure" "integral")
  (by claude))

;; (by claude)
(theorem complex-measure-bounded-convergence
  (type "theorem")
  (alternate-names "bounded convergence theorem for complex measures")
  (lookup-keys "bounded convergence" "dominated convergence" "complex measure" "bounded measurable function")
  (by claude))

;; (by claude)
(theorem complex-integral-bounded-convergence
  (type "lemma")
  (alternate-names "bounded convergence theorem for a finite measure")
  (lookup-keys "bounded convergence" "finite measure" "integral")
  (by claude))

;; (by claude)
(theorem wot-converges-of-ip-converges
  (type "lemma")
  (alternate-names "BanachAlgebras Remark 5.5 (one half)")
  (lookup-keys "weak operator topology" "convergence" "inner product")
  (by claude))

;; (by claude)
(theorem top-converges-of-nn-net
  (type "lemma")
  (lookup-keys "net" "sequence" "convergence" "topological space")
  (by claude))

;; (by claude)
(theorem cc-limit-four-combination
  (type "lemma")
  (lookup-keys "limit" "complex sequence" "linear combination")
  (by claude))

;; (by claude)
(theorem simple-fns-dense-l2
  (type "theorem")
  (alternate-names "simple functions are dense in L^2" "th-main Lema 1.45")
  (lookup-keys "simple function" "dense" "L^2" "square integrable")
  (by claude))

;; (by claude)
(theorem cl2d-simple-approx
  (type "lemma")
  (alternate-names "approximation of an L^2 function by a simple function")
  (lookup-keys "simple function" "approximation" "L^2 norm")
  (by claude))

;; (by claude)
(theorem step-fn-near-lp
  (type "lemma")
  (lookup-keys "step function" "L^p" "approximation")
  (by claude))

;; (by claude)
(theorem clp-space-is-banach
  (type "theorem")
  (alternate-names "L^p is a Banach space" "Riesz-Fischer theorem" "th-main Proposicao 1.49")
  (lookup-keys "L^p space" "Banach space" "complete" "almost everywhere")
  (by claude))

;; (by claude)
(theorem lp-space-is-banach
  (type "theorem")
  (alternate-names "L^p over R or C is a Banach space")
  (lookup-keys "L^p space" "Banach space" "complete")
  (by claude))

;; (by claude)
(theorem seminorm-quotient-is-banach
  (type "theorem")
  (alternate-names "the quotient by the kernel of a complete seminorm is a Banach space")
  (lookup-keys "seminorm" "quotient" "Banach space")
  (by claude))

;; (by claude)
(theorem l2-separable-iff-measure-separable
  (type "theorem")
  (alternate-names "L^2 is separable iff the measure space is separable" "th-main Prop. 1.44 (2)")
  (lookup-keys "separable" "L^2" "measure algebra" "symmetric difference")
  (by claude))

;; (by claude)
(theorem cc-fns-dense-l2
  (type "theorem")
  (alternate-names "continuous functions of compact support are dense in L^2" "th-main Prop. 1.44 (3)")
  (lookup-keys "compact support" "dense" "L^2" "locally compact")
  (by claude))

;; (by claude)
(theorem separable-of-separating-sequence
  (type "lemma")
  (alternate-names "a Hilbert space with a total sequence is separable")
  (lookup-keys "total sequence" "separable" "Hilbert space")
  (by claude))

;; (by claude)
(theorem metric-identification-is-metric-space
  (type "theorem")
  (alternate-names "metric space of a pseudometric space")
  (lookup-keys "pseudometric" "quotient" "metric identification")
  (by claude))

;; (by claude)
(theorem indicator-l2-distance
  (type "lemma")
  (lookup-keys "indicator" "L^2 norm" "symmetric difference")
  (by claude))

;; (by claude)
(theorem l2-pd-kernel-positive-op
  (type "theorem")
  (alternate-names "a positive definite L^2 kernel gives a positive integral operator" "th-main Exercise 3.17")
  (lookup-keys "positive definite kernel" "integral operator" "positive operator" "L^2")
  (by claude))

;; (by claude)
(theorem l2-pd-kernel-eigenvalue-pos
  (type "corollary")
  (alternate-names "the nonzero eigenvalues of a positive definite L^2 kernel are positive")
  (lookup-keys "positive definite kernel" "eigenvalue" "integral operator")
  (by claude))

;; (by claude)
(theorem kernel-average-nonneg
  (type "lemma")
  (alternate-names "averaging a positive definite kernel over its points")
  (lookup-keys "positive definite kernel" "double integral" "averaging")
  (by claude))

;; (by claude)
(theorem wigner-theorem
  (type "theorem")
  (alternate-names "Wigner's theorem" "RKHS 5.39" "Operadores 9.26")
  (lookup-keys "quantum automorphism" "projective space" "antilinear" "isometry" "ray")
  (by claude))

;; (by claude)
(theorem wigner-existence
  (type "theorem")
  (alternate-names "Wigner's theorem, existence" "RKHS 5.37")
  (lookup-keys "quantum automorphism" "projective space" "antilinear" "isometry")
  (by claude))

;; (by claude)
(theorem phase-automorphism-isometry-unique
  (type "proposition")
  (alternate-names "RKHS 5.38" "RKHS 5.33 with uniqueness up to a phase")
  (lookup-keys "phase automorphism" "isometry" "antilinear" "unique up to a phase")
  (by claude))

;; (by claude)
(theorem isometry-unique-up-to-phase
  (type "proposition")
  (lookup-keys "isometry" "antilinear" "phase factor")
  (by claude))

;; (by claude)
(theorem quantum-automorphism-iff-overlap
  (type "lemma")
  (alternate-names "preserving the distance of P(H) is preserving the transition probability")
  (lookup-keys "projective space" "transition probability" "quantum automorphism")
  (by claude))

;; (by claude)
(theorem wigner-theorem-over-reals
  (type "theorem")
  (alternate-names "Wigner's theorem over R" "RKHS 5.40")
  (lookup-keys "real Hilbert space" "isometry" "up to sign" "inner product")
  (by claude))

;; (by claude)
(theorem inner-product-preserving-map-is-real-linear
  (type "lemma")
  (lookup-keys "real Hilbert space" "isometry" "linear")
  (by claude))

;; (by claude)
(theorem kato-rellich-self-adjoint-sum
  (type "theorem")
  (alternate-names "Kato-Rellich theorem, part (i)" "Operadores 9.27 (i)")
  (lookup-keys "self-adjoint" "perturbation" "relatively bounded" "unbounded operator")
  (by claude))

;; (by claude)
(theorem self-adjoint-of-symmetric-full-ranges
  (type "proposition")
  (alternate-names "a symmetric operator T with T + ik and T - ik onto is self-adjoint")
  (lookup-keys "self-adjoint" "symmetric" "range" "unbounded operator")
  (by claude))

;; (by claude)
(theorem one-minus-contraction-onto
  (type "lemma")
  (lookup-keys "Neumann series" "contraction" "onto")
  (by claude))

;; (by claude)
(theorem roots-of-unity-cyclic
  (type "proposition")
  (alternate-names "the n-th roots of unity in a field form a cyclic group")
  (lookup-keys "roots of unity" "cyclic group" "field")
  (by claude))

;; (by claude)
(theorem primitive-roots-of-unity-count
  (type "proposition")
  (alternate-names "number of primitive roots of unity in a field")
  (lookup-keys "primitive root of unity" "Euler totient")
  (by claude))

;; (by claude)
(theorem finite-field-units-prime-power-decomposition
  (type "proposition")
  (alternate-names "the multiplicative group of a finite field is a product of cyclic groups of prime power order")
  (lookup-keys "finite field" "multiplicative group" "cyclic group")
  (by claude))

;; (by claude)
(theorem divides-product-count
  (type "lemma")
  (alternate-names "the number of m up to a with a dividing m n is gcd(n, a)")
  (lookup-keys "greatest common divisor" "divisibility")
  (by claude))

;; (by claude)
(theorem roots-of-unity-count
  (type "proposition")
  (alternate-names "a finite field with q elements has gcd(n, q - 1) n-th roots of unity")
  (lookup-keys "finite field" "roots of unity" "greatest common divisor")
  (by claude))

;; (by claude)
(theorem frobenius-automorphism-finite
  (type "proposition")
  (alternate-names "the Frobenius map of a finite field is an automorphism")
  (lookup-keys "Frobenius" "finite field" "automorphism")
  (by claude))

;; (by claude)
(theorem finite-field-power-card
  (type "proposition")
  (alternate-names "x^q = x in a field with q elements")
  (lookup-keys "finite field" "Fermat's little theorem")
  (by claude))

;; (by claude)
(theorem splitting-extension-exists
  (type "proposition")
  (alternate-names "every polynomial splits in an extension field" "existence of splitting fields")
  (lookup-keys "splitting field" "field extension" "polynomial")
  (by claude))

;; (by claude)
(theorem finite-field-of-prime-power-order-exists
  (type "proposition")
  (alternate-names "existence of a finite field with p^d elements")
  (lookup-keys "finite field" "prime power")
  (by claude))

;; (by claude)
(theorem finite-fields-of-equal-cardinality-isomorphic
  (type "proposition")
  (alternate-names "uniqueness of finite fields")
  (lookup-keys "finite field" "isomorphism")
  (by claude))

;; (by claude)
(theorem fields-of-prime-power-order-isomorphic
  (type "proposition")
  (alternate-names "uniqueness of the finite field with p^d elements")
  (lookup-keys "finite field" "isomorphism")
  (by claude))

;; (by claude)
(theorem finite-field-extension-card
  (type "proposition")
  (alternate-names "the order of a finite extension is a power of the order of the base field")
  (lookup-keys "finite field" "field extension" "cardinality")
  (by claude))

;; (by claude)
(theorem subfield-of-prime-power-order-unique
  (type "proposition")
  (alternate-names "subfields of a finite field")
  (lookup-keys "finite field" "subfield")
  (by claude))

;; (by claude)
(theorem automorphism-group-of-finite-field-cyclic
  (type "proposition")
  (alternate-names "the Frobenius automorphism generates the automorphism group")
  (lookup-keys "finite field" "automorphism group" "Frobenius")
  (by claude))

;; (by claude)
(theorem galois-group-over-subfield-cyclic
  (type "proposition")
  (alternate-names "Galois group of an extension of finite fields")
  (lookup-keys "finite field" "Galois group")
  (by claude))

;; (by claude)
(theorem galois-group-generator-from-automorphism-generator
  (type "proposition")
  (alternate-names "generator of the Galois group of an extension of finite fields")
  (lookup-keys "finite field" "Galois group" "generator")
  (by claude))

;; (by claude)
(theorem fixed-field-of-galois-group
  (type "proposition")
  (alternate-names "the fixed field of the Galois group of finite fields")
  (lookup-keys "finite field" "Galois group" "fixed field")
  (by claude))

;; (by claude)
(theorem irreducible-polynomial-is-orbit-polynomial
  (type "proposition")
  (alternate-names "every irreducible polynomial over a finite field is an orbit polynomial")
  (lookup-keys "finite field" "irreducible polynomial" "splitting field")
  (by claude))

;; (by claude)
(theorem orbit-polynomial-is-irreducible
  (type "proposition")
  (alternate-names "the orbit polynomial is irreducible")
  (lookup-keys "finite field" "Galois group" "irreducible polynomial")
  (by claude))

;; (by claude)
(theorem prime-field-x-power-minus-x-is-product-of-irreducibles
  (type "proposition")
  (alternate-names "factorization of x^q - x over the prime field")
  (lookup-keys "finite field" "irreducible polynomial" "factorization")
  (by claude))

;; (by claude)
(theorem irreducible-count-formula
  (type "proposition")
  (alternate-names "number of irreducible polynomials of degree d over a finite field")
  (lookup-keys "finite field" "irreducible polynomial" "counting")
  (by claude))

;; (by claude)
(theorem irreducible-count-prime-degree
  (type "proposition")
  (alternate-names "number of irreducible polynomials of prime degree")
  (lookup-keys "finite field" "irreducible polynomial" "counting")
  (by claude))

;; (by claude)
(theorem primitive-polynomial-criterion
  (type "proposition")
  (alternate-names "criterion for primitive polynomials")
  (lookup-keys "finite field" "primitive polynomial" "root of unity")
  (by claude))

;; (by claude)
(theorem kato-rellich
  (type "theorem")
  (alternate-names "Kato-Rellich theorem" "Operadores 9.27")
  (lookup-keys "self-adjoint" "essentially self-adjoint" "perturbation" "relatively bounded" "unbounded operator")
  (by claude))

;; (by claude)
(theorem graph-closure-transfer
  (type "lemma")
  (lookup-keys "closure of a graph" "essentially self-adjoint" "unbounded operator")
  (by claude))

;; (by claude)
(theorem scale-bounded-operator-relative-bound-zero
  (type "proposition")
  (alternate-names "Operadores 9.28 for a multiplication operator")
  (lookup-keys "relatively bounded" "relative bound" "scale of a multiplication operator" "perturbation")
  (by claude))

;; (by claude)
(theorem schroedinger-operator-self-adjoint
  (type "theorem")
  (alternate-names "Operadores 9.29" "self-adjointness of Schroedinger operators")
  (lookup-keys "self-adjoint" "essentially self-adjoint" "Laplacian" "potential" "Schroedinger operator" "Kato-Rellich")
  (by claude))

;; (by claude)
(theorem neg-laplacian-domain-is-h2
  (type "theorem")
  (lookup-keys "Laplacian" "domain" "Sobolev space")
  (by claude))

;; (by claude)
(theorem sobolev-l2-linf-multiplication
  (type "theorem")
  (alternate-names "Operadores 9.30")
  (lookup-keys "multiplication operator" "Sobolev space" "bounded operator" "L^2 + L^inf")
  (by claude))

;; (by claude)
(theorem coulomb-potential-in-l2-linf
  (type "theorem")
  (alternate-names "Operadores 9.31")
  (lookup-keys "Coulomb potential" "L^2 + L^inf" "Schroedinger operator")
  (by claude))

;; (by claude)
(theorem coulomb-hamiltonian-self-adjoint
  (type "theorem")
  (alternate-names "self-adjointness of the hydrogen Hamiltonian")
  (lookup-keys "Coulomb potential" "self-adjoint" "essentially self-adjoint" "Laplacian" "Kato-Rellich")
  (by claude))

;; (by claude)
(theorem sobolev-loc-domination
  (type "theorem")
  (alternate-names "step of Operadores 8.39")
  (lookup-keys "local Sobolev space" "seminorm" "multiplication by a test function")
  (by claude))

;; (by claude)
(theorem sobolev-loc-separation
  (type "theorem")
  (alternate-names "step of Operadores 8.39")
  (lookup-keys "local Sobolev space" "generalized function" "separating family")
  (by claude))

;; (by claude)
(theorem sobolev-loc-metrizable
  (type "theorem")
  (alternate-names "Operadores 8.39")
  (lookup-keys "local Sobolev space" "metrizable" "seminorm")
  (by claude))

;; (by claude)
(theorem sobolev-loc-frechet
  (type "theorem")
  (alternate-names "H^s_loc is a Frechet space")
  (lookup-keys "local Sobolev space" "Frechet space" "complete" "seminorm")
  (by claude))

;; (by claude)
(theorem seminorm-family-dominating-sequence
  (type "theorem")
  (alternate-names "countably many dominating seminorms define the topology")
  (lookup-keys "seminorm" "metrizable" "Frechet space")
  (by claude))

;; (by claude)
(theorem test-fns-absorbing-sequence
  (type "theorem")
  (alternate-names "cutoff sequence of an open set")
  (lookup-keys "test function" "cutoff" "compact exhaustion")
  (by claude))

;; (by claude)
(theorem sobolev-h-eval-bound
  (type "theorem")
  (alternate-names "duality bound between H^s and H^-s on test functions")
  (lookup-keys "Sobolev space" "generalized function" "duality")
  (by claude))

;; (by claude)
(theorem ck-loc-metrizable
  (type "theorem")
  (alternate-names "Operadores 8.41")
  (lookup-keys "C^p functions" "metrizable" "seminorm" "test function")
  (by claude))

;; (by claude)
(theorem ck-loc-frechet
  (type "theorem")
  (alternate-names "C^p(Omega) is a Frechet space")
  (lookup-keys "C^p functions" "Frechet space" "complete" "seminorm")
  (by claude))

;; (by claude)
(theorem ck-fns-iff-test-products
  (type "theorem")
  (alternate-names "Operadores 8.40" "C^p is a local property")
  (lookup-keys "C^p functions" "test function" "extension by zero")
  (by claude))

;; (by claude)
(theorem cbk-norm-product
  (type "theorem")
  (alternate-names "C^p_b(R^n) is an algebra")
  (lookup-keys "C^p functions" "product" "Leibniz" "norm")
  (by claude))

;; (by claude)
(theorem sobolev-loc-in-ck
  (type "theorem")
  (alternate-names "Operadores 8.42" "local Sobolev embedding")
  (lookup-keys "local Sobolev space" "C^p functions" "embedding" "continuous")
  (by claude))

;; (by claude)
(theorem gen-lambda-ck-injective
  (type "theorem")
  (alternate-names "a continuous function is determined by its generalized function")
  (lookup-keys "generalized function" "continuous function" "uniqueness")
  (by claude))

;; (by claude)
(theorem seminorm-lipschitz-continuous
  (type "theorem")
  (alternate-names "a Lipschitz bound in each seminorm gives continuity")
  (lookup-keys "seminorm" "continuous" "topology")
  (by claude))

;; (by claude)
(theorem test-op-sum-closed
  (type "theorem")
  (alternate-names "induction over finite sums of operators")
  (lookup-keys "test function" "operator" "finite sum")
  (by claude))

;; (by claude)
(theorem sobolev-bounded-lincomb
  (type "theorem")
  (alternate-names "operators of order k form a vector space")
  (lookup-keys "Sobolev space" "order" "operator")
  (by claude))

;; (by claude)
(theorem sobolev-bounded-compose
  (type "theorem")
  (alternate-names "orders add under composition")
  (lookup-keys "Sobolev space" "order" "composition")
  (by claude))

;; (by claude)
(theorem sobolev-bounded-mul
  (type "theorem")
  (alternate-names "multiplication by a smooth bounded function has order 0")
  (lookup-keys "Sobolev space" "order" "multiplication operator")
  (by claude))

;; (by claude)
(theorem sobolev-ops-finsum
  (type "theorem")
  (alternate-names "finite sums of operators of order k")
  (lookup-keys "Sobolev space" "order" "finite sum")
  (by claude))

;; (by claude)
(theorem id-lap-commutator-bounded
  (type "theorem")
  (alternate-names "commutator with I - Delta")
  (lookup-keys "Sobolev space" "commutator" "Laplacian" "order")
  (by claude))

;; (by claude)
(theorem id-lap-sobolev-unitary
  (type "theorem")
  (alternate-names "I - Delta is unitary from H^{t+2} onto H^t")
  (lookup-keys "Sobolev space" "Laplacian" "unitary")
  (by claude))

;; (by claude)
(theorem strictly-elliptic-op-coercive
  (type "theorem")
  (alternate-names "Garding's inequality")
  (lookup-keys "elliptic operator" "coercive" "Sobolev space" "Garding")
  (by claude))

;; (by claude)
(theorem coercive-perturbation
  (type "theorem")
  (alternate-names "perturbation of a coercive operator by a bounded operator into L^2")
  (lookup-keys "coercive" "perturbation" "Sobolev space")
  (by claude))
;; (by claude)
(theorem coercive-op-invertible
  (type "theorem")
  (alternate-names "Lax-Milgram theorem")
  (lookup-keys "Hilbert space" "coercive" "Lax-Milgram" "bounded inverse")
  (by claude))
(theorem strictly-elliptic-op-shift-bijective
  (type "theorem")
  (alternate-names "P + a is bijective from H^s to H^(s-2) for a strictly elliptic P and large a")
  (lookup-keys "elliptic operator" "Sobolev space" "bounded inverse")
  (by claude))
(theorem elliptic-regularity
  (type "theorem")
  (alternate-names "elliptic regularity theorem on R^n")
  (lookup-keys "elliptic operator" "Sobolev space" "regularity")
  (by claude))
;; (by claude)
(theorem second-order-function-commutator
  (type "theorem")
  (alternate-names "the commutator of a second-order operator with a test function has order 1")
  (lookup-keys "commutator" "differential operator" "Sobolev space")
  (by claude))
(theorem elliptic-regularity-cutoff
  (type "lemma")
  (alternate-names "elliptic regularity with cutoff functions")
  (lookup-keys "elliptic operator" "distribution" "cutoff function" "regularity")
  (by claude))
(theorem distribution-cutoff
  (type "theorem")
  (alternate-names "a distribution times a test function is a distribution on R^n")
  (lookup-keys "distribution" "test function" "Sobolev space")
  (by claude))
;; (by claude)
(theorem elliptic-local-regularity
  (type "theorem")
  (alternate-names "local elliptic regularity")
  (lookup-keys "elliptic operator" "regularity" "local Sobolev space" "distribution")
  (by claude))
(theorem elliptic-cutoff-extension
  (type "lemma")
  (alternate-names "extension of an elliptic operator to a strictly elliptic operator on R^n")
  (lookup-keys "elliptic operator" "cutoff function" "extension")
  (by claude))
(theorem elliptic-smooth-regularity
  (type "theorem")
  (alternate-names "distribution solutions of elliptic equations with smooth data are smooth")
  (lookup-keys "elliptic operator" "regularity" "smooth function" "Weyl lemma")
  (by claude))
;; (by claude)
(theorem second-order-op-on-formal-adjoint-exists
  (type "theorem")
  (alternate-names "a second-order operator on an open set has a formal adjoint")
  (lookup-keys "formal adjoint" "differential operator" "open set" "test function")
  (by claude))
(theorem elliptic-on-formal-adjoint-exists
  (type "theorem")
  (alternate-names "an elliptic operator on an open set has a formal adjoint")
  (lookup-keys "formal adjoint" "elliptic operator" "open set")
  (by claude))
(theorem elliptic-local-regularity-adjoint-exists
  (type "theorem")
  (alternate-names "local elliptic regularity, with the formal adjoint shown to exist")
  (lookup-keys "elliptic operator" "regularity" "local Sobolev space" "distribution" "formal adjoint")
  (by claude))
(theorem elliptic-cutoff-extension-adjoint-exists
  (type "lemma")
  (alternate-names "extension of an elliptic operator to a strictly elliptic operator on R^n, with the formal adjoints shown to exist")
  (lookup-keys "elliptic operator" "cutoff function" "extension" "formal adjoint")
  (by claude))
(theorem neg-laplacian-on-elliptic
  (type "proposition")
  (alternate-names "the Laplacian is elliptic on an open set")
  (lookup-keys "Laplacian" "elliptic operator" "open set")
  (by claude))
(theorem weyl-lemma
  (type "theorem")
  (alternate-names "Weyl's lemma" "harmonic distributions are smooth")
  (lookup-keys "Weyl's lemma" "Laplacian" "harmonic" "distribution" "regularity")
  (by claude))
(theorem weyl-lemma-adjoint-exists
  (type "theorem")
  (alternate-names "Weyl's lemma, with the formal adjoint shown to exist")
  (lookup-keys "Weyl's lemma" "Laplacian" "harmonic" "distribution" "formal adjoint")
  (by claude))
(theorem l2-omega-gen-lambda-distribution
  (type "proposition")
  (alternate-names "square-integrable functions are distributions")
  (lookup-keys "distribution" "L^2" "open set")
  (by claude))
(theorem self-adjoint-extension-symmetric
  (type "proposition")
  (alternate-names "an operator with a self-adjoint extension is its own formal adjoint")
  (lookup-keys "self-adjoint extension" "formal adjoint" "symmetric operator")
  (by claude))
(theorem self-adjoint-extension-smooth-regularity
  (type "corollary")
  (alternate-names "elliptic regularity for a self-adjoint extension")
  (lookup-keys "self-adjoint extension" "elliptic operator" "regularity" "smooth")
  (by claude))
(theorem self-adjoint-extension-weyl-lemma
  (type "corollary")
  (alternate-names "Weyl's lemma for a self-adjoint extension of the Laplacian")
  (lookup-keys "Weyl's lemma" "Laplacian" "self-adjoint extension" "smooth")
  (by claude))
(theorem heat-solution-exists
  (type "proposition")
  (alternate-names "existence for the heat equation of a positive self-adjoint operator")
  (lookup-keys "heat equation" "self-adjoint operator" "positive operator" "Borel functional calculus")
  (by claude))
(theorem heat-solution-unique
  (type "proposition")
  (alternate-names "uniqueness for the heat equation of a positive self-adjoint operator")
  (lookup-keys "heat equation" "uniqueness" "energy" "positive operator")
  (by claude))
(theorem heat-exp-value
  (type "proposition")
  (alternate-names "exp(-tA) u0 is the value at t of every solution of the heat equation")
  (lookup-keys "heat equation" "heat semigroup" "exp(-tA)")
  (by claude))
(theorem heat-smooth-powers
  (type "proposition")
  (alternate-names "the solution of the heat equation lies in dom A^k for t > 0, smoothly")
  (lookup-keys "heat equation" "smoothing" "domain of powers" "C-infinity")
  (by claude))
(theorem heat-smooth-representative
  (type "proposition")
  (alternate-names "the heat flow of an elliptic operator has smooth representatives for t > 0")
  (lookup-keys "heat equation" "elliptic regularity" "smoothing" "self-adjoint extension")
  (by claude))
(theorem self-adjoint-extension-chain-smooth
  (type "lemma")
  (alternate-names "a chain of a positive self-adjoint extension of an elliptic operator is smooth")
  (lookup-keys "elliptic regularity" "self-adjoint extension" "Sobolev space")
  (by claude))
(theorem l2-omega-local-closed-graph-bound
  (type "lemma")
  (alternate-names "local Sobolev bound by the closed graph theorem")
  (lookup-keys "closed graph theorem" "Sobolev space" "local estimate")
  (by claude))
(theorem heat-exp-local-ck-bound-rep
  (type "proposition")
  (alternate-names "local C^m estimate for the heat flow of an elliptic operator")
  (lookup-keys "heat equation" "local estimate" "Sobolev embedding" "closed graph theorem")
  (by claude))
(theorem heat-solution-joint-smooth
  (type "corollary")
  (alternate-names "the heat flow of an elliptic operator is jointly smooth in (x, t) and solves d_t w = -P_x w")
  (lookup-keys "heat equation" "joint smoothness" "elliptic regularity" "self-adjoint extension")
  (by claude))
(theorem heat-family-pde
  (type "lemma")
  (alternate-names "the smooth representative of A u is P applied to the smooth representative of u")
  (lookup-keys "heat equation" "self-adjoint extension" "second-order operator" "distribution")
  (by claude))
(theorem second-order-transpose-smooth
  (type "proposition")
  (alternate-names "the transpose of the formal adjoint acts on a smooth function by the operator's coefficient form")
  (lookup-keys "second-order operator" "formal adjoint" "distribution" "integration by parts")
  (by claude))
(theorem partial-d-nbhd-local
  (type "lemma")
  (alternate-names "partial derivatives are local")
  (lookup-keys "partial derivative" "locality" "open set")
  (by claude))
(theorem smooth-of-local
  (type "lemma")
  (alternate-names "a function that is locally smooth is smooth")
  (lookup-keys "smooth function" "locality" "open set")
  (by claude))
