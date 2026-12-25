;;; libraries.sexp -- THE LIBRARIES of the VNB tree (the user, notes-61, 2026-10-06).
;;;
;;; A library is a declared set of theorem-library/ and structure-library/ files
;;; with declared IMPORTS.  Read at load by libraries.scm; the gate `library-gate!'
;;; (run-load-end!) checks that a theorem cites, and a statement uses the
;;; vocabulary of, only its own library and the import closure.  The book
;;; reference/library-book.tex (library-book.scm) has one part per library, in
;;; the order below, which must be a topological order of the imports.
;;; Every theorem-library/ and structure-library/ file of load.scm's *vnb-files*
;;; must appear in exactly one `files' list or in `exempt'.  File names are the
;;; load-list names (no .scm).  Edit by hand; keep a file under the library its
;;; MATHEMATICS belongs to and let the gate report the lemma that should move.

(library core
  (title "Foundations")
  (about "Logic and sets; the number systems NN, ZZ, QQ, RR and CC with their arithmetic and order; tuples and lists; functions, bijections and intervals; finite sums; cardinality and ordinals; choice (Zermelo, Zorn); the combinatorial lemmas. Every other book stands on this one.")
  (imports)
  (files
    "theorem-library/nn-add-succ-by-order"   ; FACTS-107 2026-12-16
    "theorem-library/makeset-cons"   ; FACTS-107 2026-12-16
    "theorem-library/rr-cases-exist"   ; FACTS-107 2026-12-16
    "theorem-library/set-class-laws"   ; FACTS-107 2026-12-16
    "theorem-library/singleton-membership"   ; wave 2026-10-26/27: moved lemmas
    "theorem-library/card-cartesian-nn"   ; wave 2026-10-26/27: moved lemmas
    "theorem-library/rr-mul-le-cancel"   ; wave 2026-10-26/27: moved lemmas
    "theorem-library/rr-zero-mul"   ; wave 2026-10-26/27: moved lemmas
    "theorem-library/singleton-is-set"   ; wave 2026-10-26/27: moved lemmas
    "theorem-library/cartesian-nth"   ; wave 2026-10-26/27: moved lemmas
    "theorem-library/nn-cancel"
    "number-systems"           ; the arithmetic base (root file): the primitive shelf of NN, ZZ, QQ, RR, CC
    "structure-library/references"
    "structure-library/operation-properties"
    "theorem-library/axioms"
    "structure-library/set-basics"
    "structure-library/set-vocabulary"
    "structure-library/intersection-of"
    "structure-library/compose"
    "structure-library/id-fun"
    "structure-library/linear-arith"
    "structure-library/ineq-oracle"
    "structure-library/sos-arith"
    "structure-library/sos-oracle"
    "structure-library/nn-arith"
    "structure-library/list-recursion"
    "structure-library/sqn"
    "theorem-library/sqn-laws"    ; 2026-11-13
    "structure-library/zz-arith"
    "structure-library/order-predicates"
    "structure-library/nn-minus"
    "structure-library/order-lemmas"
    "structure-library/scalar-inequalities"
    "structure-library/real-powers"
    "structure-library/qq-fractions"
    "structure-library/complex"
    "structure-library/ordinals"
    "structure-library/reduce"
    "structure-library/bijection"
    "structure-library/cardinality"
    "structure-library/injection"
    "structure-library/compose-typing"
    "structure-library/inf-subsets"
    "theorem-library/dc-on-nn"
    "theorem-library/pigeonhole"
    "theorem-library/diagonalization-lemmas"
    "structure-library/finsum"
    "theorem-library/sum-ag-permutation-invariance"
    "theorem-library/finsum-fubini"
    "structure-library/matrix"
    "structure-library/user-additions"
    "structure-library/definitional-reclass"
    "theorem-library/succ-nn-ord"
    "theorem-library/ord-segment-zero-no-members"
    "theorem-library/ord-segment-trans"
    "theorem-library/ord-segment-self"
    "theorem-library/fin-enum-is-bijection"
    "theorem-library/finsum-well-defined"
    "theorem-library/union-empty-left"
    "theorem-library/finsum-empty"
    "theorem-library/finsum-singleton"
    "theorem-library/finsum-comm-monoid"
    "theorem-library/finsum-additive"
    "theorem-library/founder-warrants"
    "theorem-library/ord-well-ordered-proof"
    "theorem-library/equality-basics"
    "theorem-library/rake-compose-typing"
    "theorem-library/co-eq-lt-trans"
    "theorem-library/interval-basics"
    "theorem-library/interval-mem-intro"
    "theorem-library/ord-segment-nn-succ-proof"
    "theorem-library/ord-segment-nn-subset-proof"
    "theorem-library/inf-subsets-is-set"
    "theorem-library/binary-minus-laws"
    "theorem-library/fun-apply-type-proof"
    "theorem-library/image-subset-codomain"
    "theorem-library/rake-dc-on-nn"
    "theorem-library/factorial-exists"
    "structure-library/factorial"
    "theorem-library/factorial-in-nn"
    "theorem-library/compose-apply-proof"
    "theorem-library/id-fun-laws"
    "theorem-library/pair-tuple-sethood"
    "theorem-library/pair-laws"          ; cartesian-nth, cartesian-pair-eq, pair-in-cartesian-parts, node-pair-injective (CLEANUP-1, 2026-10-25)
    "theorem-library/nn-order-ord"
    "theorem-library/nn-not-le-succ-le"
    "theorem-library/nn-order-basics"
    "theorem-library/mat-basics"
    "theorem-library/nn-pos-of-nonzero"
    "theorem-library/interval-membership"
    "theorem-library/nn-not-lt-le-proof"
    "theorem-library/rr-order-basics"
    "theorem-library/co-order-trans-guarded"
    "theorem-library/pos-rr-bridges"
    "theorem-library/rr-abs-basics"
    "theorem-library/rr-max-basics"
    "theorem-library/rr-min-basics"
    "theorem-library/cc-real-imag"
    "theorem-library/rr-recip-order"
    "theorem-library/pos-rr-of-lt"
    "theorem-library/rr-halving"
    "theorem-library/rr-order-bundle"
    "theorem-library/rr-le-all-pos"
    "theorem-library/subset-lemmas"
    "theorem-library/fun-image-set"
    "theorem-library/set-iff-converses"      ; K1SET 2026-11-20: the converses of the two sethood axioms
    "theorem-library/rake-inverse-bij"
    "theorem-library/nn-parity-proof"
    "theorem-library/nn-pred"
    "theorem-library/ord-segment-arith"
    "theorem-library/finite-surgery"
    "theorem-library/pigeonhole-segments"
    "theorem-library/enum-append"
    "theorem-library/union-laws"
    "structure-library/bijection-derived"
    "theorem-library/bijection-identity-proof"
    "theorem-library/card-defined"
    "theorem-library/card-finite"
    "theorem-library/ord-no-injection"
    "theorem-library/zen-step"
    "theorem-library/rake-zermelo"
    "theorem-library/rake-ord-pigeonhole"
    "theorem-library/rake-card-star-laws"
    "theorem-library/card-laws"
    "theorem-library/card-singleton-proof"
    "theorem-library/rake-fin-enum"
    "theorem-library/cantor"
    "theorem-library/schroeder-bernstein"
    "theorem-library/difference-laws"
    "theorem-library/intersection-of-laws"
    "theorem-library/rake-complement-laws"
    "theorem-library/rake-fun-codomain"
    "theorem-library/rake-rr-order-leaves"
    "theorem-library/rr-sup-approx"
    "theorem-library/nn-unbounded-in-rr"
    "theorem-library/nn-recip-succ-small"
    "theorem-library/lambda-slot-apply"
    "theorem-library/nn-mod3-proof"
    "theorem-library/nn-order-via-rr"
    "theorem-library/rake-intervals"
    "theorem-library/zz-order"
    "theorem-library/zz-parity-proof"
    "theorem-library/nn-pos-is-succ"
    "theorem-library/reduce-equations"
    "theorem-library/nn-order-proof"
    "theorem-library/makeset-basics"
    "theorem-library/empty-cardinality"
    "theorem-library/list-laws"   ; FACTS-107 2026-12-16
    "theorem-library/tuples-induction"
    "theorem-library/tuples-in-set"
    "theorem-library/tuple-extensionality"
    "theorem-library/la-z5-card"
    "theorem-library/tuple-tabulation"
    "theorem-library/matof-in-mat"
    "theorem-library/makeset-card-bound"
    "theorem-library/card-subset-nn"
    "theorem-library/card-image-finite"
    "theorem-library/interval-card-in-nn"
    "theorem-library/nn-finite-subset-bounded"
    "theorem-library/card-inequalities"
    "theorem-library/rake-combinatorics2"
    "theorem-library/rake-choose-succ"
    "theorem-library/nn-infinite"
    "theorem-library/fin-subsets"
    "theorem-library/nn-pairing"
    "theorem-library/nn-nested-subset-chain-proof"
    "structure-library/order-zorn"
    "theorem-library/injective-star"
    "theorem-library/zorn-proof"
    "theorem-library/zorn-route-two"
    "theorem-library/nn-least-element"
    "theorem-library/pair-self-cartesian3"   ; pair-self-member, pair-self-eq, cartesian3-set (moved from strand-messages-laws, META-W1 2026-10-16)
    "theorem-library/card-small"   ; Sylvester-Gallai batch 0 (G2, G3), 2026-12-06
    "theorem-library/finite-strict-minimal"   ; moved from strand-space-laws (Sylvester-Gallai batch 0, G4), 2026-12-06
    "theorem-library/interval-widen"
    "theorem-library/rake-finsum-typing-nn"
    "structure-library/rr-ineq"
    "theorem-library/axioms"
  
    "structure-library/rabasics-vocab"   ; wave 2026-10-26/27
    "theorem-library/rabasics-order"   ; wave 2026-10-26/27
    
    "theorem-library/rr-not-lt-ge"   ; wave 2026-11-09/10
    "theorem-library/difference-subset"   ; wave 2026-11-09/10
    "theorem-library/sep-congruence"   ; wave 2026-11-09/10
    "theorem-library/unique-choice"   ; wave 2026-11-09/10
    "theorem-library/union-subset-both"   ; wave 2026-11-09/10
    "theorem-library/th3-sort"   ; wave 2026-11-09/10
    "theorem-library/make-set-one"   ; WIRE-1130 2026-11-30 (copied from meta-core-laws for cg-orth)
    "theorem-library/app-in-set"
    "theorem-library/fun-ext-from-graph"   ; FUN-EXT-THM 2026-12-08
    "theorem-library/first-occurrence"   ; CH10-W3D 2026-12-22: moved from mhb-dimension (md3-first-occurrence)
    ))

(library algebra
  (title "Algebra")
  (about "Semigroups, monoids, groups, rings, integral domains and fields; ideals, Euclidean rings and Bezout; polynomials and monoid algebras; setoids, quotients and ringoids; homomorphisms, categories and views.")
  (imports core)
  (files
    "theorem-library/algebra-projections"   ; FACTS-107 2026-12-16
    "theorem-library/prod-ring-succ"   ; wave 2026-10-26/27: moved lemmas
    "theorem-library/field-one-ne"   ; wave 2026-10-26/27: moved lemmas
    "theorem-library/zz-divides-basics"   ; wave 2026-10-26/27: moved lemmas
    "theorem-library/zz-ring-arith"   ; wave 2026-10-26/27: moved lemmas
    "theorem-library/nn-integral"
    "structure-library/semigroup"
    "structure-library/monoid"
    "structure-library/group"
    "structure-library/abelian-group"
    "structure-library/ring"
    "structure-library/setoid"
    "structure-library/ringoid"
    "structure-library/ring-simplify"
    "structure-library/comm-ring-simplify"
    "structure-library/commutative-ring"
    "structure-library/integral-domain"
    "structure-library/field"
    "structure-library/euclidean-ring"
    "structure-library/ideal"
    "structure-library/views"
    "theorem-library/view-typing-laws"        ; D8 2026-11-15 (D8c: assigned)
    "theorem-library/view-typing-proofs"      ; D8 2026-11-15 (D8c: assigned)
    "structure-library/numeric-instances"
    "structure-library/zz-divisibility"
    "structure-library/monoid-power"
    "structure-library/zz-action"
    "structure-library/ring-power"
    "structure-library/sequences"
    "structure-library/finprod"
    "structure-library/polynomial"
    "structure-library/la-z6-vocab"
    "structure-library/prod-of-sums"
    "structure-library/binomial"
    "theorem-library/poly-membership"
    "theorem-library/ag-view-read-offs"
    "theorem-library/rake-setoid"
    "theorem-library/rake-asm-2"
    "theorem-library/bt-shims"
    "structure-library/subtype-laws"
    "structure-library/is-set-laws"   ; W1I 2026-11-06: the generated is-X-is-set (cross-cutting)
    "theorem-library/finsum-type-proof"
    "theorem-library/finsum-single-support"
    "structure-library/integral-domain-laws"
    "theorem-library/zz-ring-is-ring"
    "theorem-library/zz-integral-domain"
    "theorem-library/nn-add-monoid"
    "theorem-library/cancellation"
    "theorem-library/ring-zero-one-power"
    "theorem-library/comb-kk-laws"
    "theorem-library/zz-division"
    "theorem-library/rake-algebra"
    "theorem-library/rake-algebra2"
    "theorem-library/rake-monoid-laws"
    "theorem-library/rake-zz-act"
    "theorem-library/rake-ringoid-additive"
    "theorem-library/rake-finsum-typing"
    "theorem-library/rake-finsum-welldef"
    "theorem-library/finsum-insert"
    "theorem-library/field-ring-view"
    "theorem-library/hom-laws"
    "theorem-library/hom-kinds"
    "theorem-library/hom-functors"
    "theorem-library/hom-views"
    "theorem-library/qq-field-is-field"
    "theorem-library/rake-finsum-laws"
    "theorem-library/rake-finsum-laws2"
    "theorem-library/rake-finsum-core"
    "theorem-library/rake-finsum-cm-ptwise"
    "theorem-library/rake-finsum-fubini-c"
    "theorem-library/rake-combinatorics"
    "theorem-library/rake-finsum-union"
    "theorem-library/rake-finsum-cm-union"
    "theorem-library/rake-sum-set-defined"
    "theorem-library/rake-prod-set-defined"
    "theorem-library/rake-sum-set-scalar"
    "theorem-library/fin-subset-monoid"
    "theorem-library/rake-algebra3"
    "theorem-library/poly-tail-zero"
    "theorem-library/finsum-fiber"
    "theorem-library/monalg-laws"
    "theorem-library/poly-zero"
    "theorem-library/monalg-is-ring"
    "theorem-library/la-z6-pullback"
    "theorem-library/rake-prod-of-sums"
    "theorem-library/rake-monalg-comm"
    "theorem-library/la-z6-mpoly"
    "structure-library/poly-degree"
    "theorem-library/poly-degree-laws"
    "theorem-library/gauge-is-degree"
    "theorem-library/euclidean-ideal-generator-proof"
    "theorem-library/zz-bezout-proof"
    "theorem-library/euclidean-division-proof"
    "theorem-library/binomial-proof"
    "theorem-library/poly-is-ring-proof"
    "theorem-library/ringoid-setoid-proof"
    "theorem-library/rake-ringoid"
    "theorem-library/rake-ringoid-quotient"
    "structure-library/functoriality"
  
    "structure-library/zz-nt-vocab"   ; wave 2026-10-26/27
    "theorem-library/zz-number-theory"   ; wave 2026-10-26/27
    "structure-library/catools-gal-vocab"   ; wave 2026-10-26/27
    "theorem-library/catools-gal-b1"   ; wave 2026-10-26/27
    "structure-library/gal-ufd-vocab"   ; wave 2026-10-26/27
    "theorem-library/gal-ufd"   ; wave 2026-10-26/27
    "structure-library/gal-poly-vocab"   ; wave 2026-10-26/27
    "theorem-library/gal-poly"   ; wave 2026-10-26/27
    "theorem-library/gal-interp"   ; wave 2026-10-26/27
    "structure-library/gal-gcd-vocab"   ; wave 2026-10-26/27
    "structure-library/gal-char-vocab"   ; wave 2026-10-26/27
    "theorem-library/gal-char"   ; wave 2026-10-26/27
    "theorem-library/tg-group"   ; wave 2026-10-26/27
    "structure-library/cg2-vocab"   ; wave 2026-10-26/27
    "theorem-library/cg2-setprod"   ; wave 2026-10-26/27
    "theorem-library/cg4-gpow"   ; wave 2026-10-26/27
    "theorem-library/zz-primes"   ; wave 2026-10-26/27
    "structure-library/group-cosets-vocab"   ; wave 2026-10-26/27
    "structure-library/group-zpow-vocab"   ; wave 2026-10-26/27
    "theorem-library/group-zpow"   ; wave 2026-10-26/27
    "theorem-library/group-cosets"   ; wave 2026-10-26/27
    "structure-library/qgrp-vocab"   ; INTEG-1210 QGRP
    "theorem-library/qgrp-laws"   ; INTEG-1210 QGRP
    "theorem-library/cyclic-product"   ; wave 2026-10-26/27
    "theorem-library/group-family-product"   ; wave 2026-10-26/27
    
    "theorem-library/finsum-cm-ptwise-laws"   ; wave 2026-11-09/10
    "theorem-library/ccr1109a2-geom"   ; wave 2026-11-09/10
    "theorem-library/ccr4c-finite-char"   ; wave 2026-11-09/10
    ))

(library linear-algebra
  (title "Linear Algebra")
  (about "Modules and vector spaces; matrices, elementary operations, determinants and the Smith normal form; spans, submodules, bases and rank; finite-dimensional spaces.")
  (imports algebra)
  (files
    "theorem-library/module-projections"   ; FACTS-107 2026-12-16
    "structure-library/module"
    "structure-library/finite-dimensional"
    "structure-library/transpose"
    "structure-library/elementary-matrix"
    "structure-library/mat-equiv"
    "structure-library/determinant"
    "structure-library/la-det-vocab"
    "structure-library/la-elem-vocab"
    "structure-library/la-z-vocab"
    "structure-library/la-z2-vocab"
    "structure-library/la-z3-vocab"
    "structure-library/la-z4-vocab"
    "structure-library/la-z5-vocab"
    "structure-library/mod-seq"
    "theorem-library/entry-in-carrier"
    "theorem-library/qq-vs-exemplification"
    "theorem-library/rake-border-entry"
    "theorem-library/rake-border-siblings"
    "theorem-library/mat-typing-bundle"
    "theorem-library/rake-mat-typing"
    "theorem-library/det-equations"
    "theorem-library/rake-det-small"
    "theorem-library/rake-mat-ring-readoffs"
    "theorem-library/matmul-entry-proof"
    "theorem-library/matunit-matact-type"
    "theorem-library/lam-fun-bricks"
    "theorem-library/rake-identmat"
    "theorem-library/rake-generates-coeff"
    "theorem-library/rake-smith-leaves"
    "theorem-library/module-zero-act"
    "theorem-library/triple-entry-proof"
    "theorem-library/matmul-assoc-proof"
    "theorem-library/elem-entry-readoffs"
    "theorem-library/rake-matrix-laws"
    "theorem-library/mat-ring-proof"
    "theorem-library/matunit-shift-proof"
    "theorem-library/elem-actions-proof"
    "theorem-library/elem-inverses-proof"
    "theorem-library/elem-row-actions-proof"
    "theorem-library/det-rows"
    "theorem-library/det-mul"
    "theorem-library/pivot-col-reduce-proof"
    "theorem-library/pivot-row-reduce-proof"
    "theorem-library/mat-equiv-proof"
    "theorem-library/min-degree-entry-proof"
    "theorem-library/smith-proof"
    "theorem-library/class-min-pivot-proof"
    "theorem-library/smith-clear-proof"
    "theorem-library/clear-first-row-proof"
    "theorem-library/clear-first-col-proof"
    "theorem-library/matact-summand-type-le-proof"
    "theorem-library/border-mult-proof"
    "theorem-library/border-assembly-proof"
    "theorem-library/bordered-eq-border-proof"
    "theorem-library/det-alternating-form"
    "theorem-library/det-multiplicative"
    "theorem-library/det-transpose"
    "theorem-library/clear-pivot-cross-proof"
    "theorem-library/smith-diagonalization-proof"
    "theorem-library/smith-staircase-proof"
    "theorem-library/matact-row-linear-proof"
    "theorem-library/span-bricks-proof"
    "theorem-library/span-bricks2-proof"
    "theorem-library/lastcoeff-ideal-proof"
    "theorem-library/spans-submodule-fg-proof"
    "theorem-library/submodule-free"
    "theorem-library/submodule-fg-proof"
    "theorem-library/matact-assoc-proof"
    "theorem-library/mod-basis-proof"
    "theorem-library/inverse-invertible-proof"
    "theorem-library/la-det-adjoint"
    "theorem-library/la-elem-gen"
    "theorem-library/partial-b3-elem"   ; PARTIAL-B3 2026-12-12
    "theorem-library/partial-b3-diag"   ; PARTIAL-B3
    "theorem-library/la-z6-col"
    "theorem-library/module-laws"
    "theorem-library/la-z-sdet"
    "theorem-library/la-z-gcd"
    "theorem-library/la-z-elem"
    "theorem-library/la-z2-action"
    "theorem-library/partial-b3-free"   ; PARTIAL-B3
    "theorem-library/la-z2-norm"
    "theorem-library/la-z2-diag"
    "theorem-library/la-z2-principal"
    "theorem-library/la-z3-smith"
    "theorem-library/la-z3-quotient"
    "theorem-library/la-z3-dsum"
    "theorem-library/la-z3-struct"
    "theorem-library/la-z4-free"
    "theorem-library/la-z4-dsum"
    "theorem-library/la-z4-exist"
    "theorem-library/la-z4-schanuel"
    "theorem-library/la-z4-unique"
    "theorem-library/la-z5-norm"
    "theorem-library/la-z5-zzmod"
    "theorem-library/partial-b7-module"   ; PARTIAL-B7 2026-12-13
    "theorem-library/la-z5-dsumcard"
    "theorem-library/la-z5-card52"
    "theorem-library/spans-transport-proof"
    "theorem-library/rake-asm-b4"
    "theorem-library/partial-b7-chain"   ; PARTIAL-B7 2026-12-13
    "theorem-library/rank-bound-proof"
  
    "theorem-library/gal-smith"   ; wave 2026-10-26/27
    "structure-library/gal-charpoly-vocab"   ; wave 2026-10-26/27
    "theorem-library/gal-charpoly"   ; wave 2026-10-26/27
    "structure-library/gal-op-vocab"   ; wave 2026-10-26/27
    "theorem-library/gal-op"   ; wave 2026-10-26/27
    "structure-library/gal-ch-vocab"   ; wave 2026-10-26/27
    "structure-library/partial-b7-vocab"   ; PARTIAL-B7 2026-12-13
    "theorem-library/gal-op2"   ; wave 2026-10-26/27
    "theorem-library/gal-ch"   ; wave 2026-10-26/27
    "theorem-library/partial-b7-op"   ; PARTIAL-B7 2026-12-13
    
    "structure-library/qag-vocab"   ; wave-2 2026-10-30
    "theorem-library/qag-laws"   ; wave-2 2026-10-30
    "theorem-library/qgrp-bridge"   ; INTEG-1210 QGRP
    
    "theorem-library/ccr-adj-unit"   ; wave 2026-11-09/10
    "structure-library/ring-pow-vocab"   ; wave 2026-11-09/10
    "theorem-library/ring-pow"   ; wave 2026-11-09/10
    "theorem-library/ring-pow-form"   ; wave 2026-11-09/10
    "theorem-library/zz-pow-via-ring-pow"   ; wave 2026-11-09/10
    "theorem-library/poly-eval-mul"   ; wave 2026-11-11
    ))

(library analysis
  (title "Analysis")
  (about "Metric spaces and their topology, completeness, compactness and continuity; normed fields and normed vector spaces; sequences and series of real and complex numbers; the calculus of one real variable on an interval: derivatives, the mean value theorem, Taylor, antiderivatives, regulated functions and the integral; roads and line integrals; Ascoli, Baire, Hahn-Banach, Bernstein.")
  (imports linear-algebra)
  (files
    "theorem-library/analysis-projections"   ; FACTS-107 2026-12-16
    "theorem-library/cvx-alg"   ; wave 2026-10-26/27 (analysis: cites the NVS laws)
    "structure-library/cvx-vocab"   ; wave 2026-10-26/27 (analysis: cites the NVS laws)
    "theorem-library/cc-power-add"   ; wave 2026-10-26/27: moved lemmas
    "theorem-library/nn-power-two-bound"   ; wave 2026-10-26/27: moved lemmas
    "theorem-library/subseq-fun-typing"   ; wave 2026-10-26/27: moved lemmas
    "theorem-library/subset-rr-power"   ; wave 2026-10-26/27: moved lemmas
    "theorem-library/rr-pos-star-order-lemmas"   ; wave 2026-10-26/27: moved lemmas
    "theorem-library/cg4-extreme"   ; wave 2026-10-26/27 (analysis: IS-CONVEX-SUBSET / IS-EXTREME-POINT are analysis vocabulary)
    "theorem-library/cvx-hull"   ; wave 2026-10-26/27 (analysis: IS-CONVEX-SUBSET / IS-EXTREME-POINT are analysis vocabulary)
    "theorem-library/normed-field-ring-view"
    "theorem-library/block-family-combinatorial-proof"
    "structure-library/metric-space"
    "structure-library/metric-topology"
    "structure-library/metric-completeness"
    "structure-library/metric-continuity"
    "structure-library/metric-open-sets"
    "structure-library/metric-connected"
    "structure-library/top-space"
    "structure-library/compactness"
    "structure-library/top-continuity"
    "structure-library/separable"
    "structure-library/normed-field"
    "structure-library/normed-ag"
    "structure-library/normed-field-metric"
    "structure-library/normed-ag-metric"
    "structure-library/normed-vector-space"
    "theorem-library/nvs-normed-ag-typing"    ; D8 2026-11-15 (D8c: assigned)
    "structure-library/nvs-metric"
    "structure-library/linear-functional"
    "structure-library/dual-space"
    "structure-library/metric-subspace"
    "structure-library/product2-vocab"
    "theorem-library/product2-laws"
    "structure-library/diff-on"
    "structure-library/extreme-value"
    "structure-library/derivative"
    "structure-library/cc-coords"
    "structure-library/antiderivative"
    "structure-library/complex-inner-product"
    "structure-library/bounded-metric"
    "structure-library/trunc-metric"
    "structure-library/pseudometric"
    "structure-library/metric-completion"
    "structure-library/extended-reals"
    "structure-library/extended-reals-pos"
    "structure-library/rr-pos-star-monoid"
    "structure-library/nth-deriv"
    "structure-library/block-family-combinatorial"
    "structure-library/subsequence-capture"
    "structure-library/cauchy-subsequence"
    "theorem-library/analysis-inequalities"
    "structure-library/extended-sum"
    "structure-library/extended-arith"
    "structure-library/summability"
    "structure-library/power-series"
    "theorem-library/series-order-lemmas"
    "theorem-library/summable-cauchy"
    "structure-library/product-metric"
    "structure-library/c-metric-space"
    "structure-library/seq-compact-product"
    "theorem-library/subseq-apply"
    "theorem-library/bdd-metric-carrier"
    "theorem-library/rake-analysis2"
    "theorem-library/rr-star-order-minimal"   ; EXT-ORDER, wired 2026-10-27 (batch 0)
    "theorem-library/rake-infinity-points"
    "theorem-library/rake-rr-pos-star"
    "theorem-library/rake-eplus-defined"
    "theorem-library/rake-etimes-defined"
    "theorem-library/discrete-space"
    "theorem-library/op-typing"
    "theorem-library/rr-is-normed-field"
    "theorem-library/rr-nvs-exemplification"
    "theorem-library/rake-extended-order"
    "theorem-library/rake-esup-defined"
    "theorem-library/rake-rr-pos-star-monoid"
    "theorem-library/rake-esum-defined"
    "theorem-library/rake-esum-finite"
    "theorem-library/ball-cover-lemmas"
    "structure-library/metric-laws"
    "theorem-library/ball-is-open"
    "theorem-library/rake-compact-complete"
    "theorem-library/rake-compact-cluster"
    "theorem-library/rake-balls"
    "theorem-library/metric-connected-laws"
    "theorem-library/metric-subspace-laws"
    "theorem-library/compact-subspace"
    "theorem-library/rake-analysis-typing"
    "theorem-library/rake-cont-preimage"
    "theorem-library/pseudometric-laws"
    "theorem-library/bdd-metric-distance"
    "theorem-library/bdd-metric-basics"
    "theorem-library/rake-subseq-leaves"
    "theorem-library/rake-dc-consumers"
    "theorem-library/rake-compact-iff-seq-compact"
    "theorem-library/rake-seq-compact-tb"
    "theorem-library/rake-lebesgue-number"
    "theorem-library/rake-nn-enum"
    "theorem-library/rake-tb-leaves"
    "theorem-library/rake-tb-leaves-2"
    "theorem-library/diagonalization"
    "theorem-library/cauchy-subseq-proof"
    "theorem-library/rr-ms-dist"
    "theorem-library/rr-metric-space-proof"
    "theorem-library/trunc-metric-proof"
    "theorem-library/rr-complete-proof"
    "theorem-library/metric-limit-unique"
    "theorem-library/seq-limit-core"
    "structure-library/ascoli-arzela-statement"
    "theorem-library/ascoli-analytic-cores"
    "theorem-library/rake-open-sets"
    "theorem-library/ptwise-cauchy-unif"
    "theorem-library/ascoli-assembly"
    "theorem-library/unif-cauchy-limit"
    "theorem-library/ascoli-bridge"
    "structure-library/seminorm-hahn-banach"
    "structure-library/nsq-vocab"    ; B9A 2026-12-15
    "structure-library/baire-category"
    "theorem-library/metric-closure-laws"
    "theorem-library/rake-baire"
    "structure-library/frechet-open-mapping"
    "structure-library/frechet-metric"
    "structure-library/frechet-banach-steinhaus"
    "theorem-library/subseq-convergence-proof"
    "theorem-library/subsqn-basics"
    "theorem-library/subsequence-principle"
    "theorem-library/rake-offbill-combinatorial"
    "theorem-library/rake-baire-2"
    "theorem-library/coord-block-estimate-proof"
    "theorem-library/sqrt2-proof"
    "theorem-library/sqrt3-proof"
    "theorem-library/continuity-basics"
    "theorem-library/neg-continuous"
    "theorem-library/continuity-sum"
    "theorem-library/continuity-product"
    "theorem-library/continuity-transfer"
    "theorem-library/continuity-sub"
    "theorem-library/continuity-scale"
    "theorem-library/continuity-compose"
    "theorem-library/continuity-recip"
    "theorem-library/continuity-algebra"
    "theorem-library/cont-agree-off-pt"
    "theorem-library/continuous-one-sided-sign"
    "theorem-library/differentiation"
    "theorem-library/diff-transfer"
    "theorem-library/deriv-sum-product"
    "theorem-library/chain-rule"
    "theorem-library/inverse-function"
    "theorem-library/higher-derivatives"
    "structure-library/little-o"
    "theorem-library/ccint-basics"
    "theorem-library/ivt-proof"
    "theorem-library/monotone-inverse"
    "theorem-library/sq-continuous"
    "theorem-library/sqrt-defined"
    "theorem-library/cc-magnitude"
    "theorem-library/cc-normed-field"
    "theorem-library/cc-metric-space-proof"
    "theorem-library/complex-inner-product-laws"
    "theorem-library/inner-product-inequalities"
    "theorem-library/rake-ip-normed-ag"
    "theorem-library/monotone-convergence-proof"
    "theorem-library/comparison-test-proof"
    "theorem-library/series-abs-triangle"
    "theorem-library/series-block-abs"
    "theorem-library/series-linearity"
    "theorem-library/bernstein-basis"
    "theorem-library/bernstein-moments"
    "theorem-library/series-cauchy-proof"
    "theorem-library/dominated-convergence"
    "theorem-library/cc-complete-proof"
    "theorem-library/series-abs-converges"
    "theorem-library/mono-le-limit"
    "theorem-library/limit-arithmetic"
    "theorem-library/ell-two"
    "theorem-library/dyadic-weights"
    "theorem-library/rake-inequalities"
    "theorem-library/deriv-power"
    "theorem-library/deriv-polynomial"
    "theorem-library/poly-antiderivative"
    "theorem-library/product-summable"
    "theorem-library/product-is-metric-space"
    "theorem-library/rake-block-tower"
    "theorem-library/rr-null-scale"
    "theorem-library/bdd-metric-convergence"
    "theorem-library/rake-metric-constructions"
    "theorem-library/rake-rr-bounded-ms"
    "theorem-library/rake-compact-equivalences"
    "theorem-library/rake-compact-fip"
    "theorem-library/compact-separable-proof"
    "theorem-library/rake-ascoli"
    "theorem-library/converges-dist-null"
    "theorem-library/sequential-continuity"
    "theorem-library/recip-succ-null"
    "theorem-library/product-convergence"
    "theorem-library/rake-diagonal-subseq"
    "theorem-library/tychonoff-proof"
    "theorem-library/rake-setoid2"
    "theorem-library/rake-completion-ms"
    "theorem-library/rake-completion-complete"
    "theorem-library/product-weights"
    "theorem-library/c-metric-summable"
    "theorem-library/c-metric-is-metric"
    "theorem-library/ccint-creep"
    "theorem-library/ccint-bounded"
    "theorem-library/uniform-continuity-ccint"
    "theorem-library/evt-proof"
    "theorem-library/heine-borel-baby"
    "theorem-library/evt-min-proof"
    "theorem-library/ccint-abs-bounded"
    "theorem-library/bernstein-density"
    "theorem-library/mean-value"
    "theorem-library/mvt-cluster-readoffs"
    "theorem-library/deriv-difference"
    "theorem-library/mvt-aux-guarded"
    "theorem-library/interior-extremum-proof"
    "theorem-library/rolle-proof"
    "theorem-library/mvt-proof"
    "theorem-library/deriv-constant-proof"
    "theorem-library/mvt-bounds-proof"
    "theorem-library/mvt-abs-bound"
    "theorem-library/continuity-local"
    "theorem-library/recip-star"
    "theorem-library/clamp"
    "theorem-library/seq-limit"
    "structure-library/regulated"
    "theorem-library/onesided-limits"
    "theorem-library/recip-succ-small"
    "theorem-library/continuous-is-regulated"
    "theorem-library/cauchy-criterion-left"
    "theorem-library/cauchy-criterion-right"
    "theorem-library/partition-locates-point"
    "theorem-library/uniform-limit-regulated"
    "theorem-library/uniform-limit-local"
    "theorem-library/diff-at-local"
    "theorem-library/generalized-mvt-proof"
    "theorem-library/deriv-monotone-proof"
    "theorem-library/taylor-proof"
    "theorem-library/rake-hb-leaves"
    "theorem-library/rake-dual-norm-spec"
    "theorem-library/nvs-module-view"
    "theorem-library/nvs-act-laws"
    "theorem-library/rake-norm-metrics"
    "theorem-library/nvs-norm-laws"
    "theorem-library/rake-hb-submodules"
    "theorem-library/rake-span-add-one-guarded"
    "theorem-library/rake-hb-leaves-2"
    "theorem-library/rake-hb-gap"
    "theorem-library/rake-hb-extend-construct"
    "theorem-library/rake-line-functional"
    "theorem-library/hahn-banach-proof"
    "theorem-library/noetherian-maximal-proof"
    "theorem-library/hahn-banach-full-proof"
    "structure-library/hahn-banach-sublinear"
    "theorem-library/hahn-banach-sublinear"
    "theorem-library/norm-as-sup-proof"
    "theorem-library/vector-taylor-proof"
    "theorem-library/rake-nf-norm"
    "theorem-library/diff-on-laws"
    "theorem-library/ms-continuity-algebra"
    "structure-library/riesz-markov-model"
    "theorem-library/riesz-markov-model"
    "theorem-library/metric-finite-subcover"
    "structure-library/positive-functional"
    "theorem-library/cont-fns-laws"
    "theorem-library/categories"
    "theorem-library/c-continuous-category"
    "theorem-library/diff-on-laws-2"
    "theorem-library/holomorphic-basics"
    "theorem-library/deriv-on-read-off"
    "theorem-library/holomorphic-basics-2"
    "theorem-library/cc-reciprocal"
    "structure-library/interval-calculus"
    "structure-library/regulated-primitive"
    "theorem-library/interval-calculus-laws"
    "theorem-library/interval-mvt"
    "structure-library/interval-extremum"
    "theorem-library/interval-extremum"
    "structure-library/one-sided-derivative"
    "theorem-library/one-sided-derivative-laws"
    "structure-library/interval-taylor"
    "theorem-library/directional-derivative"
    "theorem-library/nvs-taylor-proof"
    "theorem-library/antiderivative"
    "theorem-library/antiderivative-transfer"
    "theorem-library/antiderivative-lipschitz"
    "theorem-library/witness-family-choice"
    "theorem-library/antiderivative-normalize"
    "theorem-library/antiderivable-uniform-limit"
    "theorem-library/series-antiderivable"
    "theorem-library/c-int"
    "theorem-library/c-int-oriented"
    "theorem-library/bernstein-ccint"
    "theorem-library/rake-bolzano-weierstrass"
    "theorem-library/rake-bolzano-weierstrass-2"
    "theorem-library/rake-ascoli-diagonal"
    "theorem-library/bernstein-antiderivable"
    "theorem-library/antiderivable-affine-subst"
    "theorem-library/continuous-antiderivable"
    "theorem-library/c-int-change-of-variable"
    "theorem-library/log"
    "theorem-library/r-exp"
    "theorem-library/rpow-star"
    "theorem-library/rpow-star-convexity"
    "structure-library/functor-invariance"
    "theorem-library/metric-top-proof"
    "theorem-library/metric-top-functorial-proof"
    "theorem-library/rake-bdd-metric"
    "theorem-library/metrizable-compact-image"
    "theorem-library/metrizable-bounded-proof"
    "theorem-library/geometric-series"
    "theorem-library/limsup-tests"
    "theorem-library/rpow-defined"
    "theorem-library/rake-asm-b1"
    "theorem-library/ps-series-bridges"
    "theorem-library/ratio-test-proof"
    "theorem-library/rake-series"
    "theorem-library/rake-series2"
    "theorem-library/heine-borel-interval"
    "theorem-library/cc-coords-laws"
    "theorem-library/product2-cc"
    "structure-library/path-integral"
    "structure-library/segments-triangles"
    "structure-library/road-juxtaposition"
    "theorem-library/regulated-primitive-laws"
    "theorem-library/regulated-step-approx"
    "theorem-library/has-deriv-at-more"
    "theorem-library/has-deriv-at-chain"
    "theorem-library/interval-taylor"
    "theorem-library/zero-deriv-off-countable"
    "theorem-library/pw-antiderivative-laws"
    "theorem-library/cc-int-laws"
    "theorem-library/road-laws"
    "theorem-library/pw-int-laws-2"
    "theorem-library/taylor-cluster"
    "theorem-library/frechet-metric"
    "theorem-library/frechet-open-mapping-proof"
    "theorem-library/frechet-banach-steinhaus"
    "theorem-library/rake-asm-1"
    "theorem-library/rake-asm-b2"
    "theorem-library/rake-asm-b5"
    "theorem-library/primitive-glue"
    "theorem-library/pw-int-laws-3"
    "theorem-library/primitive-uniform-limit"
    "structure-library/rn-vocab"
    "theorem-library/calc2-rn-basics"
    "theorem-library/calc2-rn-norm"
    "theorem-library/calc2-rn-nvs"
    "theorem-library/calc2-segment"
    "theorem-library/calc2-dirderiv"
    "theorem-library/calc2-prop229"
    "theorem-library/calc2-prop228"
    "structure-library/hilbert-space"
    "theorem-library/hilbert-projection"
    "structure-library/sip-vocab"
    "theorem-library/sip-a"
    "structure-library/sip-complex-vocab"
    "theorem-library/sip-b"
    "theorem-library/partial-b2a-fa112"   ; PARTIAL-B2a
    "structure-library/sip-hilbert-vocab"
    "theorem-library/partial-b2a-fi111"   ; PARTIAL-B2a
    "theorem-library/sip-d1"
    "theorem-library/rake-asm-b3"
    "theorem-library/series-domination"
    "theorem-library/regulated-has-primitive"
    "theorem-library/road-laws-2"
    "theorem-library/compact-image"
    "structure-library/calc3-vocab"
    "theorem-library/calc3-closed"
    "theorem-library/calc3-compact-closed"
    "theorem-library/calc3-uniform"
    "theorem-library/calc3-extension"
    "theorem-library/fb-calc-product"    ; FB wave 2026-12-01
    "theorem-library/fb-calc-ascoli"    ; FB wave 2026-12-01
    "theorem-library/fb-calc-mvt"    ; FB wave 2026-12-01
    "theorem-library/pw-int-order"
  
    "structure-library/extended-reals-updown"   ; wave 2026-10-26/27
    "theorem-library/extinf-points"   ; wave 2026-10-26/27
    "theorem-library/rr-star-order-thms"   ; wave 2026-10-26/27
    "theorem-library/extinf-semigroups"   ; wave 2026-10-26/27
    "theorem-library/rabasics-trunc"   ; wave 2026-10-26/27
    "theorem-library/rabasics-open"   ; wave 2026-10-26/27
    "theorem-library/rabasics-closed"   ; wave 2026-10-26/27
    "theorem-library/ms-compose-continuous"   ; wave 2026-10-26/27
    "theorem-library/rabasics-monotone"   ; wave 2026-10-26/27
    "theorem-library/rabasics-extline"   ; wave 2026-10-26/27
    "theorem-library/rabasics-extline2"   ; wave 2026-10-26/27
    "theorem-library/extinf-iso"   ; wave 2026-10-26/27
    "theorem-library/extorder-iso"   ; wave 2026-10-26/27
    "structure-library/rb2-vocab"   ; wave 2026-10-26/27
    "theorem-library/rb2-dir"   ; wave 2026-10-26/27
    "structure-library/ca51-vocab"   ; wave 2026-10-26/27
    "theorem-library/ca51-compact-laws"   ; wave 2026-10-26/27
    "theorem-library/ca51-exhaustion"   ; wave 2026-10-26/27
    "theorem-library/qq-countable"   ; wave 2026-10-26/27
    "structure-library/mb12-vocab"   ; wave 2026-10-26/27
    "theorem-library/mb12-snow"   ; wave 2026-10-26/27
    "theorem-library/mb12-seq"   ; wave 2026-10-26/27
    "theorem-library/mb12-ultra"   ; wave 2026-10-26/27
    "structure-library/isom-vocab"   ; wave 2026-10-26/27
    "theorem-library/isom-uc"   ; wave 2026-10-26/27
    "theorem-library/isom-equicont"   ; wave 2026-10-26/27
    "theorem-library/isom-supdist"   ; wave 2026-10-26/27
    "theorem-library/isom-dense"   ; wave 2026-10-26/27
    "theorem-library/isom-group"   ; wave 2026-10-26/27
    "structure-library/ascoli-full-vocab"   ; 2026-12-01 ASCOLI-FULL
    "theorem-library/ascoli-full"   ; 2026-12-01 ASCOLI-FULL
    "structure-library/isom2-vocab"   ; wave 2026-10-26/27
    "structure-library/isom2-rrvs-vocab"   ; wave 2026-10-26/27
    "theorem-library/isom2-group"   ; wave 2026-10-26/27
    "theorem-library/mg-struct"   ; wave 2026-10-26/27
    "theorem-library/isom2-dense"   ; wave 2026-10-26/27
    "theorem-library/isom2-rrfield"   ; wave 2026-10-26/27
    "theorem-library/isom2-rrvs"   ; wave 2026-10-26/27
    "theorem-library/mb12b-finsum"   ; wave 2026-10-26/27
    "theorem-library/mb12b-dim"   ; wave 2026-10-26/27
    "theorem-library/dual-space-readoffs"   ; wave 2026-10-26/27
    "theorem-library/dual-nvs"   ; wave 2026-10-26/27
    "structure-library/bidual"   ; wave 2026-10-26/27
    "theorem-library/tvs-bidual"   ; wave 2026-10-26/27
    "theorem-library/norm-attained-general"   ; wave 2026-10-26/27
    "structure-library/minkowski-functional"   ; wave 2026-10-26/27
    "theorem-library/tvs-minkowski"   ; wave 2026-10-26/27
    "structure-library/seminorm-extension"   ; wave 2026-10-26/27
    "theorem-library/tvs-seminorm-extension"   ; wave 2026-10-26/27
    "structure-library/tvs-vocab"   ; wave 2026-10-26/27
    "theorem-library/tvs-seminorm-top"   ; wave 2026-10-26/27
    "theorem-library/tvs-seminorm-tvs"   ; wave 2026-10-26/27
    "theorem-library/tvs-rn"   ; wave 2026-10-26/27
    "theorem-library/tvs-continuity"   ; wave 2026-10-26/27
    "theorem-library/tvs-functional"   ; wave 2026-10-26/27
    "theorem-library/tvs-extremal"   ; wave 2026-10-26/27
    "theorem-library/tvs-hyperplane"   ; wave 2026-10-26/27
    "structure-library/convex-functional"   ; wave 2026-10-26/27
    "theorem-library/tvs-hahn-banach-convex"   ; wave 2026-10-26/27
    "structure-library/top-closed"   ; wave 2026-10-26/27
    "theorem-library/tvs-kernel-closed"   ; wave 2026-10-26/27
    "structure-library/line-coefficient"   ; wave 2026-10-26/27
    "theorem-library/tvs-geometric-hb"   ; wave 2026-10-26/27
    "structure-library/tvs-product-line"   ; wave 2026-10-26/27
    "theorem-library/tvs-product-line"   ; wave 2026-10-26/27
    "structure-library/nets"   ; wave 2026-10-26/27
    "theorem-library/nets"   ; wave 2026-10-26/27
    "structure-library/top-product"   ; wave 2026-10-26/27
    "theorem-library/top-product"   ; wave 2026-10-26/27
    "structure-library/weak-star"   ; wave 2026-10-26/27
    "theorem-library/tvs-alaoglu"   ; wave 2026-10-26/27
    "structure-library/weak-star-separable"   ; wave 2026-10-26/27
    "theorem-library/tvs-alaoglu-separable"   ; wave 2026-10-26/27
    "structure-library/tb11-vocab"   ; wave 2026-10-26/27
    "theorem-library/tb11-a5"   ; wave 2026-10-26/27
    "structure-library/tg-vocab"   ; wave 2026-10-26/27
    "theorem-library/tg-struct"   ; wave 2026-10-26/27
    "theorem-library/top-groups"   ; wave 2026-10-26/27
    "structure-library/cg1-vocab"   ; wave 2026-10-26/27
    "theorem-library/cg1-basic"   ; wave 2026-10-26/27
    "theorem-library/cg1-conn"   ; wave 2026-10-26/27
    "theorem-library/cg1-group"   ; wave 2026-10-26/27
    "theorem-library/cg2-top"   ; wave 2026-10-26/27
    "theorem-library/cg2-compact"   ; wave 2026-10-26/27
    "theorem-library/cvx-tb"   ; wave 2026-10-26/27
    "structure-library/cg4-vocab"   ; wave 2026-10-26/27
    "theorem-library/cg4-cosets"   ; wave 2026-10-26/27
    "theorem-library/cg4-opg"   ; wave 2026-10-26/27
    "theorem-library/cg4-seg"   ; wave 2026-10-26/27
    "theorem-library/cg4-rep"   ; wave 2026-10-26/27
    "theorem-library/cg4-hom"   ; wave 2026-10-26/27
    "theorem-library/cg4-ext"   ; wave 2026-10-26/27
    "theorem-library/integ-1213-segment"   ; INTEG-1213
    "theorem-library/cg4-local"   ; wave 2026-10-26/27
    "theorem-library/catools-evt"   ; wave 2026-10-26/27
    "theorem-library/product2-compact"   ; wave 2026-10-26/27
    "theorem-library/inclusion-exclusion"   ; wave 2026-10-26/27
    "theorem-library/euler-phi-product"   ; wave 2026-10-26/27
    "theorem-library/phi-growth"   ; wave 2026-10-26/27
    "theorem-library/group-orders"   ; wave 2026-10-26/27
    "theorem-library/partial-b3-galois"   ; PARTIAL-B3
    "structure-library/finite-fields-vocab"    ; B47 2026-12-15: roots of unity, multiplicative groups in a field
    "theorem-library/finite-field-units"    ; B47 2026-12-15: finite-fields ch. 2 section 1, 2.10
    "structure-library/splitting-field-vocab"    ; B47b 2026-12-15: POLY-MAP, SPLITS-OVER, SUBFIELD-RING
    "theorem-library/splitting-fields"    ; B47b 2026-12-15: finite-fields 2.23, 2.11
    "structure-library/galois-group-vocab"    ; B47c 2026-12-15: GALOIS-AUTS, GALOIS-GROUP, RING-AUT-GROUP
    "theorem-library/finite-field-extensions"    ; B47c 2026-12-15: finite-fields 2.11, 2.13, 2.16 to 2.24
    "structure-library/finite-field-polynomials-vocab"    ; B47d 2026-12-15: GALOIS-ORBIT, ORBIT-POLYNOMIAL, IRREDUCIBLE-POLYS, IRREDUCIBLE-COUNT, POLY-MOD, IS-PRIMITIVE-POLYNOMIAL
    "theorem-library/finite-field-polynomials"    ; B47d 2026-12-15: finite-fields 2.26, 2.28, 2.29, 2.31, 2.33
    "structure-library/ccr1-vocab"   ; wave 2026-10-26/27
    "theorem-library/ccr1-ultrametric"   ; wave 2026-10-26/27
    "structure-library/ccr2-vocab"   ; wave 2026-10-26/27
    "structure-library/ccr3-vocab"   ; wave 2026-10-26/27
    "theorem-library/ccr2-nv"   ; wave 2026-10-26/27
    "theorem-library/nsq"    ; B9A 2026-12-15
    
    "theorem-library/regulated-on-glue"   ; wave-2 2026-10-30
    "theorem-library/rps-lt-le-trans"   ; wave-2 2026-10-30
    "theorem-library/rr-lt-pos-inf"   ; wave-2 2026-10-30
    "theorem-library/cc-exhaust-radius-decrease"   ; wave-2 2026-10-30
    "theorem-library/sip-quotient-complete"   ; wave-2 2026-10-30
    "theorem-library/calint-regulated-step"   ; wave-2 2026-10-30
    "structure-library/calint-vocab"   ; wave-2 2026-10-30
    "theorem-library/calint-deriv-limit"   ; wave-2 2026-10-30
    "theorem-library/real-riesz"   ; wave-2 2026-10-30
    "structure-library/nvlocal-vocab"   ; wave-2 2026-10-30
    
    "theorem-library/cc-magnitude-zero"   ; wave 2026-11-09/10
    "theorem-library/ba-metric-lemmas"   ; wave 2026-11-09/10
    "theorem-library/fekete"   ; wave 2026-11-09/10
    "theorem-library/cc-norming-functional"   ; wave 2026-11-09/10
    "theorem-library/cc-product"   ; wave 2026-11-09/10
    "theorem-library/complete-criterion"   ; wave 2026-11-09/10
    "theorem-library/cc-top-continuity"   ; wave 2026-11-09/10
    "theorem-library/top-power-compact"   ; wave 2026-11-09/10
    "theorem-library/ba1i-dominated"   ; wave 2026-11-09/10
    "theorem-library/cc-real-part-facts"   ; wave 2026-11-09/10
    "theorem-library/cc-magnitude-sq"   ; wave 2026-11-09/10
    "theorem-library/cc-im-i-mul"   ; wave 2026-11-09/10
    "theorem-library/cc-real-bound"   ; wave 2026-11-09/10
    "theorem-library/cc-magnitude-i"   ; wave 2026-11-09/10
    "theorem-library/rr-square-facts"   ; wave 2026-11-09/10
    "theorem-library/limit-frequent"   ; wave 2026-11-09/10
    "structure-library/basw-vocab"   ; wave 2026-11-09/10
    "structure-library/km-vocab"   ; wave 2026-11-09/10
    "theorem-library/krein-milman"   ; wave 2026-11-09/10
    "theorem-library/tvs-seminorm-continuous"    ; FB wave 2026-12-01
    "structure-library/hilbert-onb-vocab"   ; wave 2026-11-09/10
    "theorem-library/hilbert-onb"   ; wave 2026-11-09/10
    "theorem-library/abs-summable-cn"   ; wave 2026-11-09/10
    "structure-library/l2-families-vocab"   ; wave 2026-11-09/10
    "theorem-library/l2-families"   ; wave 2026-11-09/10
    "theorem-library/rps-finsum-mono-set"   ; wave 2026-11-09/10
    "theorem-library/complete-transfer"   ; wave 2026-11-09/10
    "theorem-library/rps-finsum-le-ptwise"   ; wave 2026-11-09/10
    "theorem-library/etimes-real-in"   ; wave 2026-11-09/10
    "theorem-library/countable-products"   ; wave 2026-11-09/10
    "theorem-library/countable-fin-subsets"   ; wave 2026-11-09/10
    "theorem-library/tvs-single-bound"   ; wave 2026-11-09/10
    "theorem-library/basw3-nag"   ; wave 2026-11-09/10
    "structure-library/cnvs-vocab"   ; wave 2026-11-09/10
    "theorem-library/cnvs-a"   ; wave 2026-11-09/10
    "theorem-library/cnvs-view-typing"   ; D8c 2026-11-16: the CNVS view flush point
    "theorem-library/cnvs-b"   ; wave 2026-11-09/10
    "theorem-library/cnvs-c"   ; wave 2026-11-09/10
    "structure-library/cnvs-comp-vocab"   ; wave 2026-11-09/10
    "theorem-library/cnvs-d"   ; wave 2026-11-09/10
    "structure-library/nvs-ops-vocab"   ; PARTIAL-B5 2026-12-13
    "theorem-library/partial-b5a-continuity"   ; PARTIAL-B5
    "theorem-library/partial-b5b-opnorm"   ; PARTIAL-B5
    "theorem-library/partial-b5c-bounded-maps"   ; PARTIAL-B5
    "theorem-library/partial-b5d-banach-theorems"   ; PARTIAL-B5
    "theorem-library/partial-b5e-dense-extension"   ; PARTIAL-B5
    "theorem-library/partial-b2a-fa154"   ; PARTIAL-B2a
    "theorem-library/cnvs-comp"   ; wave 2026-11-09/10
    "theorem-library/ccr1109a2-metric"   ; wave 2026-11-09/10
    "structure-library/ccr1109a2-vocab"   ; wave 2026-11-09/10
    "theorem-library/ccr1109a2-nv"   ; wave 2026-11-09/10
    "structure-library/ccr1109a3-laurent-vocab"   ; wave 2026-11-09/10
    "theorem-library/ccr1109a2-laurent"   ; wave 2026-11-09/10
    "theorem-library/ccr1109a3-laurent-ring"   ; wave 2026-11-09/10
    "theorem-library/ccr1109a3-laurent-val"   ; wave 2026-11-09/10
    "theorem-library/ccr1109a3-laurent-field"   ; wave 2026-11-09/10
    "structure-library/ccr1109a4-laurent-lim-vocab"   ; wave 2026-11-09/10
    "structure-library/ccr1109a5-vocab"   ; wave 2026-11-09/10
    "structure-library/ccr-ch3-vocab"   ; wave 2026-11-09/10
    "theorem-library/ccr-ch3-ops"   ; wave 2026-11-09/10
    "structure-library/ccr-ch3b-vocab"   ; wave 2026-11-09/10
    "theorem-library/ccr-ch3b-alg"   ; wave 2026-11-09/10
    "theorem-library/ccr-ch3b-an"   ; wave 2026-11-09/10
    "structure-library/ccr-ch3c-vocab"   ; wave 2026-11-09/10
    "theorem-library/ccr-ch3c-det"   ; wave 2026-11-09/10
    "theorem-library/ccr-ch3c-ball"   ; wave 2026-11-09/10
    "theorem-library/rr-nonneg-below-all-zero"   ; wave 2026-11-09/10
    "theorem-library/ccr-ch3c-pb"   ; wave 2026-11-09/10
    "structure-library/ccr4x-ext-vocab"   ; wave 2026-11-09/10
    "theorem-library/ccr4x-ext"   ; wave 2026-11-09/10
    "theorem-library/ccr-ch3c-ext"   ; wave 2026-11-09/10
    "theorem-library/ccr-ch3d-ultra"   ; wave 2026-11-09/10
    "theorem-library/ccr-ch3d-fam"   ; wave 2026-11-09/10
    "theorem-library/ccr-ch3d-ext"   ; wave 2026-11-09/10
    "theorem-library/ccr-ch3e-norms"   ; wave 2026-11-09/10
    "structure-library/ccr4x-vocab"   ; wave 2026-11-09/10
    "theorem-library/ccr4x-eisen"   ; wave 2026-11-09/10
    "theorem-library/ccr4x-zpow"   ; wave 2026-11-09/10
    "theorem-library/ccr4x-series"   ; wave 2026-11-09/10
    "theorem-library/ccr4x-unique"   ; wave 2026-11-09/10
    "structure-library/ccr4b-vocab"   ; wave 2026-11-09/10
    "theorem-library/compact-inter-closed"   ; wave 2026-11-09/10
    "structure-library/ccr4c-subnf-vocab"   ; wave 2026-11-09/10
    "theorem-library/ccr4c-subnf"   ; wave 2026-11-09/10
    "theorem-library/aif-scale-small"   ; wave 2026-11-09/10
    "theorem-library/ccr4d-converge"   ; wave 2026-11-09/10
    "structure-library/ccr4d-ext-vocab"   ; wave 2026-11-09/10
    "theorem-library/ccr4d-ext"   ; wave 2026-11-09/10
    "theorem-library/ccr-kn-norms"   ; wave 2026-11-09/10
    "structure-library/hc-vocab"   ; wave 2026-11-09/10
    "theorem-library/esup-lt-witness"   ; wave 2026-11-09/10
    "theorem-library/haar-fixed-point"   ; wave 2026-11-09/10
    "structure-library/hc2-vocab"   ; wave 2026-11-09/10
    "theorem-library/haar-c2"   ; wave 2026-11-09/10
    "structure-library/hc3-vocab"   ; wave 2026-11-09/10
    "theorem-library/haar-c3"   ; wave 2026-11-09/10
    "theorem-library/tvs-sub-bound"   ; wave 2026-11-11
    "structure-library/m-riesz-vocab"   ; wave 2026-11-17
    "theorem-library/m-riesz"   ; wave 2026-11-17
    "structure-library/ba-binom-vocab"   ; wave 2026-11-25 BA-1125-B
    "theorem-library/kv-h"   ; wave 2026-11-25 BA-1125-B
    "structure-library/ba-sqrt-majorant-vocab"   ; wave 2026-11-25 BA-1125-B
    "structure-library/padded-onb-vocab"   ; WIRE-1130 2026-11-30 CHART
    "theorem-library/kl-mercer-gap"   ; KL wave 2026-12-02 KL-DIAG
    "structure-library/fpt-vocab"   ; FT3 2026-12-07 FT-PART
    "structure-library/fbu-vocab"   ; FT3 2026-12-07 FT-BUMP
    "structure-library/fb2-vocab"   ; FT3 2026-12-07 FT-BUMP2
    "structure-library/fb4-vocab"   ; FT3 2026-12-07 FT-BUMP4
    "theorem-library/fjm-cont"   ; FT3 2026-12-07 FT-JMEAS
    "structure-library/fx3-vocab"   ; FT3 2026-12-07 FT-EX3
    "structure-library/mbk-vocab"   ; INTEG-1210 M67
    "theorem-library/mbk-bridge"   ; INTEG-1210 M67
    "structure-library/mbo-vocab"   ; INTEG-1210 M67
    "theorem-library/mbo-proper"   ; INTEG-1210 M67
    "structure-library/mmj-ultrafilter-vocab"   ; INTEG-1210 M67
    "theorem-library/mmj-ultrafilter"   ; INTEG-1210 M67
    "structure-library/mcb-cc-vocab"   ; INTEG-1210 M67
    "theorem-library/mcb-cc-fns"   ; INTEG-1210 M67
    "theorem-library/onb-reindex"   ; CH10-W3D 2026-12-22: moved from mhb-dimension (md3-onb-reindex)
    "theorem-library/cc-unif-cauchy-limit"   ; E0 2026-12-23 (D-0): moved from sc5-a (cc-unif-cauchy-limit)
    ))

(library complex-analysis
  (title "Complex Analysis")
  (about "Holomorphic functions and power series over CC; the exponential and the logarithm; line integrals, Goursat and the Cauchy integral formula; winding numbers; Cauchy's estimates, Liouville and the fundamental theorem of algebra; Morera; the Gamma function.")
  (imports analysis)
  (files
    "theorem-library/cc-series"
    "theorem-library/cc-diff-laws-2"
    "structure-library/cc-power-series"
    "theorem-library/cc-power-series-laws"
    "theorem-library/cc-power-series-deriv"
    "theorem-library/cps-taylor-coefficients"
    "theorem-library/nth-deriv-laws"
    "theorem-library/line-int-fundamental"
    "theorem-library/goursat-bricks"
    "theorem-library/regulated-algebra"
    "theorem-library/cc-int-estimate"
    "theorem-library/line-int-laws"
    "theorem-library/line-int-reparam"
    "theorem-library/goursat"
    "theorem-library/goursat-exceptional"
    "theorem-library/road-juxtaposition-laws"
    "structure-library/cc-elementary"
    "theorem-library/cc-exp"
    "theorem-library/partial-b2a-ca112"   ; PARTIAL-B2a
    "structure-library/analytic-log"
    "theorem-library/cc-exp-kernel"
    "theorem-library/cc-exp-surjective"
    "theorem-library/analytic-log-laws"
    "theorem-library/cc-log-holomorphic"
    "structure-library/winding-number"
    "theorem-library/winding-number-laws"
    "theorem-library/analytic-from-integral"
    "theorem-library/cauchy-integral-formula"
    "theorem-library/cauchy-estimates"
    "structure-library/ca1-vocab"
    "theorem-library/ca1-matrix-rep"
    "theorem-library/ca1-alg-closed"
    "theorem-library/winding-number-integer"
    "theorem-library/winding-number-components"
    "theorem-library/cauchy-centre-mean-value"
    "theorem-library/morera"
    "structure-library/gamma-function"
    "theorem-library/gamma-function"
    "structure-library/ca5-function-spaces"
    "structure-library/ca-ac-vocab"
    "theorem-library/ca5-function-spaces"
    "theorem-library/weierstrass-convergence"
    "theorem-library/analytic-continuation"
    "theorem-library/ca5-frechet"
    "theorem-library/ca5-montel"
    "theorem-library/ca5-series"
    "theorem-library/ca6-hurwitz"
    "structure-library/ca-lft-vocab"
    "theorem-library/ca-lft-plane"
    "theorem-library/ca-lft-compose"
    "theorem-library/ca-lft-topology"
    "theorem-library/ca-lft-cayley"
    "theorem-library/ca-lft-group"
    "theorem-library/ca-lft-matrix"
    "theorem-library/ca-lft-sl2"
    "structure-library/ca-hopf-vocab"
    "theorem-library/ca-hopf-fibration"
    "theorem-library/riesz-conjugate"    ; FB wave 2026-12-01
    "theorem-library/product2-hopf"
  
    "structure-library/poly-fn-vocab"   ; wave 2026-10-26/27
    "theorem-library/poly-fn-laws"   ; wave 2026-10-26/27
    "theorem-library/poly-fn-roots"   ; wave 2026-10-26/27
    "theorem-library/poly-fn-weierstrass"   ; wave 2026-10-26/27
    "theorem-library/poly-fn-holomorphic"   ; wave 2026-10-26/27
    "theorem-library/ca-log-disc"   ; wave 2026-10-26/27
    "theorem-library/ca-connected"   ; wave 2026-10-26/27
    "theorem-library/ca-montel-compact"   ; wave 2026-10-26/27
    "theorem-library/rb2-path"   ; wave 2026-10-26/27
    "theorem-library/ca51-cc"   ; wave 2026-10-26/27
    "structure-library/ch3a-vocab"   ; wave 2026-10-26/27
    "theorem-library/ch3a-maxmod"   ; wave 2026-10-26/27
    "theorem-library/ch3a-estimates"   ; wave 2026-10-26/27
    "theorem-library/ch3a-schwarz"   ; wave 2026-10-26/27
    "theorem-library/ch3a-growth"   ; wave 2026-10-26/27
    "theorem-library/ch3a-factor"   ; wave 2026-10-26/27
    "theorem-library/ch3b-const"   ; wave 2026-10-26/27
    "theorem-library/ch3b-log"   ; wave 2026-10-26/27
    "theorem-library/catools-nthlocal"   ; wave 2026-10-26/27
    "theorem-library/catools-hfrechet"   ; wave 2026-10-26/27
    "theorem-library/compact-margins"   ; wave 2026-10-26/27
    "structure-library/ca-homotopy-vocab"   ; wave 2026-10-26/27
    "theorem-library/good-approx"   ; wave 2026-10-26/27
    "theorem-library/poly-road"   ; wave 2026-10-26/27
    "theorem-library/homotopy"   ; wave 2026-10-26/27
    "theorem-library/sc-primitive"   ; wave 2026-10-26/27
    "theorem-library/sc-log-roots"   ; wave 2026-10-26/27
    "theorem-library/riemann-reduction"   ; wave 2026-10-26/27
    "structure-library/algnum-vocab"   ; wave 2026-10-26/27
    "theorem-library/algnum-countable"   ; wave 2026-10-26/27
    "theorem-library/algebraic-numbers"   ; wave 2026-10-26/27
    "structure-library/ccr4-vocab"   ; wave 2026-10-26/27
    "theorem-library/ccr4-chars"   ; wave 2026-10-26/27
    "structure-library/padic-vocab"   ; wave 2026-10-26/27
    "theorem-library/padic-laws"   ; wave 2026-10-26/27
    
    "structure-library/ca-angle-vocab"   ; wave-2 2026-10-30
    "structure-library/ca-line-vocab"   ; wave-2 2026-10-30
    "theorem-library/removable-singularities"   ; wave-2 2026-10-30
    "theorem-library/power-series-coef-bound"   ; wave-2 2026-10-30
    "theorem-library/principal-part"   ; wave-2 2026-10-30
    "theorem-library/triangle-orientation"   ; wave-2 2026-10-30
    "theorem-library/triangle-winding"   ; wave-2 2026-10-30
    "theorem-library/triangle-cauchy-formula"   ; wave-2 2026-10-30
    "theorem-library/holomorphy-across-line"   ; wave-2 2026-10-30
    "theorem-library/schwarz-reflection"   ; wave-2 2026-10-30
    "structure-library/gamma-continuation-vocab"   ; wave-2 2026-10-30
    "theorem-library/gamma-continuation"   ; wave-2 2026-10-30
    "theorem-library/calint-poly-integral"   ; wave-2 2026-10-30
    "structure-library/mvp-vocab"   ; wave-2 2026-10-30
    "theorem-library/mvp-max"   ; wave-2 2026-10-30
    "theorem-library/mvp-modulus"   ; wave-2 2026-10-30
    "theorem-library/mvp-bounded"   ; wave-2 2026-10-30
    "theorem-library/mvp-holo"   ; wave-2 2026-10-30
    "structure-library/ch4a-vocab"   ; wave-2 2026-10-30
    "theorem-library/ch4a-laurent"   ; wave-2 2026-10-30
    "theorem-library/ch4a-straight"   ; wave-2 2026-10-30
    "theorem-library/ch4a-annulus"   ; wave-2 2026-10-30
    "theorem-library/ch4a-termwise"   ; wave-2 2026-10-30
    "theorem-library/ch4a-outer"   ; wave-2 2026-10-30
    "theorem-library/ch4a-circle"   ; wave-2 2026-10-30
    "theorem-library/ch4a-coef"   ; wave-2 2026-10-30
    "theorem-library/ch4a-expansion"   ; wave-2 2026-10-30
    "theorem-library/ch4a-punctured"   ; wave-2 2026-10-30
    "theorem-library/ch4a-coefcont"   ; wave-2 2026-10-30
    "structure-library/zero-order-vocab"   ; wave-2 2026-10-30
    "theorem-library/zero-order-laws"   ; wave-2 2026-10-30
    "structure-library/ch4b-vocab"   ; wave-2 2026-10-30
    "theorem-library/ch4b-residues"   ; wave-2 2026-10-30
    "theorem-library/ch4b-mero"   ; wave-2 2026-10-30
    "theorem-library/ch4c-inverse"   ; wave-2 2026-10-30
    "structure-library/ch4d-vocab"   ; wave-2 2026-10-30
    "theorem-library/ch4d-meromorphic"   ; wave-2 2026-10-30
    "structure-library/infinite-products-vocab"   ; wave-2 2026-10-30
    "theorem-library/ch6-prod"   ; wave-2 2026-10-30
    "theorem-library/ch6-fun"   ; wave-2 2026-10-30
    "theorem-library/ch6-weier"   ; wave-2 2026-10-30
    "theorem-library/ch6-mult"   ; wave-2 2026-10-30
    "theorem-library/ch6-quot"   ; wave-2 2026-10-30
    "theorem-library/ch6-gamma"   ; wave-2 2026-10-30
    "theorem-library/ch6-euler"   ; wave-2 2026-10-30
    "theorem-library/ch6-pole"   ; wave-2 2026-10-30
    "theorem-library/ch6-g629"   ; wave-2 2026-10-30
    "theorem-library/ch6-g361"   ; wave-2 2026-10-30
    "structure-library/qp-vocab"   ; wave-2 2026-10-30
    "theorem-library/qp-laws"   ; wave-2 2026-10-30
    "structure-library/pruefer-vocab"   ; wave-2 2026-10-30
    "theorem-library/pruefer-laws"   ; wave-2 2026-10-30
    "theorem-library/partial-b17c-subgroup-characters"   ; PARTIAL-B17c 2026-12-13
    "theorem-library/partial-b17c-local-character"   ; PARTIAL-B17c 2026-12-13
    
    "theorem-library/ccr1109a-late"   ; wave 2026-11-09/10
    "theorem-library/ccr1109a-nv"   ; wave 2026-11-09/10
    "theorem-library/ccr1109a2-val"   ; wave 2026-11-09/10
    "theorem-library/ccr-2-14"    ; FB wave 2026-12-01
    "theorem-library/cps-abel"    ; FB wave 2026-12-01
    "theorem-library/ccr1109a2-res"   ; wave 2026-11-09/10
    "theorem-library/ccr1109a4-laurent-complete"   ; wave 2026-11-09/10
    "theorem-library/ccr1109a5-finite-field"   ; wave 2026-11-09/10
    "structure-library/ccr5-vocab"   ; wave 2026-11-09/10
    "theorem-library/ccr5-dual"   ; wave 2026-11-09/10
    "theorem-library/ccr5-selfdual"   ; wave 2026-11-09/10
    "theorem-library/ccr1109a5-pairing"   ; wave 2026-11-09/10
    "structure-library/ccr1109a6-vocab"   ; wave 2026-11-09/10
    "theorem-library/ccr1109a6-chars"   ; wave 2026-11-09/10
    "theorem-library/ccr1109a6-laurent"   ; wave 2026-11-09/10
    "theorem-library/ccr4b-base"   ; wave 2026-11-09/10
    "theorem-library/ccr4b-remark418"   ; wave 2026-11-09/10
    "theorem-library/ccr4c-local"   ; wave 2026-11-09/10
    "structure-library/ccr6e-vocab"   ; wave 2026-11-09/10
    "theorem-library/ccr6-e"   ; wave 2026-11-09/10
    "theorem-library/ccr6-f"   ; wave 2026-11-09/10
    "theorem-library/ccr-adj-integral"   ; wave 2026-11-09/10
    "theorem-library/ccr6-g"   ; wave 2026-11-09/10
    "theorem-library/ccr6-h"   ; wave 2026-11-09/10
    "theorem-library/partial-b3-bichar"   ; PARTIAL-B3
    "theorem-library/ccr4e-unif0"   ; wave 2026-11-11
    "theorem-library/partial-b3-zk"   ; PARTIAL-B3
    "theorem-library/partial-b7-zk"   ; PARTIAL-B7 2026-12-13
    "theorem-library/partial-b7-sorted"   ; PARTIAL-B7 2026-12-13
    "structure-library/ccr4f-vocab"   ; wave 2026-11-11
    "theorem-library/ccr4f-digits"   ; wave 2026-11-11
    "theorem-library/ccr4f-poly"   ; wave 2026-11-11
    "theorem-library/ccr4g-coords"   ; wave 2026-11-11
    "theorem-library/ccr4g-residue"   ; wave 2026-11-11
    "theorem-library/partial-b40-row-combinations"    ; B40 2026-12-14: for ccr 4.24
    "theorem-library/partial-b40-approximate-bases"    ; B40 2026-12-14: for ccr 4.24
    "theorem-library/partial-b40-finite-over-base"    ; B40 2026-12-14: ccr 4.24, finiteness
    "theorem-library/partial-b41-common-digits"    ; B41 2026-12-14: for ccr 4.26, 4.27
    "theorem-library/partial-b41-base-field-char-0"    ; B41 2026-12-14: ccr 4.27
    "theorem-library/partial-b41-characteristic-p"    ; B41 2026-12-14: for ccr 4.26
    "theorem-library/partial-b41-base-field-char-p"    ; B41 2026-12-14: ccr 4.26
    "theorem-library/partial-b43-unit-ball-nets"    ; B43 2026-12-14: for ccr 4.24
    "theorem-library/partial-b43-approximate-basis-count"    ; B43 2026-12-14: for ccr 4.24
    "theorem-library/partial-b43-local-field-degree"    ; B43 2026-12-14: ccr 4.24
    "structure-library/csq-vocab"   ; FT3 2026-12-07 CC-SQRT
    "theorem-library/csq-sqrt"   ; FT3 2026-12-07 CC-SQRT
    "theorem-library/fbu-bump"   ; FT3 2026-12-07 FT-BUMP
    "theorem-library/fb2-line"   ; FT3 2026-12-07 FT-BUMP2
    "theorem-library/fb3-line"   ; FT3 2026-12-07 FT-BUMP3
    "theorem-library/fjm-cexp"   ; FT3 2026-12-07 FT-JMEAS
    "structure-library/ca4-vocab"   ; INTEG-1210 ELLTH-R0b
    "theorem-library/ca4-poles-countable"   ; INTEG-1210 ELLTH-R0b
    "theorem-library/ca4-mero-field"   ; INTEG-1210 ELLTH-R0b
    "theorem-library/ca4-zeros-enclosed"   ; INTEG-1210 ELLTH-R0b
    "theorem-library/ca6-normal-conv"   ; INTEG-1210 ELLTH-R0b
    "structure-library/ca57-vocab"   ; INTEG-1210 ELLTH-R0
    "structure-library/ca57b-vocab"   ; INTEG-1210 ELLTH-R0
    "structure-library/ca7-weierstrass-vocab"   ; B21 2026-12-13
    "theorem-library/ca57-equicont"   ; INTEG-1210 ELLTH-R0
    "theorem-library/ca57-ascoli"   ; INTEG-1210 ELLTH-R0
    "theorem-library/ca57-mero"   ; INTEG-1210 ELLTH-R0
    "theorem-library/ca57b-taylor"   ; INTEG-1210 ELLTH-R0
    "theorem-library/ca57b-mittag"   ; INTEG-1210 ELLTH-R0
    "theorem-library/ca57b-zz-walk"   ; INTEG-1210 ELLTH-R0
    "theorem-library/ca5-cot-series"   ; INTEG-1210 ELLTH-R0b
    "theorem-library/ca5-removable"   ; INTEG-1210 ELLTH-R0b
    "theorem-library/ca5-inverse-square"   ; INTEG-1210 ELLTH-R0b
    "theorem-library/ca5-sine-product"   ; INTEG-1210 ELLTH-R0b
    "theorem-library/ca5-sine-identity"   ; INTEG-1210 ELLTH-R0b
    "theorem-library/ca5-cot"   ; INTEG-1210 ELLTH-R0b
    "theorem-library/ca5-cot-sum"   ; INTEG-1210 ELLTH-R0b
    "theorem-library/ca5-basel"   ; INTEG-1210 ELLTH-R0b
    "theorem-library/ca5-basel-laurent"   ; INTEG-1210 ELLTH-R0b
    "theorem-library/ca57b-lattice"   ; INTEG-1210 ELLTH-R0
    "theorem-library/partial-b8-latsum"   ; PARTIAL-B8 2026-12-13 (6.25 as a series)
    "theorem-library/ca57b-wp"   ; INTEG-1210 ELLTH-R0
    "theorem-library/partial-b8-wp"   ; PARTIAL-B8 2026-12-13 (7.2)
    "theorem-library/ca7-wp-elliptic"   ; INTEG-1210 ELLTH-R0
    "structure-library/ca8-theta"   ; INTEG-1210 ELLTH-R0
    "structure-library/ca8-parallelogram-vocab"   ; INTEG-1210 ELLTH-R0
    "theorem-library/ca8-gauss"   ; INTEG-1210 ELLTH-R0
    "theorem-library/ca8-semiperiodic"   ; INTEG-1210 ELLTH-R0
    "theorem-library/ca8-theta-conv"   ; INTEG-1210 ELLTH-R0
    "theorem-library/ca8-theta-period"   ; INTEG-1210 ELLTH-R0
    "theorem-library/ca8-mtest"   ; INTEG-1210 ELLTH-R0
    "theorem-library/ca8-theta-entire"   ; INTEG-1210 ELLTH-R0
    "theorem-library/ca8-theta-automorphy"   ; INTEG-1210 ELLTH-R0
    "theorem-library/ca8-theta-bar"   ; INTEG-1210 ELLTH-R0
    "theorem-library/ca8-road-series"   ; INTEG-1210 ELLTH-R0
    "theorem-library/ca8-parallelogram"   ; INTEG-1210 ELLTH-R0
    "theorem-library/ca8-theta-zero"   ; INTEG-1210 ELLTH-R0
    "theorem-library/ca8-theta-shift"   ; INTEG-1210 ELLTH-R0
    "theorem-library/ca8-theta-argument"   ; INTEG-1210 ELLTH-R0
    "structure-library/ca8-elliptic-vocab"   ; INTEG-1210 ELLTH-R0
    "theorem-library/ca8-elliptic"   ; INTEG-1210 ELLTH-R0
    "structure-library/ca8-elliptic-facts-vocab"   ; INTEG-1210 ELLTH-R0
    "theorem-library/ca8-elliptic-facts"   ; INTEG-1210 ELLTH-R0
    "theorem-library/ca8-elliptic-sums"   ; INTEG-1210 ELLTH-R0
    "theorem-library/ca8-elliptic-extend"   ; INTEG-1210 ELLTH-R0
    "structure-library/ca8-divisor-vocab"   ; INTEG-1210 ELLTH-R0
    "theorem-library/ca8-elliptic-general"   ; INTEG-1210 ELLTH-R0
    "structure-library/ca8-degree-vocab"   ; INTEG-1210 ELLTH-R0
    "theorem-library/ca8-elliptic-degree-sum"   ; INTEG-1210 ELLTH-R0
    "theorem-library/ca8-elliptic-degree-sum-z"   ; INTEG-1210 ELLTH-R0
    "structure-library/ca8-fp-rep-vocab"   ; INTEG-1210 ELLTH-R0
    "theorem-library/ca8-elliptic-degree-sum-any"   ; INTEG-1210 ELLTH-R0
    "theorem-library/finsum-partial-sum"   ; INTEG-1210 ELLTH-R0
    "theorem-library/ca8-elliptic-quotient"   ; INTEG-1210 ELLTH-R0
    "theorem-library/ca8-theta-translate"   ; B33 2026-12-14
    "theorem-library/partial-b8-lattice"   ; PARTIAL-B8 2026-12-13 (7.5, 7.7, 7.15, 7.16)
    "theorem-library/ca7-residue-pullback"   ; B37 2026-12-14
    "theorem-library/ca7-elliptic-residue-sum"   ; B37 2026-12-14
    "theorem-library/ca7-elliptic-roots"   ; B21 2026-12-13
    "theorem-library/ca7-weierstrass-p"   ; B21 2026-12-13
    "theorem-library/ca7-weierstrass-p-values"   ; B21 2026-12-13
    "theorem-library/ca7-weierstrass-expansion"   ; B22 2026-12-13
    "theorem-library/ca7-weierstrass-equation"   ; B22 2026-12-13
    "theorem-library/ca7-weierstrass-cubic"   ; B22 2026-12-13
    "theorem-library/ca7-elliptic-even-polynomial"   ; B22 2026-12-13
    "theorem-library/ca7-elliptic-pole-cancellation"   ; B26 2026-12-13
    "theorem-library/ca7-elliptic-pole-extension"   ; B26 2026-12-13
    "theorem-library/ca7-elliptic-rational"   ; B26 2026-12-13
    "theorem-library/ca7-elliptic-root-sum"   ; B31 2026-12-14
    "theorem-library/ca7-weierstrass-addition"   ; B31 2026-12-14
    "theorem-library/ca7-weierstrass-sigma"   ; B31 2026-12-14
    "structure-library/loc1-vocab"   ; INTEG-1211 LOC-1
    "theorem-library/loc1-frechet"   ; INTEG-1211 LOC-1
    "theorem-library/partial-b2a-tvsa16"   ; PARTIAL-B2a
    "theorem-library/loc1-diffop"   ; INTEG-1211 LOC-1
    "theorem-library/partial-b12-diffop"   ; PARTIAL-B12 2026-12-13
    "structure-library/pb16-vocab"   ; PARTIAL-B16 2026-12-13
    "theorem-library/partial-b16-riemann-surfaces"   ; PARTIAL-B16 2026-12-13
    ))

(library measure
  (title "Measure")
  (about "Sigma-algebras, outer measures and the Caratheodory construction; measures and measurable maps; the integral of simple and measurable functions; sums over the extended nonnegative reals.")
  (imports analysis)
  (files
    "theorem-library/measure-class-laws"   ; FACTS-107 2026-12-16
    "theorem-library/mb12-metric"   ; wave 2026-10-26/27 (measure: it states SET-DIST)
    "structure-library/sigma-algebra"
    "structure-library/measure"
    "structure-library/measurable-space"
    "structure-library/integral"
    "structure-library/simple-integral"
    "theorem-library/rake-measure"
    "theorem-library/rake-measure2"
    "theorem-library/measure-laws"
    "theorem-library/integral-laws"
    "theorem-library/partial-b8-esum"   ; PARTIAL-B8 2026-12-13 (unordered sum over an enumerated set)
    "theorem-library/esum-scale"
    "theorem-library/integral-convergence"
    "theorem-library/caratheodory"
    "structure-library/outer-measure-construction"
    "theorem-library/outer-measure-construction"
    "structure-library/real-integral"
    "theorem-library/real-integral"
    "structure-library/monotone-class"
    "theorem-library/monotone-class"
    "theorem-library/lebesgue-interval-length"
    "structure-library/metric-outer-measure"
    "theorem-library/metric-outer-measure"
    "theorem-library/riesz-markov-cantor"
    "theorem-library/positive-extension"
    "theorem-library/lebesgue-measure-line"
    "structure-library/lebesgue-translate"
    "theorem-library/lebesgue-measure-unique"
    "theorem-library/lebesgue-translation-invariant"
    "structure-library/lp-inequalities"
    "theorem-library/lp-inequalities"
    "structure-library/lp-seminorm"
    "theorem-library/lp-seminorm"
    "structure-library/product-measure"
    "theorem-library/product-measure"
    "theorem-library/esup-product"
    "structure-library/sip-l2-vocab"
    "structure-library/lp-vocab"    ; B9A 2026-12-15
    "theorem-library/sip-c"
    "structure-library/push-forward"
    "theorem-library/push-forward"
    "theorem-library/riesz-markov"
    "theorem-library/riesz-markov-compact"
  
    "structure-library/hausdorff-vocab"   ; wave 2026-10-26/27
    "theorem-library/method-ii"   ; wave 2026-10-26/27
    "theorem-library/hausdorff-measure"   ; wave 2026-10-26/27
    "theorem-library/hausdorff-dimension"   ; wave 2026-10-26/27
    "theorem-library/hausdorff-restrict"   ; wave 2026-10-26/27
    "structure-library/mb-vocab"   ; wave 2026-10-26/27
    "structure-library/measure-algebra-vocab"    ; B9A2 2026-12-15
    "theorem-library/mb-conull"   ; wave 2026-10-26/27
    "theorem-library/mb-complete"   ; wave 2026-10-26/27
    "theorem-library/mb-completion"   ; wave 2026-10-26/27
    "theorem-library/mb-restrict"   ; wave 2026-10-26/27
    "theorem-library/mb-outer"   ; wave 2026-10-26/27
    "structure-library/mb4-vocab"   ; wave 2026-10-26/27
    "theorem-library/mb4-borel-subspace"   ; wave 2026-10-26/27
    "theorem-library/mb4-borel-product"   ; wave 2026-10-26/27
    "theorem-library/mb4-sieve"   ; wave 2026-10-26/27
    "theorem-library/mb4-polish-open"   ; wave 2026-10-26/27
    "theorem-library/mb4-sigma-finite"   ; wave 2026-10-26/27
    "theorem-library/mb4-separable-measure"   ; wave 2026-10-26/27
    "structure-library/mb35-vocab"   ; wave 2026-10-26/27
    "theorem-library/mb35-regular"   ; wave 2026-10-26/27
    "structure-library/mb35-souslin-vocab"   ; wave 2026-10-26/27
    "theorem-library/mb35-souslin"   ; wave 2026-10-26/27
    "structure-library/measure-ch1-vocab"   ; wave 2026-10-26/27
    "theorem-library/measure-ch1-algebras"   ; wave 2026-10-26/27
    "theorem-library/measure-ch1-pullback"   ; wave 2026-10-26/27
    "theorem-library/measure-ch1-vitali"   ; wave 2026-10-26/27
    "theorem-library/measure-ch1-vitali-q"   ; wave 2026-10-26/27
    "structure-library/mb67-vocab"   ; wave 2026-10-26/27
    "theorem-library/mb67-baire"   ; wave 2026-10-26/27
    "theorem-library/mb67-souslin"   ; wave 2026-10-26/27
    "theorem-library/mb67-lusin"   ; wave 2026-10-26/27
    "theorem-library/mb67-standard"   ; wave 2026-10-26/27
    "theorem-library/mb67-prod2"   ; wave 2026-10-26/27
    "theorem-library/mb67-prod"   ; wave 2026-10-26/27
    "theorem-library/mb67-sum"   ; wave 2026-10-26/27
    "theorem-library/mb67-lusin2"   ; wave 2026-10-26/27
    "theorem-library/mb67-sep"   ; wave 2026-10-26/27
    "theorem-library/mb67-ls"   ; wave 2026-10-26/27
    "theorem-library/mb67-s38"   ; wave 2026-10-26/27
    "theorem-library/mb67-b32"   ; wave 2026-10-26/27
    "theorem-library/mb67-s35"   ; wave 2026-10-26/27
    
    "structure-library/measure-step"   ; wave-2 2026-10-30
    "theorem-library/integral-unique"   ; wave-2 2026-10-30
    "theorem-library/lp-convergence"   ; wave-2 2026-10-30
    "theorem-library/lp-step-dense"   ; wave-2 2026-10-30
    "theorem-library/lp-measure-isomorphism"   ; wave-2 2026-10-30
    "theorem-library/lp-complete"   ; wave-2 2026-10-30
    "theorem-library/lp-vector-space"    ; FB wave 2026-12-01
    "theorem-library/l2-hilbert"   ; wave-2 2026-10-30
    "theorem-library/radon-nikodym"   ; wave-2 2026-10-30
    "structure-library/l1-dual"   ; wave-2 2026-10-30
    "theorem-library/l1-dual"   ; wave-2 2026-10-30
    "structure-library/signed-measure"   ; wave-2 2026-10-30
    "theorem-library/signed-measure-ext"   ; wave-2 2026-10-30
    "theorem-library/signed-measure-laws"   ; wave-2 2026-10-30
    "theorem-library/jordan-decomposition"   ; wave-2 2026-10-30
    "structure-library/complex-measure"   ; wave-2 2026-10-30
    "theorem-library/complex-measure-laws"   ; wave-2 2026-10-30
    "theorem-library/complex-measure-polar"   ; wave-2 2026-10-30
    "structure-library/step-maps"   ; wave-2 2026-10-30
    "theorem-library/measurable-maps-metric"   ; wave-2 2026-10-30
    "structure-library/local-measure"   ; wave-2 2026-10-30
    "theorem-library/local-measure"   ; wave-2 2026-10-30
    "structure-library/doubling-functions"   ; wave-2 2026-10-30
    "theorem-library/doubling-functions"   ; wave-2 2026-10-30
    
    "theorem-library/esum-tonelli"   ; wave 2026-11-09/10
    "theorem-library/esum-tail"   ; wave 2026-11-09/10
    "theorem-library/esum-cartesian"   ; wave 2026-11-09/10
    "structure-library/l2c-vocab"   ; wave 2026-11-09/10
    "theorem-library/l2c-a"   ; wave 2026-11-09/10
    "theorem-library/l2c-b"   ; wave 2026-11-09/10
    "theorem-library/l2c-c"   ; wave 2026-11-09/10
    "theorem-library/l2-bridge"   ; wave 2026-11-09/10
    "theorem-library/signed-fubini"   ; wave 2026-11-09/10
    "theorem-library/l2-kernel-sections"   ; wave 2026-11-09/10
    "theorem-library/l2-kernel-measurable"   ; wave 2026-11-09/10
    "theorem-library/l2-kernel-operator"   ; wave 2026-11-09/10
    "structure-library/l2-integral-operator"   ; wave 2026-11-09/10
    "theorem-library/kernel-apply"   ; wave 2026-11-09/10
    "theorem-library/cl2-integral-operator"   ; wave 2026-11-09/10
    "theorem-library/ba-spec-measure"   ; wave 2026-11-25 BA-1125-C
    "structure-library/ba-baire-vocab"   ; wave 2026-11-25 BA-1125-C
    "structure-library/cl2-vec-vocab"   ; WIRE-1129 2026-11-29 CG-1
    "structure-library/fmg-mvocab"   ; FT3 2026-12-07 FT-MGAUSS
    "structure-library/ftc-vocab"   ; FT3 2026-12-07 FT-FTC
    "theorem-library/ftc"   ; FT3 2026-12-07 FT-FTC
    "structure-library/fcl-vocab"   ; FT3 2026-12-07 FT-CL1
    "structure-library/fla-vocab"   ; FT3 2026-12-07 FT-LEB-A
    "theorem-library/fla-leb"   ; FT3 2026-12-07 FT-LEB-A
    "structure-library/flb-vocab"   ; FT3 2026-12-07 FT-LEB-B
    "theorem-library/flb-leb"   ; FT3 2026-12-07 FT-LEB-B
    "theorem-library/fb4-exh"   ; FT3 2026-12-07 FT-BUMP4
    "structure-library/fde-vocab"   ; FT3 2026-12-07 FT-DENSE
    "structure-library/fd2-vocab"   ; FT3 2026-12-07 FT-DENSE2
    "structure-library/fli-vocab"   ; FT3 2026-12-07 FT-LIN
    "structure-library/fsd-vocab"   ; FT3 2026-12-07 SYM-DIAG
    "structure-library/fdi-vocab"   ; FT3 2026-12-07 FT-DIFFINT
    "theorem-library/fdi-diffint"   ; FT3 2026-12-07 FT-DIFFINT
    "theorem-library/fga-mct"   ; FT3 2026-12-07 FT-GAUSS1
    "theorem-library/fga-aff"   ; FT3 2026-12-07 FT-GAUSS1
    "theorem-library/fjm-meas"   ; FT3 2026-12-07 FT-JMEAS
    "structure-library/flb2-vocab"   ; FT3 2026-12-07 FT-L1B
    "structure-library/mca-content-vocab"   ; INTEG-1210 M67
    "theorem-library/mca-content"   ; INTEG-1210 M67
    "theorem-library/mcb-urysohn"   ; INTEG-1210 M67
    "theorem-library/mcb-partition"   ; INTEG-1210 M67
    "structure-library/mcc-radon-vocab"   ; INTEG-1210 M67
    "theorem-library/mcc-radon"   ; INTEG-1210 M67
    "structure-library/mcd-rm-vocab"   ; INTEG-1210 M67
    "structure-library/mma-vocab"   ; INTEG-1210 M67
    "theorem-library/mma-measure-metric"   ; INTEG-1210 M67
    "structure-library/compression-profile-vocab"   ; INTEG-1210 M67
    "theorem-library/compression-profiles"   ; INTEG-1210 M67
    "theorem-library/compression-equivalence"   ; INTEG-1210 M67
    "theorem-library/partial-b2a-fi18"   ; PARTIAL-B2a
    "structure-library/ahlfors-vocab"   ; INTEG-1210 M67
    "theorem-library/ahlfors-regular"   ; INTEG-1210 M67
    "theorem-library/ahlfors-regular-2"   ; INTEG-1210 M67
    "structure-library/rn-ems-vocab"   ; INTEG-1210 M67
    "theorem-library/rn-ahlfors"   ; INTEG-1210 M67
    "structure-library/cylinder-measure-vocab"   ; INTEG-1210 M67
    "theorem-library/cylinder-measure"   ; INTEG-1210 M67
    "structure-library/vitali-covering-vocab"   ; INTEG-1210 M67
    "theorem-library/vitali-covering"   ; INTEG-1210 M67
    "structure-library/mmj-covering-vocab"   ; INTEG-1210 M67
    "theorem-library/mmj-ulim"   ; INTEG-1210 M67
    "theorem-library/mmj-covering"   ; INTEG-1210 M67
    "structure-library/mmk-covering-profile-vocab"   ; INTEG-1210 M67
    "theorem-library/mmk-covering-profile"   ; INTEG-1210 M67
    "structure-library/mml-covering-measure-vocab"   ; INTEG-1210 M67
    "theorem-library/mml-covering-measure"   ; INTEG-1210 M67
    "structure-library/mmm-separation-vocab"   ; INTEG-1210 M67
    "theorem-library/mmm-converse"   ; INTEG-1210 M67
    "structure-library/mmp-doubling-vocab"   ; INTEG-1210 M67
    "theorem-library/mmp-doubling-converse"   ; INTEG-1210 M67
    "structure-library/mmq-limit-covering-vocab"   ; INTEG-1210 M67
    "theorem-library/mmq-limit-covering"   ; INTEG-1210 M67
    "structure-library/mmn-haar-vocab"   ; INTEG-1210 M67
    "theorem-library/mmn-haar-lc"   ; INTEG-1210 M67
    "theorem-library/measurable-glue"   ; CH10-W3D 2026-12-22: moved from mhb-orthoframe (mo4-rm-glue, mo4-cm-glue)
    "theorem-library/measurable-level-sets"   ; CH10-W3D 2026-12-22: moved from mhb-dimension (md3-meas-level-ni)
    "theorem-library/real-measurable-cutoff"   ; E0 2026-12-23 (D-0): moved from partial-b15b-h2-loc (real-measurable-cutoff)
    "theorem-library/l2-rapid-sums"   ; CH10-D1C 2026-12-23: the L^2 norm as SQRT(RINTEGRAL(f^2)); rapid L^2 increments
    "theorem-library/esum-integrable-facts"   ; CH10-D4 2026-12-24: a term of an ESUM is below it; a nonnegative measurable function of finite integral is integrable
    "theorem-library/complex-indicator-measure"   ; CH10-D3 2026-12-24: A |-> COMPLEX-INTEGRAL(1_A g) is a complex measure (the scalar lemma of Cor. 10.13)
    ))

(library operator-algebras
  (title "Operator Algebras")
  (about "Banach and C*-algebras, the Gelfand theory, bounded and unbounded operators on Hilbert space, operator topologies, compact and Hilbert-Schmidt operators (the user's BanachAlgebras notes, chapters 1-6; added 2026-11-10).")
  (imports complex-analysis measure)
  (files
  
    "structure-library/ba-vocab"   ; wave 2026-11-09/10
    "theorem-library/cna-normed-ag-typing"    ; D8 2026-11-15 (D8c: assigned)
    "theorem-library/ba-subtype-laws"   ; wave 2026-11-09/10
    "structure-library/ba-cx-vocab"   ; wave 2026-11-09/10
    "structure-library/ba-neumann-vocab"   ; wave 2026-11-09/10
    "theorem-library/ba-laws"   ; wave 2026-11-09/10
    "theorem-library/ba-elem"   ; wave 2026-11-09/10
    "theorem-library/ba-neumann"   ; wave 2026-11-09/10
    "theorem-library/ba-spectrum"   ; wave 2026-11-09/10
    "theorem-library/ba-inverse"   ; wave 2026-11-09/10
    "theorem-library/ba-ideal-closure"   ; wave 2026-11-09/10
    "theorem-library/ba-resolvent"   ; wave 2026-11-09/10
    "theorem-library/ba-gelfand-mazur"   ; wave 2026-11-09/10
    "theorem-library/ba-gelfand"   ; wave 2026-11-09/10
    "theorem-library/ba-fekete"   ; wave 2026-11-09/10
    "theorem-library/ba-unitization"   ; wave 2026-11-09/10
    "structure-library/ba-quotient-vocab"   ; wave 2026-11-09/10
    "theorem-library/ba-quotient"   ; wave 2026-11-09/10
    "theorem-library/ba-spectrum-nonempty"   ; wave 2026-11-09/10
    "theorem-library/ba-gelfand-continuous"   ; wave 2026-11-09/10
    "theorem-library/ba-maximal-ideal"   ; wave 2026-11-09/10
    "structure-library/ba-quotient-na-vocab"   ; wave 2026-11-09/10
    "theorem-library/ba-quotient-na"   ; wave 2026-11-09/10
    "theorem-library/ba-spectral-radius"   ; wave 2026-11-09/10
    "theorem-library/ba-gelfand-compact"   ; wave 2026-11-09/10
    "theorem-library/ba-characters"   ; wave 2026-11-09/10
    "theorem-library/integ-1213-norming"   ; INTEG-1213
    "theorem-library/ba-gelfand-formula"   ; wave 2026-11-09/10
    "theorem-library/ba-cstar-laws"   ; wave 2026-11-09/10
    "theorem-library/kal-laws"   ; wave 2026-11-09/10
    "theorem-library/kal-unit"   ; wave 2026-11-09/10
    "theorem-library/kal-unit-cna"   ; wave 2026-11-09/10
    "theorem-library/ba1i-unit-banach"   ; wave 2026-11-09/10
    "theorem-library/ba1i-unit-star"   ; wave 2026-11-09/10
    "structure-library/ba2-vocab"   ; wave 2026-11-09/10
    "theorem-library/ba2-cstar"   ; wave 2026-11-09/10
    "theorem-library/ba2b-radius"   ; wave 2026-11-09/10
    "theorem-library/ba2b-hom"   ; wave 2026-11-09/10
    "structure-library/ba2b-gen-vocab"   ; wave 2026-11-09/10
    "theorem-library/ba2b-gen"   ; wave 2026-11-09/10
    "theorem-library/basw-top"   ; wave 2026-11-09/10
    "structure-library/basw2-vocab"   ; wave 2026-11-09/10
    "theorem-library/basw2-cx"   ; wave 2026-11-09/10
    "theorem-library/ba2b-gelfand"   ; wave 2026-11-09/10
    "theorem-library/ba2b-unique"   ; wave 2026-11-09/10
    "theorem-library/kal-cstar-122"   ; wave 2026-11-09/10
    "structure-library/ba-ops-vocab"   ; wave 2026-11-09/10
    "theorem-library/ba-bh"   ; wave 2026-11-09/10
    "theorem-library/partial-b9b-projection"   ; PARTIAL-B9b 2026-12-13
    "structure-library/ba-bh2-vocab"   ; wave 2026-11-09/10
    "theorem-library/ba-bh2"   ; wave 2026-11-09/10
    "structure-library/ba-unbdd-vocab"   ; wave 2026-11-09/10
    "structure-library/ba-abs-graph-vocab"   ; B29 2026-12-14
    "theorem-library/ba-g1"   ; wave 2026-11-09/10
    "theorem-library/ba-g2"   ; wave 2026-11-09/10
    "structure-library/ba-deficiency-vocab"   ; wave 2026-11-25
    "theorem-library/ba-deficiency"   ; wave 2026-11-25
    "structure-library/ba-cayley-inv-vocab"   ; wave 2026-11-25
    "theorem-library/ba-cayley-inv"   ; wave 2026-11-25
    "theorem-library/hilbert-separable"   ; wave 2026-11-09/10
    "theorem-library/sums-to-algebra"   ; wave 2026-11-09/10
    "theorem-library/l2-families-2"   ; wave 2026-11-09/10
    "theorem-library/riesz-fischer"   ; wave 2026-11-09/10
    "theorem-library/l2-families-cips"   ; wave 2026-11-09/10
    "theorem-library/hilbert-separable-l2"   ; wave 2026-11-09/10
    "structure-library/ba-optop-vocab"   ; wave 2026-11-09/10
    "theorem-library/ba-optop"   ; wave 2026-11-09/10
    "theorem-library/partial-b2a-fi54"   ; PARTIAL-B2a
    "structure-library/basw3-vocab"   ; wave 2026-11-09/10
    "theorem-library/basw3-urysohn"   ; wave 2026-11-09/10
    "theorem-library/basw4-cx"   ; wave 2026-11-09/10
    "structure-library/cnvs-ba-vocab"   ; wave 2026-11-09/10
    "theorem-library/cnvs-ba"   ; wave 2026-11-09/10
    "theorem-library/cnvs-bop-bridge"   ; wave 2026-11-09/10
    "structure-library/th3-vocab"   ; wave 2026-11-09/10
    "structure-library/ba-trace-norm-vocab"   ; B18 2026-12-13
    "structure-library/ba-hs-seminorm-vocab"   ; B19 2026-12-13
    "theorem-library/th3-vocab-unfold"   ; wave 2026-11-09/10
    "theorem-library/th3-compact"   ; wave 2026-11-09/10
    "structure-library/th3a2-vocab"   ; wave 2026-11-09/10
    "theorem-library/th3a2-compact"   ; wave 2026-11-09/10
    "theorem-library/th3a3-finrank"   ; wave 2026-11-09/10
    "theorem-library/th3a3-spectral"   ; wave 2026-11-09/10
    "theorem-library/hilbert-schmidt"   ; wave 2026-11-09/10
    "theorem-library/th3a4-spectral"   ; wave 2026-11-09/10
    "theorem-library/cc-sums-ptwise"   ; wave 2026-11-09/10
    "theorem-library/hs-inner-product"   ; wave 2026-11-09/10
    "theorem-library/hs-inner-product-2"   ; wave 2026-11-09/10
    "theorem-library/hs-inner-product-3"   ; wave 2026-11-09/10
    "theorem-library/hs-compact"   ; wave 2026-11-09/10
    "theorem-library/cl2-integral-operator-bounded"   ; wave 2026-11-09/10
    "theorem-library/th3-eigen-normalized"   ; wave 2026-11-09/10
    "theorem-library/ipf-form-plus"   ; wave 2026-11-11
    "theorem-library/ba-trace-class"   ; wave 2026-11-11
    "theorem-library/ba-graph-commutation"   ; wave 2026-11-11
    "structure-library/ba-rep-vocab"   ; wave 2026-11-11
    "structure-library/ba-gns-vocab"   ; wave 2026-11-11
    "theorem-library/ba4-sqrt"   ; wave 2026-11-11
    "theorem-library/ba4-pos"   ; wave 2026-11-11
    "theorem-library/ba4-rep"   ; wave 2026-11-11
    "theorem-library/ba4-gns"   ; wave 2026-11-11
    "theorem-library/ba4-states"   ; wave 2026-11-11
    "theorem-library/ba-optop-adjoint"   ; wave 2026-11-11
    "structure-library/ba-vn-vocab"   ; wave 2026-11-11
    "theorem-library/ba-vn"   ; wave 2026-11-11
    "structure-library/ba-amp-vocab"   ; wave 2026-11-11
    "theorem-library/ba-amp"   ; wave 2026-11-11
    "theorem-library/ba-sesq"   ; wave 2026-11-11
    "structure-library/ipf-vocab"   ; wave 2026-11-11
    "structure-library/hilbert-completion-vocab"   ; wave 2026-11-11
    "theorem-library/ipf-laws"   ; wave 2026-11-11
    "theorem-library/ipf-quotient"   ; wave 2026-11-11
    "theorem-library/hilbert-completion"   ; wave 2026-11-11
    "structure-library/gn-vocab"   ; wave 2026-11-17
    "theorem-library/gn-order"   ; wave 2026-11-17
    "theorem-library/gn-onto"   ; wave 2026-11-17
    "theorem-library/gn-jac"   ; wave 2026-11-17
    "theorem-library/gn-pos"   ; wave 2026-11-17
    "theorem-library/gn-dual"   ; wave 2026-11-17
    "theorem-library/gn-cgen"   ; wave 2026-11-17
    "theorem-library/gn-gen"   ; wave 2026-11-17
    "structure-library/ba-gns2-vocab"   ; wave 2026-11-17
    "theorem-library/completion-lift"   ; wave 2026-11-17
    "theorem-library/gns-completion"   ; wave 2026-11-17
    "theorem-library/state-extreme"   ; wave 2026-11-17
    "theorem-library/states-compact"   ; wave 2026-11-17
    "theorem-library/pure-states"   ; wave 2026-11-17
    "theorem-library/gns-unique"   ; wave 2026-11-17
    "structure-library/ba-trace-dual-vocab"   ; wave 2026-11-17
    "theorem-library/ba-trace-dual"   ; wave 2026-11-17
    "theorem-library/family-nn-enum"   ; wave 2026-11-17
    "theorem-library/partial-b8-coset-sum"   ; PARTIAL-B8 2026-12-13 (6.25)
    "structure-library/wot-compact-vocab"   ; wave 2026-11-17
    "theorem-library/wot-compact"   ; wave 2026-11-17
    "theorem-library/sub-riesz"   ; wave 2026-11-17
    "theorem-library/amp-sum"   ; wave 2026-11-17
    "theorem-library/cc-separation"   ; wave 2026-11-17
    "theorem-library/ba-forms"   ; wave 2026-11-17
    "structure-library/ba-cc-algebra-vocab"   ; wave 2026-11-25 BA-1125-A
    "theorem-library/ba-gm-iso"   ; wave 2026-11-25 BA-1125-A
    "theorem-library/ba-gelfand-hom"   ; wave 2026-11-25 BA-1125-A
    "theorem-library/ba-cfc-hom"   ; wave 2026-11-25 BA-1125-A
    "theorem-library/ba-gelfand-onto"   ; wave 2026-11-25 BA-1125-A
    "theorem-library/kv-a"   ; wave 2026-11-25 BA-1125-B
    "theorem-library/kv-b"   ; wave 2026-11-25 BA-1125-B
    "theorem-library/kv-c"   ; wave 2026-11-25 BA-1125-B
    "theorem-library/kv-d"   ; wave 2026-11-25 BA-1125-B
    "theorem-library/kv-e"   ; wave 2026-11-25 BA-1125-B
    "theorem-library/kv-f"   ; wave 2026-11-25 BA-1125-B
    "theorem-library/kv-g"   ; wave 2026-11-25 BA-1125-B
    "structure-library/ba-approx-vocab"   ; wave 2026-11-25 BA-1125-B
    "theorem-library/kv-i"   ; wave 2026-11-25 BA-1125-B
    "theorem-library/kv-j"   ; wave 2026-11-25 BA-1125-B
    "theorem-library/kv-k"   ; wave 2026-11-25 BA-1125-B
    "theorem-library/kv-l"   ; wave 2026-11-25 BA-1125-B
    "structure-library/ba-unit-cstar-vocab"   ; wave 2026-11-25 BA-1125-D
    "theorem-library/ba-renorm"   ; wave 2026-11-25 BA-1125-D
    "theorem-library/ba-unit-cstar"   ; wave 2026-11-25 BA-1125-D
    "structure-library/ba-hsd-vocab"   ; wave 2026-11-25 BA-1125-E
    "structure-library/ba-unitary-equiv-vocab"   ; wave 2026-11-25 BA-1125-E
    "theorem-library/hsd-a"   ; wave 2026-11-25 BA-1125-E
    "theorem-library/hsd-b"   ; wave 2026-11-25 BA-1125-E
    "theorem-library/hsd-c"   ; wave 2026-11-25 BA-1125-E
    "theorem-library/hsd-d"   ; wave 2026-11-25 BA-1125-E
    "theorem-library/hsd-e"   ; wave 2026-11-25 BA-1125-E
    "structure-library/ba-spec-vocab"   ; wave 2026-11-25 BA-1125-C
    "structure-library/bmeas-space-vocab"   ; INTEG-1211 FNSPACE 2026-12-10
    "theorem-library/ba-spec1"   ; wave 2026-11-25 BA-1125-C
    "theorem-library/ba-spec2"   ; wave 2026-11-25 BA-1125-C
    "theorem-library/ba-spec3"   ; wave 2026-11-25 BA-1125-C
    "theorem-library/ba-spec4"   ; wave 2026-11-25 BA-1125-C
    "theorem-library/ba-spec5"   ; wave 2026-11-25 BA-1125-C
    "theorem-library/ba-spec6"   ; wave 2026-11-25 BA-1125-C
    "theorem-library/ba-spec7"   ; wave 2026-11-25 BA-1125-C
    "theorem-library/ba-spec10"   ; wave 2026-11-25 BA-1125-C
    "theorem-library/ba-baire"   ; wave 2026-11-25 BA-1125-C
    "theorem-library/ba-baire-borel"   ; wave 2026-11-25 BA-1125-C
    "theorem-library/ba-borel-unique"   ; wave 2026-11-25 BA-1125-C
    "theorem-library/ba-spec8"   ; wave 2026-11-25 BA-1125-C
    "theorem-library/ba-spec9"   ; wave 2026-11-25 BA-1125-C
    "theorem-library/ba-spec11"   ; wave 2026-11-25 BA-1125-C
    "theorem-library/ba-spec12"   ; wave 2026-11-25 BA-1125-C
    "theorem-library/ba-spec13"   ; wave 2026-11-25 BA-1125-C
    "theorem-library/ba-spec14"   ; wave 2026-11-25 BA-1125-C
    "structure-library/ba-ext-vocab"   ; wave 2026-11-25 BA-1125-C
    "theorem-library/ba-spec15"   ; wave 2026-11-25 BA-1125-C
    "theorem-library/ba-spec16"   ; wave 2026-11-25 BA-1125-C
    "theorem-library/ba-spec17"   ; wave 2026-11-25 BA-1125-C
    "structure-library/ba-exp-vocab"   ; wave 2026-11-26 BA-1126-F
    "theorem-library/ba-exp-a"   ; wave 2026-11-26 BA-1126-F
    "theorem-library/ba-exp-b"   ; wave 2026-11-26 BA-1126-F
    "theorem-library/ba-exp-c"   ; wave 2026-11-26 BA-1126-F
    "theorem-library/ba-exp-d"   ; wave 2026-11-26 BA-1126-F
    "theorem-library/ba-exp-e"   ; wave 2026-11-26 BA-1126-F
    "theorem-library/ba-exp-f"   ; wave 2026-11-26 BA-1126-F
    "theorem-library/ba-exp-g"   ; wave 2026-11-26 BA-1126-F
    "theorem-library/ba-exp-h"   ; wave 2026-11-26 BA-1126-F
    "theorem-library/cps-entire-bounded"   ; wave 2026-11-26 BA-1126-F
    "theorem-library/ba-exp-j"   ; wave 2026-11-26 BA-1126-F
    "theorem-library/resolvent-laurent-abs"    ; FB wave 2026-12-01
    "theorem-library/ba-exp-k"   ; wave 2026-11-26 BA-1126-F
    "theorem-library/ba-exp-l"   ; wave 2026-11-26 BA-1126-F
    "theorem-library/ba-exp-m"   ; wave 2026-11-26 BA-1126-F
    "theorem-library/ba-exp-n"   ; wave 2026-11-26 BA-1126-F
    "theorem-library/ba-exp-o"   ; wave 2026-11-26 BA-1126-F
    "theorem-library/binom-vandermonde"   ; wave 2026-11-26 BA-1126-G
    "theorem-library/ba-sqrt-series"   ; wave 2026-11-26 BA-1126-G
    "structure-library/cg-fd-vocab"   ; WIRE-1129 2026-11-29 CG-FD
    "theorem-library/cgfd-cips"   ; WIRE-1129 2026-11-29 CG-FD
    "theorem-library/cont-dense-cl2"   ; WIRE-1129 2026-11-29 CG-1 (cites operator-algebras and complex-analysis theorems)
    "theorem-library/unitary-op-laws"   ; WIRE-1130 2026-11-30 moved out of cg-rep (CL2-DIRECT finding 2)
    "theorem-library/padded-onb"   ; WIRE-1130 2026-11-30 CHART
    "theorem-library/partial-b9b-separable"   ; PARTIAL-B9b 2026-12-13
    "theorem-library/padded-onb2"   ; WIRE-1130 2026-11-30 CHART
    "structure-library/kl-vocab"   ; KL wave 2026-12-02 KL-HS
    "theorem-library/kl-pd-kernel"   ; KL wave 2026-12-02 KL-HS
    "theorem-library/kl-dini"   ; KL wave 2026-12-02 KL-MERCER (operator-algebras, not measure: cites cont-fns-membership)
    "theorem-library/kl-mercer"   ; KL wave 2026-12-02 KL-MERCER
    "structure-library/kl-kl-vocab"   ; KL wave 2026-12-02 KL-KL
    "theorem-library/kl-kl-process"   ; KL wave 2026-12-02 KL-KL
    "theorem-library/kl-kl-weak"   ; KL wave 2026-12-02 KL-KL
    "theorem-library/kl-kl-y"   ; KL wave 2026-12-02 KL-KL
    "theorem-library/kl-kl-bessel"   ; KL wave 2026-12-02 KL-KL
    "theorem-library/kl-kl-expansion"   ; KL wave 2026-12-02 KL-KL
    "theorem-library/kl-kl-covariance"   ; KL wave 2026-12-02 KL-KL
    "theorem-library/partial-b2a-fa126"   ; PARTIAL-B2a
    "theorem-library/kl-kl-pd"   ; KL wave 2026-12-02 KL-KL
    "theorem-library/kl-kl-iterated"   ; KL wave 2026-12-02 KL-KL
    "theorem-library/kl-pd-limit"   ; KL wave 2026-12-02 KL-CELL
    "theorem-library/kl-deflation"   ; KL wave 2026-12-02 KL-MERCER2
    "theorem-library/kl-mercer-cont"   ; KL wave 2026-12-02 KL-MERCER2
    "theorem-library/kl-diagonal"   ; KL wave 2026-12-02 KL-MERCER2
    "theorem-library/kl-esum-integral"   ; KL wave 2026-12-02 KL-HS2
    "theorem-library/bsa-push"   ; BORELSA 2026-12-02 BORELSA
    "theorem-library/bsa-bridge"   ; BORELSA 2026-12-02 BORELSA
    "theorem-library/bsa-unique"   ; BORELSA 2026-12-02 BORELSA2
    "theorem-library/ftc-improper"   ; FT3 2026-12-07 FT-FTC
    "theorem-library/fcl-l1"   ; FT3 2026-12-07 FT-CL1
    "theorem-library/flb-cfub"   ; FT3 2026-12-07 FT-LEB-B
    "theorem-library/fde-l12"   ; FT3 2026-12-07 FT-DENSE
    "structure-library/fl1-vocab"   ; FT3 2026-12-07 FT-L1
    "theorem-library/fl1-l1"   ; FT3 2026-12-07 FT-L1
    "theorem-library/fd2-ind"   ; FT3 2026-12-07 FT-DENSE2
    "theorem-library/fd2-rn"   ; FT3 2026-12-07 FT-DENSE2
    "theorem-library/fd2-l1"   ; FT3 2026-12-07 FT-DENSE2
    "theorem-library/fd2-tr"   ; FT3 2026-12-07 FT-DENSE2
    "theorem-library/fd2-rl"   ; FT3 2026-12-07 FT-DENSE2
    "structure-library/gf1-vocab"   ; FT3 2026-12-07 GF-1
    "structure-library/do1-vocab"   ; FT3 2026-12-07 DO-1
    "structure-library/diff-ops-vocab"    ; B39 2026-12-14: DIFF-OPS, the differential operators of order at most k
    "structure-library/fmg-gvocab"   ; FT3 2026-12-07 FT-MGAUSS
    "structure-library/cmg-vocab"   ; FT3 2026-12-07 CC-MAT
    "theorem-library/fli-lin"   ; FT3 2026-12-07 FT-LIN
    "theorem-library/fsd-spec"   ; FT3 2026-12-07 SYM-DIAG
    "theorem-library/fmg-mat"   ; FT3 2026-12-07 FT-MGAUSS
    "structure-library/ccm-vocab"   ; FT3 2026-12-07 CC-MULT
    "theorem-library/ccm-graph"   ; FT3 2026-12-07 CC-MULT
    "theorem-library/partial-b17a-esssa"   ; B17a 2026-12-13
    "theorem-library/ccm-spec"   ; FT3 2026-12-07 CC-MULT
    "theorem-library/ccm-meas"   ; FT3 2026-12-07 CC-MULT
    "theorem-library/lp-a"    ; B9A 2026-12-15
    "theorem-library/lp-b"    ; B9A 2026-12-15
    "theorem-library/fd4-fl"   ; FT3 2026-12-07 FT-DENSE4
    "structure-library/fd5-vocab"   ; FT3 2026-12-07 FT-DENSE5
    "structure-library/fga-vocab"   ; FT3 2026-12-07 FT-GAUSS1
    "structure-library/sch-vocab"   ; FT3 2026-12-07 SCH-1
    "theorem-library/mcd-riesz-markov"   ; INTEG-1210 M67
    "theorem-library/mce-riesz-markov-unique"   ; INTEG-1210 M67
    "theorem-library/rn-euclidean"   ; INTEG-1210 M67
    "structure-library/sc-hb-vocab"   ; INTEG-1211 SC-HB
    "structure-library/mhb-vocab"   ; CH10 2026-12-21: Operadores 10.1, measurable Hilbert bundles
    "structure-library/hilbert-dim-vocab"   ; CH10-W3D 2026-12-22: Operadores 10.1, DIM(v), the Hilbert dimension as a term
    "theorem-library/padded-onb-series"   ; CH10-W3D 2026-12-22: moved from mhb-dimension (md3-padded-ip-series, md3-padded-onb-separable)
    "structure-library/mhb-module-vocab"   ; CH10-W3B 2026-12-22: Operadores 10.1, bundles as modules over M(X)
    "structure-library/dint-vocab"   ; CH10-E1 2026-12-23: Operadores 10.2, direct integrals; SECT-ZERO-EXT
    "structure-library/dint-maps-vocab"   ; CH10-D3 2026-12-24: Operadores Prop. 10.11, DINT-PARTITION-MAP
    "structure-library/dint-maps-b-vocab"   ; CH10-D4 2026-12-24: Operadores 10.2, DINT-DENSITY-MAP (Prop. 10.14), DINT-DSUM-SPLIT / DINT-DSUM-MAP (Prop. 10.15)
    "theorem-library/hilbert-dim"   ; CH10-HD 2026-12-21: Operadores 10.1, Hilbert dimension
    "theorem-library/mhb-basics"   ; CH10-B1 2026-12-21: Operadores 10.1, bundle basics
    "theorem-library/mhb-sections"   ; CH10-B1 2026-12-21: Operadores 10.1, section algebra
    "theorem-library/mhb-gram-schmidt"   ; CH10-B2 2026-12-21: Operadores 10.1, measurable Gram-Schmidt
    "theorem-library/mhb-dimension"   ; CH10-B3 2026-12-22: Operadores 10.1, Cor. 10.7, dimension of the fibres
    "theorem-library/mhb-orthoframe"   ; CH10-B4 2026-12-22: Operadores 10.1, orthoframes, Prop. 10.6
    "theorem-library/mhb-dim-fn"   ; CH10-W3D 2026-12-22: Operadores 10.1, DIM(H(x)), the dimension function, Cor. 10.7, Prop. 10.6
    "theorem-library/mhb-constructor"   ; CH10-W3A 2026-12-22: Operadores 10.1, the generated bundle
    "theorem-library/mhb-canonical"   ; CH10-W3A 2026-12-22: Operadores 10.1, canonical bundle, Cor. 10.8, remark (a)
    "theorem-library/mhb-module"   ; CH10-W3B 2026-12-22: Operadores 10.1, the module formulation
    "theorem-library/mhb-module-b"   ; CH10-W3B 2026-12-22: Operadores 10.1, arrows and operator families, measurable operator norm
    "theorem-library/mhb-operations"   ; CH10-W3C 2026-12-22: Operadores 10.1, Ex. 10.5, the remark (b), (c)
    "theorem-library/mhb-operations-b"   ; CH10-W3C 2026-12-22: Operadores 10.1, Ex. 10.5 direct sum, the example of the remark (c)
    "theorem-library/mhb-zero-ext"   ; CH10-E1 2026-12-23: Operadores 10.2, the zero extension of a partial section
    "theorem-library/dint-space"   ; CH10-D1A 2026-12-23: Operadores 10.2, L^2_mu(H(*)), the a.e. classes, the inner product space
    "theorem-library/form-quotient-hilbert"   ; CH10-D1B 2026-12-23: the quotient of a complete PSD form is a Hilbert space
    "theorem-library/dint-complete"   ; CH10-D1B 2026-12-23: Operadores 10.2, dominated convergence for sections
    "theorem-library/dint-complete-b"   ; CH10-D1C 2026-12-23: Operadores 10.2, the Riesz-Fischer theorem for sections
    "theorem-library/dint-ops"   ; CH10-D2 2026-12-23: Operadores 10.2, DINT-OP, M = DINT-MULT (Def. 10.9), Cor. 10.13 basic measure
    "theorem-library/dint-hilbert"   ; CH10-D2 2026-12-23: Operadores 10.2, L^2_mu(H(*)) is a Hilbert space; M(f) adjoint; M a *-homomorphism
    "theorem-library/dint-functor"   ; CH10-D2 2026-12-23: Operadores 10.2, Prop. 10.10, functoriality of DINT-OP, (10.3)
    "theorem-library/dint-partition"   ; CH10-D3 2026-12-24: Operadores Cor. 10.13, the spectral-measure clause, M a spectral homomorphism; Prop. 10.11, the partition map
    "theorem-library/dint-density"   ; CH10-D4 2026-12-24: Operadores 10.2, Prop. 10.14, change of measure by a Radon-Nikodym density
    "theorem-library/dint-dsum"   ; CH10-D4 2026-12-24: Operadores 10.2, Prop. 10.15, L^2_mu of a countable direct sum of bundles is the direct sum of the L^2_mu; W unitary; the diagram (10.6)
    "structure-library/unitary-ops-vocab"   ; E0 2026-12-23 (D-0): UNITARY-OPS, moved from cg-rep-vocab
    "theorem-library/unitary-operators"   ; E0 2026-12-23 (D-0): unitary-operator laws, moved from cg-rep, cl2-direct, sob1c-glue, uconj, th8-ops, partial-b9b-linear-change
    "structure-library/cl2-direct-vocab"   ; WIRE-1130 2026-11-30 CL2-DIRECT; REASSIGNED from compact-groups by E0 2026-12-23 (D-0): HAAR-L2D moved out to haar-l2d-vocab, CL2D-MULT-OP moved in from sc2m-vocab
    "theorem-library/cl2-direct"   ; WIRE-1130 2026-11-30 CL2-DIRECT; REASSIGNED from compact-groups by E0 2026-12-23 (D-0): the Haar part moved out to haar-l2d, unitary-op-dist to unitary-operators
    "theorem-library/cl2d-mult-op"   ; E0 2026-12-23 (D-0): cl2d-choice-rep (from uconj), cl2d-mult-op-unfold (from sc2m-scales)
    "theorem-library/bmeas-space"   ; INTEG-1211 FNSPACE 2026-12-10; REASSIGNED from compact-groups by E0 2026-12-23 (D-0): its citations of cl2-direct and cc-unif-cauchy-limit are operator-algebras / analysis now
    "structure-library/partial-b17a-vocab"   ; B17a 2026-12-13; REASSIGNED from compact-groups by E0 2026-12-23 (D-0): IS-WEAKLY-MEASURABLE, CARLEMAN-DOM, CARLEMAN-OP are general
    ))

(library compact-groups
  (title "Compact Groups")
  (about "Compact metric groups and their Haar measure: the left and right translates of a set, the Haar probability measure from the Haar integral by Riesz-Markov, its uniqueness and invariance, change of variables under translation, and the space L^2 of the Haar measure, also as classes of complex functions (unitarily equivalent to the pair model); the left regular representation and the convolution operators of the Peter-Weyl proof; unitary representations of a compact metric group, their invariant subspaces, subrepresentations, intertwiners, matrix coefficients, characters and the basic constructions, the averaging projection, Schur's lemma and the orthogonality relations (F. J. Thayer, Compact Groups and their Representations, notes; chapter 1, section 4, chapter 2, section 2, and chapter 3).")
  (imports operator-algebras)
  (files
    "structure-library/cg-rep-vocab"   ; WIRE-1129B 2026-11-29 CG-REP
    "theorem-library/cg-rep"   ; WIRE-1129B 2026-11-29 CG-REP
    "structure-library/cg-haar-vocab"   ; WIRE-1129 2026-11-29 CG-1
    "theorem-library/cg-haar"   ; WIRE-1129 2026-11-29 CG-1
    "structure-library/haar-l2d-vocab"   ; E0 2026-12-23 (D-0): HAAR-L2D, moved from cl2-direct-vocab (now operator-algebras)
    "theorem-library/haar-l2d"   ; E0 2026-12-23 (D-0): the Haar part of cl2-direct (cites cg-haar: haar-l2-unfold, haar-measure-finite)
    "theorem-library/lp-d"    ; B9A 2026-12-15
    "structure-library/cg-orth-vocab"   ; WIRE-1130 2026-11-30 CG-ORTH
    "theorem-library/cg-orth"   ; WIRE-1130 2026-11-30 CG-ORTH
    "theorem-library/cg-orth2"   ; WIRE-1130 2026-11-30 CG-ORTH
    "theorem-library/cg-char-dim"   ; WIRE-1130 2026-11-30 CHART
    "structure-library/cg-pw-vocab"   ; WIRE-1130 2026-11-30 CG-PW
    "theorem-library/cg-pw"   ; WIRE-1130 2026-11-30 CG-PW
    "theorem-library/cg-pw2"   ; WIRE-1130 2026-11-30 CG-PW
    "theorem-library/kfc-compact"   ; 2026-12-01 KF-COMPACT
    "structure-library/uconj-vocab"   ; 2026-12-01 UCONJ
    "theorem-library/uconj"   ; 2026-12-01 UCONJ
    "theorem-library/kl-kernel-positive"   ; KL wave 2026-12-02 KL-HS
    "theorem-library/kl-mercer-a"   ; KL wave 2026-12-02 KL-MERCER
    "theorem-library/kl-cell"   ; KL wave 2026-12-02 KL-CELL
    "theorem-library/kl-rank-one"   ; KL wave 2026-12-02 KL-MERCER2
    "theorem-library/kl-mercer-c"   ; KL wave 2026-12-02 KL-MERCER2
    "theorem-library/kl-mercer-pd"   ; KL wave 2026-12-02 KL-MERCER2
    "theorem-library/kl-mercer-assembly"   ; KL wave 2026-12-02 KL-MERCER2
    "theorem-library/kl-kernel-hs"   ; KL wave 2026-12-02 KL-HS2
    "theorem-library/kl-kernel-expansion"   ; KL wave 2026-12-02 KL-341
    "theorem-library/kl-kernel-expansion-b"   ; KL wave 2026-12-02 KL-341
    "theorem-library/kl-hs-surjective"   ; KL-HS4F 2026-12-12
    "theorem-library/kl-hs-surjective-b"   ; KL-HS4F
    "theorem-library/kl-hs-surjective-c"   ; KL-HS4F
    "theorem-library/kl-mercer-tools"   ; KL wave 2026-12-02 KL-DIAG
    "theorem-library/kl-cell2"   ; KL wave 2026-12-02 KL-DIAG
    "theorem-library/kl-mercer-form"   ; KL wave 2026-12-02 KL-DIAG
    "theorem-library/kl-mercer-shift"   ; KL wave 2026-12-02 KL-DIAG
    "theorem-library/kl-mercer-diag"   ; KL wave 2026-12-02 KL-DIAG
    "theorem-library/kl-rsum"   ; KL wave 2026-12-03 KL-RSUM2
    "theorem-library/kl-bridge-a"   ; KL wave 2026-12-03 KL-BRIDGE
    "theorem-library/kl-bridge-b"   ; KL wave 2026-12-03 KL-BRIDGE
    "theorem-library/kl-bridge-c"   ; KL wave 2026-12-03 KL-BRIDGE
    "theorem-library/kl-fin-zero"   ; FT3 2026-12-07 KL-FIN
    "theorem-library/kl-fin-mercer"   ; FT3 2026-12-07 KL-FIN
    "theorem-library/kl-fin-kl"   ; FT3 2026-12-07 KL-FIN
    "theorem-library/kl-fin-bridge"   ; FT3 2026-12-07 KL-FIN
    "theorem-library/fcl-cl2d"   ; FT3 2026-12-07 FT-CL1
    "theorem-library/fpt-part"   ; FT3 2026-12-07 FT-PART
    "theorem-library/fbu-rn"   ; FT3 2026-12-07 FT-BUMP
    "theorem-library/fb2-rn"   ; FT3 2026-12-07 FT-BUMP2
    "theorem-library/fb3-sum"   ; FT3 2026-12-07 FT-BUMP3
    "theorem-library/fb3-pou"   ; FT3 2026-12-07 FT-BUMP3
    "theorem-library/fb4-split"   ; FT3 2026-12-07 FT-BUMP4
    "theorem-library/fb4-lf"   ; FT3 2026-12-07 FT-BUMP4
    "theorem-library/gf1-split"   ; FT3 2026-12-07 GF-1
    "theorem-library/gf1-loc"   ; FT3 2026-12-07 GF-1
    "theorem-library/gf1-gen"   ; FT3 2026-12-07 GF-1
    "theorem-library/fp2-part2"   ; FT3 2026-12-07 FT-PART2
    "theorem-library/do1-diffop"   ; FT3 2026-12-07 DO-1
    "theorem-library/partial-b12-lfpu"   ; PARTIAL-B12 2026-12-13
    "theorem-library/d1b-diffop"   ; FT3 2026-12-07 DO-1B
    "theorem-library/fp2-mipow"   ; FT3 2026-12-07 FT-PART2
    "theorem-library/partial-b2b-mipow"   ; PARTIAL-B2b 2026-12-12
    "theorem-library/fp3-part3"   ; FT3 2026-12-07 FT-PART3
    "theorem-library/fp4-part4"   ; FT3 2026-12-07 FT-PART4
    "theorem-library/fp5-part5"   ; FT3 2026-12-07 FT-PART5
    "structure-library/d1c-vocab"   ; FT3 2026-12-07 DO-1C
    "theorem-library/d1c-l2"   ; FT3 2026-12-07 DO-1C
    "theorem-library/partial-b2b-diffop"   ; PARTIAL-B2b 2026-12-12
    "theorem-library/ccm-uspec"   ; FT3 2026-12-07 CC-MULT
    "structure-library/ccm-mult-vocab"   ; FT3 2026-12-07 CC-MULT
    "theorem-library/ccm-mult"   ; FT3 2026-12-07 CC-MULT
    "theorem-library/partial-b2b-tgraph"   ; PARTIAL-B2b 2026-12-12
    "structure-library/cc1-vocab"   ; FT3 2026-12-07 CC-1
    "theorem-library/cc1-ess"   ; FT3 2026-12-07 CC-1
    "theorem-library/fd3-conv"   ; FT3 2026-12-07 FT-DENSE3
    "theorem-library/fd4-test"   ; FT3 2026-12-07 FT-DENSE4
    "theorem-library/fd4-gfl"   ; FT3 2026-12-07 FT-DENSE4
    "theorem-library/partial-b12-dirac"   ; PARTIAL-B12 2026-12-13
    "theorem-library/fd5-dense"   ; FT3 2026-12-07 FT-DENSE5
    "theorem-library/fga-cauchy"   ; FT3 2026-12-07 FT-GAUSS1
    "theorem-library/fga-laplace"   ; FT3 2026-12-07 FT-GAUSS1
    "theorem-library/fan-anal"   ; FT3 2026-12-07 FT-ANAL
    "theorem-library/fjm-gauss"   ; FT3 2026-12-07 FT-JMEAS
    "theorem-library/fg2-one"   ; FT3 2026-12-07 FT-GAUSS2
    "theorem-library/fg2-rn"   ; FT3 2026-12-07 FT-GAUSS2
    "theorem-library/fg2-zhol"   ; FT3 2026-12-07 FT-GAUSS2
    "theorem-library/fg2-vcont"   ; FT3 2026-12-07 FT-GAUSS2
    "theorem-library/cmg-diag"   ; FT3 2026-12-07 CC-MAT
    "theorem-library/csq-fi45"   ; FT3 2026-12-07 CC-SQRT
    "theorem-library/flb2-l1b"   ; FT3 2026-12-07 FT-L1B
    "theorem-library/partial-b2b-gauss"   ; PARTIAL-B2b 2026-12-12
    "theorem-library/fmg-gauss"   ; FT3 2026-12-07 FT-MGAUSS
    "theorem-library/cmg-hplus"   ; FT3 2026-12-07 CC-MAT
    "theorem-library/sch-basic"   ; FT3 2026-12-07 SCH-1
    "theorem-library/sch-l1"   ; FT3 2026-12-07 SCH-1
    "theorem-library/sch-l2"   ; FT3 2026-12-07 SCH-1
    "theorem-library/sc2-deriv"   ; FT3 2026-12-07 SCH-2
    "theorem-library/partial-b2b2-diffalg"   ; PARTIAL-B2b2 2026-12-13
    "theorem-library/partial-b2b2-cm"   ; PARTIAL-B2b2
    "theorem-library/partial-b2b2-cmop"   ; PARTIAL-B2b2
    "theorem-library/sc2-gclass"   ; FT3 2026-12-07 SCH-2
    "theorem-library/sc2-gauss"   ; FT3 2026-12-07 SCH-2
    "theorem-library/sc2-frechet"   ; FT3 2026-12-07 SCH-2
    "theorem-library/sch-test"   ; FT3 2026-12-07 SCH-1
    "theorem-library/sc3-a"   ; FT3 2026-12-07 SCH-3
    "theorem-library/fpl-inv"   ; FT3 2026-12-07 FT-PL
    "theorem-library/fex-mgauss-lp"   ; FT3 2026-12-07 FT-EX
    "theorem-library/fex-ex72"   ; FT3 2026-12-07 FT-EX
    "theorem-library/sc4-a"   ; FT3 2026-12-07 SCH-4
    "theorem-library/fp2l-hilb"   ; FT3 2026-12-07 FT-PL2
    "theorem-library/c1b-cc"   ; FT3 2026-12-07 CC-1B
    "theorem-library/fp3l-pl"   ; FT3 2026-12-07 FT-PL3
    "theorem-library/c1c-cc"   ; FT3 2026-12-07 CC-1C
    "theorem-library/c1d-cc"   ; FT3 2026-12-07 CC-1D
    "theorem-library/c1e-cc"   ; FT3 2026-12-07 CC-1E
    "theorem-library/c1f-cc"   ; FT3 2026-12-07 CC-1F
    "theorem-library/sc5-a"   ; FT3 2026-12-07 SCH-5
    "theorem-library/fx2-a"   ; FT3 2026-12-07 FT-EX2
    "theorem-library/fx2-b"   ; FT3 2026-12-07 FT-EX2
    "theorem-library/fx3-mono"   ; FT3 2026-12-07 FT-EX3
    "structure-library/mmn-haar-top-vocab"   ; INTEG-1210 M67
    "theorem-library/mmn-haar-groups"   ; INTEG-1210 M67
    "theorem-library/sch-cont"   ; INTEG-1211 SCH-CONT
    "theorem-library/ca8-normal-series-integral"   ; B33 2026-12-14
    "theorem-library/ca8-fourier-telescoping"   ; B33 2026-12-14
    "theorem-library/ca8-lattice-step-function"   ; B33 2026-12-14
    "theorem-library/ca8-lattice-cells"   ; B35 2026-12-14
    "theorem-library/ca8-schwartz-lattice"   ; B35 2026-12-14
    "theorem-library/ca8-poisson-summation"   ; B35 2026-12-14
    "theorem-library/ca8-theta-functional-equation"   ; B37 2026-12-14
    "structure-library/pb15-vocab"   ; PARTIAL-B15 2026-12-13
    "theorem-library/partial-b15-ckspaces"   ; PARTIAL-B15 2026-12-13
    "theorem-library/th8-ops"   ; INTEG-1211 SC-OPS
    "theorem-library/sc-hb"   ; INTEG-1211 SC-HB
    "structure-library/sc2m-vocab"   ; INTEG-1211 SC-2M
    "theorem-library/sc2m-scales"   ; INTEG-1211 SC-2M
    "theorem-library/sc2m-midpoint"   ; INTEG-1211 SC-2M
    "theorem-library/sc2m-interp"   ; INTEG-1211 SC-2M-B + SC-2M-C
    "theorem-library/partial-b17b-gram-unitary"   ; B17b 2026-12-13
    "theorem-library/partial-b17b-gns-uniqueness"   ; B17b 2026-12-13
    "theorem-library/partial-b17b-polar-decomposition"   ; B17b 2026-12-13
    "theorem-library/partial-b17b-bounded-functionals"   ; B17b 2026-12-13
    "theorem-library/partial-b17b-ultraweak-topology"   ; B17b 2026-12-13
    "theorem-library/partial-b17b-ultraweak-dual"   ; B17b 2026-12-13
    "theorem-library/partial-b17b-trace-functionals"   ; B17b 2026-12-13
    "theorem-library/partial-b18-trace-norm"   ; B18 2026-12-13
    "theorem-library/partial-b18-spaces"   ; B18 2026-12-13
    "theorem-library/partial-b18-compact-dual"   ; B18 2026-12-13
    "theorem-library/partial-b18-predual"   ; B18 2026-12-13
    "structure-library/sob1a-vocab"   ; INTEG-1211 SOB-1A
    "theorem-library/sob1a-sobolev"   ; INTEG-1211 SOB-1A
    "theorem-library/sob1b-glue"   ; INTEG-1211 SOB-1B
    "theorem-library/partial-b17a-carleman"   ; B17a 2026-12-13
    "theorem-library/partial-b12-mollify"   ; PARTIAL-B12 2026-12-13
    "theorem-library/sob1b-density"   ; INTEG-1211 SOB-1B
    "theorem-library/partial-b2b-fderiv"   ; PARTIAL-B2b 2026-12-12
    "theorem-library/partial-b2b-mercer"   ; PARTIAL-B2b 2026-12-12
    "theorem-library/partial-b2b2-mercer"   ; PARTIAL-B2b2: th-main 3.23 (b), (e), any rank
    "theorem-library/partial-b2b2-mercer-pd"   ; PARTIAL-B2b2 2026-12-13
    "theorem-library/partial-b2b2-mercer-supp"   ; PARTIAL-B2b2 2026-12-13
    "structure-library/sob1c-vocab"   ; INTEG-1211 SOB-1C
    "theorem-library/sob1c-glue"   ; INTEG-1211 SOB-1C
    "theorem-library/sob1c-sobolev"   ; INTEG-1211 SOB-1C
    "structure-library/sob1d-vocab"   ; INTEG-1211 SOB-1D
    "theorem-library/sob1d-glue"   ; INTEG-1211 SOB-1D
    "theorem-library/sob1d-sobolev"   ; INTEG-1211 SOB-1D
    "theorem-library/kl-hs-surjective-d"   ; KL-HS4F: th-main 3.40 (iv)
    "theorem-library/kl-hs-sigma-finite"   ; KL-HS4F 2026-12-13: th-main 3.40, 3.41 without separability
    "theorem-library/partial-b9b-kernel-op"   ; PARTIAL-B9b 2026-12-13
    "theorem-library/kl-hs-sigma-finite-b"   ; KL-HS4F 2026-12-13: th-main 3.40, 3.41 without separability
    "theorem-library/kl-hs-sigma-finite-c"   ; KL-HS4F 2026-12-13: th-main 3.40, 3.41 without separability
    "theorem-library/kl-hs-sigma-finite-d"   ; KL-HS4F 2026-12-13: th-main 3.40, 3.41 without separability
    "theorem-library/kl-kernel-expansion-sigma-finite"   ; KL-HS4F 2026-12-13: th-main 3.40, 3.41 without separability
    "structure-library/sob2-vocab"   ; SOB-2
    "theorem-library/sob2-sobolev"   ; SOB-2
    "theorem-library/sob2b-sobolev"   ; SOB-2B 2026-12-13: th-main 8.15, 8.16
    "theorem-library/partial-b9b-linear-change"   ; PARTIAL-B9b 2026-12-13
    "theorem-library/partial-b9b-sobolev"   ; PARTIAL-B9b 2026-12-13
    "structure-library/sob-4a-vocab"   ; SOB-4A
    "theorem-library/sob-4a-sobolev"   ; SOB-4A
    "structure-library/sob3-vocab"   ; SOB-3: ITER-PARTIAL, CBK-FNS, CBK-NORM, CBK-SPACE
    "theorem-library/sob3-sobolev"   ; SOB-3: th-main 8.17, 8.18, 8.19, Ex 8.3, Ex 8.5; C^p_b(R^n) is a Banach space
    "structure-library/sob-4b-vocab"   ; SOB-4B
    "theorem-library/sob-4b-sobolev"   ; SOB-4B: th-main Ex 8.6 (a)-(g)
    "theorem-library/cg-pw3"   ; 2026-12-12 CG-PW3
    "theorem-library/cg-pw4"   ; 2026-12-12 CG-PW4
    "theorem-library/partial-b20-functionals-below"   ; B20 2026-12-13
    "theorem-library/partial-b20-irreducible-representations"   ; B20 2026-12-13
    "theorem-library/partial-b20-positive-extension"   ; B20 2026-12-13
    "theorem-library/partial-b20-norming-states"   ; B20 2026-12-13
    "theorem-library/partial-b20-gelfand-naimark"   ; B20 2026-12-13
    "theorem-library/partial-b20-subalgebra-extension"   ; B20 2026-12-13
    "theorem-library/partial-b20-radical"   ; B20 2026-12-13
    "theorem-library/partial-b27-representation-extension"   ; B27 2026-12-13
    "theorem-library/partial-b27-state-space-embedding"   ; B27 2026-12-13
    "theorem-library/cg-pw5"   ; 2026-12-12 CG-PW5
    "theorem-library/cg-char"   ; 2026-12-12 CG-CHAR
    "theorem-library/partial-b11-hplus"   ; PARTIAL-B11 2026-12-13
    "theorem-library/partial-b11-weighted"   ; PARTIAL-B11 2026-12-13
    "structure-library/cg-dual-vocab"    ; B24 2026-12-13: CHARACTER-FUNCTIONS, DUAL-OBJECT
    "theorem-library/partial-b24-finite-dim-traces"    ; B24 2026-12-13: compact-groups 3.7 (1), (4), (5)
    "theorem-library/partial-b24-hs-product-representations"    ; B24 2026-12-13: compact-groups 3.7 (2), (3)
    "theorem-library/partial-b24-character-functions"    ; B24 2026-12-13: compact-groups 3.7, 3.8, 3.13
    "theorem-library/partial-b24-irreducibility-by-character"    ; B24 2026-12-13: compact-groups 3.39
    "structure-library/cg-character-vocab"    ; B25 2026-12-13: IS-CONTINUOUS-CHARACTER, CONTINUOUS-CHARACTERS
    "theorem-library/partial-b25-hilbert-sum-traces"    ; B25 2026-12-13: compact-groups 3.34, the trace on a Hilbert sum
    "theorem-library/partial-b25-character-multiplicities"    ; B25 2026-12-13: compact-groups 3.34
    "theorem-library/partial-b25-equal-characters"    ; B25 2026-12-13: compact-groups 3.35
    "structure-library/wigner-vocab"    ; B46 2026-12-15: rays, P(H), quantum and phase automorphisms
    "theorem-library/wigner-real-parts-dichotomy"    ; B46 2026-12-15: maps preserving real parts and moduli of inner products
    "theorem-library/projective-space-rays"    ; B46 2026-12-15: rays, P(H), the overlap of two points
    "theorem-library/wigner-hyperplane-map"    ; B46 2026-12-15: Wigner: the map on the hyperplane
    "theorem-library/wigner-hyperplane-extension"    ; B46 2026-12-15: Wigner: the extension to the whole space
    "theorem-library/linear-or-antilinear-isometries"    ; B46 2026-12-15: linear or antilinear isometries, uniqueness up to a phase
    "theorem-library/wigner-theorem"    ; B46 2026-12-15: RKHS 5.33 5.37-5.39, Operadores 9.26
    "theorem-library/partial-b25-subrepresentations-of-multiples"    ; B25 2026-12-13: compact-groups 3.36
    "theorem-library/partial-b25-abelian-group-characters"    ; B25 2026-12-13: compact-groups 3.21, 3.22
    "theorem-library/partial-b25-separating-characters"    ; B25 2026-12-13: compact-groups 3.23
    "structure-library/cg-primary-vocab"    ; B28 2026-12-14: IRREDUCIBLE-SUBSPACES, PRIMARY-COMPONENT
    "theorem-library/partial-b28-primary-decomposition"    ; B28 2026-12-14: compact-groups 3.38
    "structure-library/cg-class-function-vocab"    ; B30 2026-12-14: L2-CLASS-FUNCTIONS
    "theorem-library/partial-b30-class-function-operators"    ; B30 2026-12-14: for compact-groups 3.42
    "theorem-library/partial-b30-class-function-coefficients"    ; B30 2026-12-14: for compact-groups 3.42
    "theorem-library/partial-b30-characters-span-class-functions"    ; B30 2026-12-14: compact-groups 3.42
    "structure-library/cg-product-vocab"    ; B32 2026-12-14: METRIC-GROUP-PROD, UREP-OUTER-TENSOR
    "theorem-library/partial-b32-product-metric-groups"    ; B32 2026-12-14: for compact-groups 3.40, 3.41
    "theorem-library/partial-b32-representations-of-product-groups"    ; B32 2026-12-14: for compact-groups 3.40, 3.41
    "theorem-library/partial-b32-haar-integral-of-product-groups"    ; B32 2026-12-14: for compact-groups 3.40
    "theorem-library/partial-b32-outer-tensor-products"    ; B32 2026-12-14: compact-groups 3.40, 3.41
    "structure-library/cg-duality-vocab"    ; B34 2026-12-14: DUAL-GROUP, EVALUATION-MAP, DUAL-HOM
    "theorem-library/partial-b34-character-groups"    ; B34 2026-12-14: for compact-groups 3.26, 3.31
    "theorem-library/partial-b34-dual-group-topology"    ; B34 2026-12-14: for compact-groups 3.26, 3.31
    "theorem-library/partial-b34-discrete-group-duality"    ; B34 2026-12-14: compact-groups 3.26
    "theorem-library/partial-b34-compact-group-characters"    ; B34 2026-12-14: for compact-groups 3.31
    "theorem-library/partial-b34-double-dual-naturality"    ; B34 2026-12-14: compact-groups 3.31
    "theorem-library/partial-b36-closed-subgroups-and-characters"    ; B36 2026-12-14: for compact-groups 3.29
    "theorem-library/partial-b36-compact-abelian-group-duality"    ; B36 2026-12-14: compact-groups 3.29
    "structure-library/cg-unitary-vocab"    ; B36 2026-12-14: UNITARY-METRIC-GROUP
    "theorem-library/partial-b36-unitary-metric-group"    ; B36 2026-12-14: towards compact-groups 2.9
    "theorem-library/cg-partial"   ; 2026-12-12 CG-PARTIAL
    "theorem-library/partial-b13-weak"   ; PARTIAL-B13 2026-12-13
    "theorem-library/partial-b19-seminorm-topologies"   ; B19 2026-12-13
    "theorem-library/partial-b19-ultrastrong"   ; B19 2026-12-13
    "theorem-library/partial-b19-ultrastrong-dual"   ; B19 2026-12-13
    "theorem-library/partial-b19-hs-seminorms"   ; B19 2026-12-13
    "theorem-library/partial-b19-bounded-sets"   ; B19 2026-12-13
    "theorem-library/complex-measure-convergence"    ; B45 2026-12-15: dominated and bounded convergence for complex measures
    "theorem-library/spectral-wot-convergence"    ; B45 2026-12-15: banach-algebras 5.12
    "structure-library/partial-b13-vocab"   ; PARTIAL-B13 2026-12-13
    "theorem-library/partial-b13-nets"   ; PARTIAL-B13 2026-12-13
    "theorem-library/partial-b13-ascoli"   ; PARTIAL-B13 2026-12-13
    "structure-library/pb15b-vocab"   ; PARTIAL-B15b 2026-12-13
    "theorem-library/partial-b15b-h2-loc"   ; PARTIAL-B15b 2026-12-13
    "theorem-library/coulomb-potential"    ; B48d 2026-12-15: Operadores 9.31
    "structure-library/pb14-vocab"   ; PARTIAL-B14 2026-12-13
    "theorem-library/partial-b14-fspaces"   ; PARTIAL-B14 2026-12-13
    "theorem-library/real-wigner-theorem"    ; B48 2026-12-15: RKHS 5.40, Wigner's theorem over R
    "structure-library/kato-rellich-vocab"    ; B48 2026-12-15: GRAPH-PLUS, IS-GRAPH-BOUND, linear and symmetric operators on a domain
    "theorem-library/kato-rellich"    ; B48 2026-12-15: Operadores 9.27 (i), Kato-Rellich
    "structure-library/relative-bound-vocab"    ; B48b 2026-12-15: the relative bound N_A(B)
    "theorem-library/kato-rellich-ess"    ; B48b 2026-12-15: Operadores 9.27, Kato-Rellich
    "theorem-library/scale-relative-bound"    ; B48b 2026-12-15: Operadores 9.28 for a multiplication operator
    "structure-library/l2-linf-vocab"    ; B48c 2026-12-15: the functions of L^2 + L^inf
    "structure-library/schroedinger-vocab"    ; B48c 2026-12-15: - Laplacian on L^2(R^n), M(b) on a domain
    "theorem-library/l2-linf-multiplication"    ; B48c 2026-12-15: multiplication by a function of L^2 + L^inf
    "theorem-library/sobolev-l2-linf-multiplication"    ; B48c 2026-12-15: Operadores 9.30
    "theorem-library/schroedinger-operator"    ; B48c 2026-12-15: Operadores 9.29
    "structure-library/sobolev-loc-vocab"    ; B48d 2026-12-15: H^s_loc(u) and its seminorms
    "theorem-library/sobolev-loc"    ; B48d 2026-12-15: steps of Operadores 8.39
    "theorem-library/sobolev-loc-frechet"    ; B48e 2026-12-15: Operadores 8.39
    "structure-library/ck-loc-vocab"    ; B48f 2026-12-15: the seminorms of C^p(u)
    "theorem-library/ck-loc-frechet"    ; B48f 2026-12-15: Operadores 8.40, 8.41
    "theorem-library/sobolev-loc-embedding"    ; B48f 2026-12-15: Operadores 8.42
    "theorem-library/diff-ops-commutator"    ; B39 2026-12-14: th-main Lemma 6.9, PQ = QP + R
    "structure-library/elliptic-vocab"    ; B49 2026-12-15: operators of order k on the Sobolev spaces
    "theorem-library/test-op-algebra"    ; B49 2026-12-15: finite sums and commutators of operators on test functions
    "theorem-library/sobolev-order-ops"    ; B49 2026-12-15: preparation of Operadores sec. 9.1
    "structure-library/elliptic-op-vocab"    ; B49b 2026-12-15: strictly elliptic and coercive operators
    "theorem-library/sobolev-pairing"    ; B49b 2026-12-15: the pairing of H^-1 with H^1
    "theorem-library/coercive-operators"    ; B49b 2026-12-15: Operadores 9.6
    "theorem-library/elliptic-garding"    ; B49b 2026-12-15: Operadores 9.4
    "theorem-library/lax-milgram"   ; B49c 2026-12-15
    "theorem-library/elliptic-shift-estimates"   ; B49c 2026-12-15
    "theorem-library/elliptic-regularity"   ; B49c 2026-12-15
    "structure-library/elliptic-local-vocab"   ; B50 2026-12-15
    "theorem-library/second-order-commutator"   ; B50 2026-12-15
    "theorem-library/elliptic-cutoff-regularity"   ; B50 2026-12-15
    "theorem-library/elliptic-compact-bound"   ; B50b 2026-12-15
    "theorem-library/elliptic-cutoff-operator"   ; B50b 2026-12-15
    "theorem-library/elliptic-local-regularity"   ; B50b 2026-12-15
    "theorem-library/elliptic-formal-adjoint"   ; ADJ 2026-12-18
    "theorem-library/elliptic-weyl-lemma"   ; CH9 2026-12-19
    "theorem-library/elliptic-l2-regularity"   ; CH9 2026-12-19
    "structure-library/heat-vocab"   ; HEAT 2026-12-19
    "theorem-library/heat-equation"   ; HEAT 2026-12-19
    "theorem-library/heat-regularity"   ; HEAT2 2026-12-20
    "theorem-library/partial-local"   ; HEAT3 2026-12-21
    "theorem-library/heat-joint"   ; HEAT3 2026-12-21
    "theorem-library/sing-support-smooth-shift"    ; B39 2026-12-14: th-main Ex 6.3 (c)
    "theorem-library/unitary-test-extension"    ; B39 2026-12-14: th-main Ex 6.4 (a)
    "theorem-library/power-of-coordinate-smooth"    ; B42 2026-12-14
    "theorem-library/abs-power-integrable"    ; B44 2026-12-14: abs(t)^al, al > -1, is locally integrable (th-main Ex 6.3 (b))
    "theorem-library/sing-support-abs-power"    ; B44 2026-12-14: th-main Exercicio 6.3 (b)
    "theorem-library/simple-dense-l2"    ; B9A 2026-12-15
    "theorem-library/cc-dense-l2"    ; B9A2 2026-12-15
    "theorem-library/measure-algebra"    ; B9A2 2026-12-15
    "theorem-library/l2-separable"    ; B9A2 2026-12-15
    "theorem-library/pd-kernel-states"    ; B9A3 2026-12-15
    "theorem-library/l2-pd-kernel-positive"    ; B9A3 2026-12-15
    "structure-library/cg-seq-product-vocab"    ; B38 2026-12-14: METRIC-GROUP-SEQ-PROD, the countable product
    "theorem-library/partial-b38-finite-dimensional-norm-continuity"    ; B38 2026-12-14: for compact-groups 2.9
    "theorem-library/partial-b38-product-of-metric-groups"    ; B38 2026-12-14: for compact-groups 2.9
    "theorem-library/partial-b38-separating-subspaces"    ; B38 2026-12-14: for compact-groups 2.9
    "theorem-library/partial-b38-compact-group-embedding"    ; B38 2026-12-14: compact-groups 2.9
    "theorem-library/partial-b23-resolvent-approximation"   ; B23 2026-12-13
    "theorem-library/partial-b23-strong-approximation"   ; B23 2026-12-13
    "theorem-library/partial-b23-kaplansky"   ; B23 2026-12-13
    "theorem-library/partial-b29-bounded-transform"   ; B29 2026-12-14
    "theorem-library/partial-b29-abs-graph"   ; B29 2026-12-14
    ))

(library strand
  (title "Strand Spaces")
  (about "Messages as tokens, lists and encryptions; strands, strand spaces, nodes and the two node relations; bundles and causal precedence; origination and entry points; the adversary and the bound on what it can originate.")
  (imports core)
  (files
    "structure-library/strand-messages"
    "theorem-library/strand-messages-laws"
    "structure-library/strand-spaces"
    "theorem-library/strand-space-laws"
    "structure-library/strand-adversary"
    "theorem-library/strand-adversary-bound"
    "structure-library/nsl"
    "theorem-library/nsl"
  
    "structure-library/strand-ideals"   ; wave 2026-10-26/27
    "theorem-library/strand-ideals-laws"   ; wave 2026-10-26/27
    "structure-library/nso"   ; wave 2026-10-26/27
    "structure-library/flat-regular"   ; wave 2026-10-26/27
    "theorem-library/flat-regular-laws"   ; wave 2026-10-26/27
    "theorem-library/nso-laws"   ; wave 2026-10-26/27
    "structure-library/strand-honesty"   ; wave 2026-10-26/27
    "theorem-library/strand-honesty-laws"   ; wave 2026-10-26/27
    "structure-library/otway-rees"   ; wave 2026-10-26/27
    "theorem-library/otway-rees-laws"   ; wave 2026-10-26/27
    "theorem-library/strand-tokens-nn"   ; wave 2026-10-26/27
    "structure-library/or-missing-guarantee-instance"   ; wave 2026-10-26/27
    "theorem-library/or-missing-guarantee"   ; wave 2026-10-26/27
    "structure-library/fb-strand-vocab"    ; FB wave 2026-12-01
    "theorem-library/fb-strand-or"    ; FB wave 2026-12-01
    "theorem-library/fb-strand-nsl"    ; FB wave 2026-12-01
    ))

(library meta
  (title "The Kernel Encoded")
  (about "Expressions of the VNB language encoded as sets (syntax, free variables, substitution, rank); the core calculus as an inductively defined set DERIVABLE(T) of sequents; contextual rewriting and the rewriting rules as admissible rules of the core; the induction rules and the definedness clauses of the kernel against the core (K2, docs/meta-k2-admissibility-2026-10-08.md).")
  (imports core)
  (files
    "structure-library/meta-syntax"
    "theorem-library/meta-syntax-laws"
    "structure-library/meta-core"
    "theorem-library/meta-core-laws"
    "structure-library/meta-cr"
    "theorem-library/meta-cr-laws"
    "structure-library/meta-ind"
    "structure-library/meta-def"
    "theorem-library/meta-ind-laws"
    "theorem-library/meta-def-laws"
    "structure-library/meta-nbg"
    "theorem-library/meta-nbg-laws"
  ))

(library geometry
  (title "Ordered Geometry")
  (about "Ordered geometry on a betweenness relation (Hilbert's order axioms, after an IMPS formalization): the collinearity calculus; the line through two points and the line as a maximal collinear set, and their equivalence; the road to the Sylvester-Gallai theorem.")
  (imports core)
  (files
    "structure-library/ordered-geometry"
    "theorem-library/og-foundations"
    "theorem-library/og-order"
    "theorem-library/og-connecting"
    "theorem-library/og-sylvester"
  ))

;;; files whose theorems belong to several books: each proven or asserted theorem is placed by
;;; the JOIN of the libraries of its statement's heads (libraries.scm); definitions stay with the file
(cross-cutting
  "theorem-library/rake-asm-b5"
  "theorem-library/rake-asm-1"
  "theorem-library/rake-asm-2"
  "structure-library/views"
  "theorem-library/ag-view-read-offs"
  "theorem-library/rake-setoid"
  "theorem-library/rake-analysis2"
  "theorem-library/discrete-space"
  "structure-library/subtype-laws"
  "structure-library/is-set-laws"
  "theorem-library/view-typing-laws"        ; D8 2026-11-15: the generic view typings
  "theorem-library/view-typing-proofs"      ; D8 2026-11-15: the deferred field view typings
  "theorem-library/nvs-normed-ag-typing"    ; D8 2026-11-15: NVS-AS-NORMED-AG
  "theorem-library/cna-normed-ag-typing"    ; D8 2026-11-15: CNA-AS-NORMED-AG, UBA-AS-NORMED-AG
  "theorem-library/op-typing"
  "theorem-library/cancellation"
  "theorem-library/rake-algebra"
  "theorem-library/rake-finsum-typing"
  "theorem-library/hom-laws"
  "theorem-library/hom-kinds"
  "theorem-library/hom-functors"
  "theorem-library/hom-views"
  "theorem-library/rake-finsum-laws2"
  "theorem-library/rake-finsum-core"
  "theorem-library/rake-combinatorics"
  "theorem-library/rake-setoid2"
  "structure-library/functor-invariance"
  "structure-library/functoriality")

;;; reference pages that live in theorem-library/ and state no mathematics
(exempt
  "theorem-library/pss-topics"
  "theorem-library/reference-topics")
