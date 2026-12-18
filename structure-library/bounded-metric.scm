;;; bounded-metric.scm -- the bounded metric  rho = d/(1+d)  of a metric space,
;;; and the fact that it is topologically equivalent to the original (the
;;; identity map is bicontinuous).  Library phase: the construction is a
;;; def-functoid, the metric/equivalence facts are warranted supports.
;;;
;;; For a metric space s = (X, d), define
;;;
;;;     BDD-METRIC(s) = (X,  rho),   rho(x,y) = d(x,y) / (1 + d(x,y)).
;;;
;;; rho is a metric: nonnegativity, symmetry and the zero law are inherited
;;; from d through the increasing map f(t)=t/(1+t) (bdd-fn-* in
;;; scalar-inequalities.scm), and the triangle inequality is exactly the
;;; subadditivity of f:
;;;     rho(x,z) = f(d(x,z)) <= f(d(x,y)+d(y,z))      [f increasing, d-triangle]
;;;                          <= f(d(x,y)) + f(d(y,z)) [f subadditive]
;;;                          = rho(x,y) + rho(y,z).
;;; Every rho-distance is < 1, so rho is BOUNDED.  Because f and its inverse
;;; t |-> t/(1-t) are continuous and increasing, rho and d induce the SAME
;;; topology -- the identity map is continuous both ways.
;;;
;;; This answers "RR has a bounded metric topologically equivalent to the usual
;;; one" (the RR-BOUNDED-MS instance below) and supplies the per-factor bounded
;;; metric used to build the countable product (product-metric.scm).
;;;
;;; Loads after metric-continuity.scm (IS-CONTINUOUS) and scalar-inequalities.
;;; RETIRED 2026-09-14 (proven): bdd-metric-carrier -- theorem-library/bdd-metric-carrier.scm
;;; RETIRED 2026-09-14 (proven): bdd-metric-distance -- theorem-library/bdd-metric-distance.scm

;;; The construction: same carrier, distance pushed through f(t)=t/(1+t).
;;; The distance lambda binds the two points as `u, v', NOT `x, y': the point-set
;;; accessor was `X' when this was written -- it folds to x and sits in the
;;; adjacent slot -- so a lambda var `x' would have clashed with it.  The accessor
;;; is `PTS' now; the names are kept.  [[feedback_no_case_variant_binders]]
(def-functoid 'BDD-METRIC '(s)
  '(LIST (PTS s)
         (VNB-LAMBDA (LIST u v) (CARTESIAN (PTS s) (PTS s))
           (/ ((DIST s) u v) (+ 1 ((DIST s) u v))))))

;;; Carrier is unchanged.

;;; The distance formula.

;;; rho is a metric.
;;; bdd-metric-is-metric-space MOVED 2026-09-15 (wave 6) to theorem-library/bdd-metric-basics.scm, where it is PROVEN modulo 0.

;;; rho is bounded: every distance is < 1.
;;; bdd-metric-bounded MOVED 2026-09-15 (wave 6) to theorem-library/bdd-metric-basics.scm, where it is PROVEN modulo 0.

;;; Topological equivalence: the identity map PTS(s) -> PTS(BDD-METRIC s) is
;;; continuous in BOTH directions (a homeomorphism), so rho and d give the
;;; same open sets.  This is the precise sense of "topologically equivalent".
;;; bdd-metric-id-bicontinuous RETIRED 2026-09-18 (rake batch 5): proven modulo 0 in theorem-library/rake-metric-constructions.scm

;;; -----------------------------------------------------------------------
;;; Two packagings of the engine above, so the metrizability theorem
;;; (metrizable-iff-bounded-metrizable, proven in theorem-library) reads in a few
;;; steps instead of re-deriving the typing and topology plumbing inline.

;;; BDD-METRIC of a metric space is a BOUNDED metric space.
;;; bdd-metric-is-bounded-metric-space RETIRED 2026-09-19 (rake batch 6): proven modulo 0 in theorem-library/rake-bdd-metric.scm

;;; BDD-METRIC preserves the metric topology -- the topological-invariance step.
;;; bdd-metric-preserves-metric-top RETIRED 2026-09-19 (rake batch 6): proven modulo 0 in theorem-library/rake-bdd-metric.scm

;;; =======================================================================
;;; The RR instance: RR carries a bounded metric equivalent to the usual one.
;;; RR-MS = (RR, |x-y|) is the standard metric (numeric-instances.scm);
;;; RR-BOUNDED-MS = (RR, |x-y|/(1+|x-y|)) is bounded and equivalent to it.

;;; A CONSTANT, not a functoid (2026-09-18).  It was `(def-functoid 'RR-BOUNDED-MS '() ...)',
;;; and def-functoid turned the empty parameter list into the pattern-variable list (()),
;;; so the unfold macete's left-hand side was (RR-BOUNDED-MS ()) -- a term nothing
;;; mentions.  The bare constant was uninterpreted and the three supports about it
;;; said nothing about BDD-METRIC(RR-MS) (rake batch 5, batch S).  The defining
;;; equation is a quasi-equation: it introduces a name and claims no definedness.
;;; MOVED 2026-12-15 to theorem-library/rake-rr-bounded-ms.scm, its first user: the definition needs the proof
;;; that BDD-METRIC(RR-MS) denotes, and that cites IS-METRIC-SPACE(RR-MS).

;;; rr-bounded-ms-is-metric-space RETIRED 2026-09-18 (rake batch 5): proven modulo 0 in theorem-library/rake-rr-bounded-ms.scm

;;; rr-bounded-ms-bounded RETIRED 2026-09-18 (rake batch 5): proven modulo 0 in theorem-library/rake-rr-bounded-ms.scm

;;; THE answer to (b): RR has a bounded metric topologically equivalent to the
;;; usual metric -- the identity map RR-MS <-> RR-BOUNDED-MS is bicontinuous.
;;; rr-bounded-equivalent RETIRED 2026-09-18 (rake batch 5): proven modulo 0 in theorem-library/rake-rr-bounded-ms.scm

;;; =======================================================================
;;; The PREDICATE `bounded metric space', and the metrizability theorem it
;;; enables.  Everything above is per-instance ("this distance is < 1"); this
;;; packages boundedness as a first-class hypothesis so it can appear in the
;;; statement of T1.
;;;
;;; IS-BOUNDED-METRIC-SPACE(s): a metric space whose diameter is finite -- some
;;; real b bounds every distance.  (Diameter <= b for some b, not necessarily
;;; < 1; BDD-METRIC gives the < 1 witness when one is wanted.)

(def-predicate 'IS-BOUNDED-METRIC-SPACE '(s)
  (conjuncts->and
    (list
      '(IS-METRIC-SPACE s)
      (list 'FORSOME 'b
        (conjuncts->and
          (list '(IN b RR)
                (forall-guarded '(x y)
                  (list '(IN x (PTS s)) '(IN y (PTS s)))
                  '(<= ((DIST s) x y) b))))))))
(notation! 'IS-BOUNDED-METRIC-SPACE 'noun "bounded metric space" 'article "a")

;;; The metrizability theorem T1 (metrizable <=> bounded-metrizable) is PROVEN in
;;; theorem-library/metrizable-bounded-proof.scm, from the three packagings above
;;; plus metric-top-is-metrizable-top-space.
