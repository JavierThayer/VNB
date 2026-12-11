;;; ca8-elliptic-vocab.scm -- complex-analysis 7.1, 4.16 and 8.8-8.13: the zero of theta, the degree of a
;;; meromorphic function at a point, elliptic functions.  DEFINITIONS ONLY; the laws are proven in
;;; theorem-library/ca8-elliptic.scm.  Agent CA-8H, 2026-11-07.  Library: complex-analysis.
;;;
;;;   ALPHA-THETA(tau)        alpha_theta of the book (p. 136): THE zero of theta(., tau) in the fundamental
;;;                           parallelogram THETA-PARALLELOGRAM(tau, 0) (an IOTA; it denotes for tau in P+ by
;;;                           theta-unique-zero, ca8-theta-argument; the defining property is alpha-theta-spec).
;;;   HAS-DEGREE(f, a, d)     f has degree d at a (Def 4.16, with deg = 0 at a point that is not exceptional):
;;;                           for some m, n in NN with d = m - n, some ball B(a, r) and some g holomorphic on it
;;;                           with g(a) /= 0, (z - a)^n f(z) = (z - a)^m g(z) on the punctured ball.  A zero of
;;;                           order m is (m, 0), a pole of order n is (0, n), a point where f is analytic and
;;;                           nonzero (or has a removable singularity with nonzero limit) is (0, 0).
;;;   IS-ELLIPTIC(W, U, f)    f is an elliptic function with respect to W (Def 7.1), defined on U: f holomorphic
;;;                           on U (so U is open and f in FUN(U, CC)), f has a degree at every point of CC, and
;;;                           f(z + w) = f(z), z + w in U, for z in U, w in W.  U is the set where f is defined:
;;;                           the user's rule "a function lives ON its open set".  "Has a degree at every point"
;;;                           is the book's "meromorphic on C" for a function that is not identically zero (every
;;;                           function of 8.12 / 8.13); the zero function is not elliptic in this reading.  The
;;;                           bridge HAS-DEGREE => IS-MEROMORPHIC-AT (ch4b) is a lemma, not a definition.
;;;   COUNT-CONG(W, x, a, n)  the number of j < n with a - x(j) in W (the multiplicity of a mod W in the list
;;;                           x(0), ..., x(n - 1); primitive recursion on n, as COUNT-HITS).
;;; REJECTED ALTERNATIVE for the degree: a functoid DEG(f, a) (an IOTA over HAS-DEGREE).  It denotes only once the
;;; uniqueness of the degree is proven; the predicate is what every statement reads.
;;; REJECTED ALTERNATIVE for IS-ELLIPTIC: MEROMORPHIC-ON(CC, f), whose exceptional set is an existential witness,
;;; so that "f(z + w) = f(z) where f is defined" cannot be stated against it.
;;; Binders: atht_ atha_, dgf_ dga_ dgd_ dgm_ dgn_ dgr_ dgg_ dgz_, elw_ elu_ elf_ ela_ eld_ elo_ elz_, ccw_ ccx_ cca_
;;; ccn_ ccv_.  None folds onto a class name, an accessor or a registered constant.
;;; Load window: after ca8-parallelogram-vocab (THETA-PARALLELOGRAM), diff-on (HOLOMORPHIC-ON), metric balls.

(def-functoid 'ALPHA-THETA '(atht_)
  '(IOTA atha_ (AND (IN atha_ (THETA-PARALLELOGRAM atht_ 0)) (= (BASIC-THETA atha_ atht_) 0))))
(notation! 'ALPHA-THETA 'kind 'functoid 'arity 1
           'english "the zero of the theta function with parameter $1 in its fundamental parallelogram")

(def-predicate 'HAS-DEGREE '(dgf_ dga_ dgd_)
  '(AND (IN dga_ CC)
     (FORSOME dgm_ (AND (IN dgm_ NN) (FORSOME dgn_ (AND (IN dgn_ NN) (AND (= dgd_ (- dgm_ dgn_))
       (FORSOME dgr_ (AND (IN dgr_ RR) (AND (< 0 dgr_)
         (FORSOME dgg_ (AND (HOLOMORPHIC-ON (BALL CC-MS dga_ dgr_) dgg_) (AND (NOT (= (dgg_ dga_) 0))
           (FORALL dgz_ (IMPLIES (IN dgz_ (DIFFERENCE (BALL CC-MS dga_ dgr_) (SINGLETON dga_)))
             (= (* (power (- dgz_ dga_) dgn_) (dgf_ dgz_)) (* (power (- dgz_ dga_) dgm_) (dgg_ dgz_))))))))))))))))))
(notation! 'HAS-DEGREE 'kind 'predicate 'arity 3 'english "$1 has degree $3 at $2")

(def-predicate 'IS-ELLIPTIC '(elw_ elu_ elf_)
  '(AND (SUBSET elw_ CC)
     (AND (HOLOMORPHIC-ON elu_ elf_)
       (AND (FORALL ela_ (IMPLIES (IN ela_ CC) (FORSOME eld_ (HAS-DEGREE elf_ ela_ eld_))))
            (FORALL elo_ (IMPLIES (IN elo_ elw_) (FORALL elz_ (IMPLIES (IN elz_ elu_)
              (AND (IN (+ elz_ elo_) elu_) (= (elf_ (+ elz_ elo_)) (elf_ elz_)))))))))))
(notation! 'IS-ELLIPTIC 'kind 'predicate 'arity 3 'english "$3 is an elliptic function on $2 with respect to $1")

(def-by-nn-recursion 'COUNT-CONG '(ccw_ ccx_ cca_) 0 '(ccn_ ccv_) '(IF (IN (- cca_ (ccx_ ccn_)) ccw_) (succ ccv_) ccv_))
(notation! 'COUNT-CONG 'kind 'functoid 'arity 4 'english "the number of j < $4 with $3 - $2(j) in $1")

;; Printed notation (ELLTH-R0, 2026-12-10): the notes' symbols; the english readings above are kept.
(notation! 'ALPHA-THETA 'tex "\\alpha_\\theta({$1})")
(notation! 'HAS-DEGREE 'tex "\\deg({$1}, {$2}) = {$3}")
(notation! 'IS-ELLIPTIC 'tex "{$3} \\text{ is elliptic on } {$2} \\text{ with respect to } {$1}")
(notation! 'COUNT-CONG 'tex "\\#\\{j < {$4} : {$3} - {$2}(j) \\in {$1}\\}")
