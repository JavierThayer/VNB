;;; ca8-fp-rep-vocab.scm -- the representative of a point modulo the theta lattice in the half-open fundamental
;;; parallelogram (complex-analysis 7.7, "the sum over a fundamental parallelogram").  DEFINITIONS ONLY; the laws
;;; (fp-rep-spec, fp-rep-congruent) are proven in theorem-library/ca8-elliptic-degree-sum-any.scm.
;;; Agent CA-8O, 2026-11-08.  Library: complex-analysis.
;;;
;;; THE HALF-OPEN PARALLELOGRAM.  THETA-PARALLELOGRAM(tau, b) of ca8-parallelogram-vocab.scm is already the half-open
;;; set {b + s rho + t i rho tau : 0 <= s, t < 1} (its coordinate inequalities are 0 <= R, I < rho), which is a set of
;;; representatives of CC modulo THETA-LATTICE(tau) for every base b (theta-parallelogram-rep: existence,
;;; theta-parallelogram-unique: uniqueness; ca8-theta-shift.scm).  No new parallelogram is defined here.
;;;
;;;   FP-REP(tau, b, z)   THE y in THETA-PARALLELOGRAM(tau, b) with y - z in THETA-LATTICE(tau): the representative
;;;                       of z modulo the lattice based at b.  It denotes for tau in the right half-plane and b, z in
;;;                       CC (fp-rep-spec).
;;; Binders fprt_ fprb_ fprz_ fpry_: used by no other body.
(def-functoid 'FP-REP '(fprt_ fprb_ fprz_)
  '(IOTA fpry_ (AND (IN fpry_ (THETA-PARALLELOGRAM fprt_ fprb_)) (IN (- fpry_ fprz_) (THETA-LATTICE fprt_)))))
(notation! 'FP-REP 'kind 'functoid 'arity 3
           'english "the representative of $3 modulo the theta lattice of $1 in the fundamental parallelogram based at $2")

;; Printed notation (ELLTH-R0, 2026-12-10): the notes' symbols; the english readings above are kept.
(notation! 'FP-REP 'tex "\\mathrm{rep}_{P_{\\Omega({$1})}({$2})}({$3})")
