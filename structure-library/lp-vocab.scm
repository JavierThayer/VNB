;;; lp-vocab.scm -- THE SCALAR L^p SPACES, COMPLEX BY DEFAULT.  DEFINITIONS ONLY: no proof, no support, no axiom.
;;; Agent LP-1, 2026-12-09.  THE DESIGN IS THE USER'S (2026-12-09, scratchpad/triage/LP-1.md, "Yes the choices
;;; above are fine"); the names are the agent's (to confirm).  DESTINATION: structure-library/lp-vocab.scm.
;;; Library: measure.  Load window: after structure-library/nsq-vocab (SEMINORM-QUOTIENT, MODULE-WITH-NORM),
;;; structure-library/sip-l2-vocab (AE-SETOID), structure-library/lp-inequalities (EP-NORM),
;;; structure-library/measure-step (LINF-NORM), structure-library/complex-measure (IS-COMPLEX-MEASURABLE-FN).
;;; Nothing is cited.
;;;
;;; THE OBJECTS.  X = omega, A = cA (a sigma-algebra on X), mu a measure on A, 1 <= p <= inf (p a real number
;;; or POS-INF; the guards are on the theorems), K the scalar field, K = RR-NORMED-FIELD or CC-NORMED-FIELD
;;; (IS-RC-FIELD, nsq-vocab.scm), which is a Banach space over itself.  The later wave (E a Banach space,
;;; Bochner integral) widens only the last parameter.
;;;
;;;   LP-MAG-NORM(X, A, mu, p, f)   ||f||_p in [0, +inf] for f : X -> C: the notes' I_p (EP-NORM,
;;;                                 lp-inequalities.scm) of |f| = x |-> magnitude(f(x)) for p real, and the
;;;                                 essential supremum LINF-NORM (measure-step.scm) of |f| for p = POS-INF.
;;;                                 For a real f it is LP-NORM (lp-seminorm.scm), magnitude being abs on R.
;;;   LP-FUNCTIONS(X, A, mu, p, K)  \mathcal{L}^p(X, A, mu, K): the functions f : X -> K, DEFINED EVERYWHERE,
;;;                                 measurable (as complex functions: IS-COMPLEX-MEASURABLE-FN, R being a
;;;                                 subset of C), with ||f||_p finite.  A set.
;;;   LP-SEMINORM(X, A, mu, p, K)   f |-> ||f||_p on LP-FUNCTIONS: a seminorm over K.
;;;   LP-MODULE(X, A, mu, p, K)     LP-FUNCTIONS with the pointwise operations, scalars the ring view of K.
;;;   LP-SEMINORMED(X, A, mu, p, K) \mathcal{L}^p(X, A, mu, K): the SEMINORMED space,
;;;                                 MODULE-WITH-NORM(LP-MODULE, LP-SEMINORM).  Its equality is equality almost
;;;                                 everywhere: LP-AE-SETOID (theorem lp-ae-setoid-is-qmod-setoid: two functions
;;;                                 are related exactly when their difference has seminorm 0).
;;;   LP-AE-SETOID(X, A, mu, p, K)  the setoid [LP-FUNCTIONS, equality a.e.] = AE-SETOID (sip-l2-vocab.scm).
;;;   LP-CLASS(X, A, mu, p, K, f)   [f], the class of f under equality a.e.
;;;   LP-QUOTIENT(X, A, mu, p, K)   \mathbf{L}^p(X, A, mu, K): the set of the classes, QUOTIENT(LP-AE-SETOID).
;;;   LP-SPACE(X, A, mu, p, K)      \mathbf{L}^p(X, A, mu, K): the BANACH SPACE of the classes,
;;;                                 SEMINORM-QUOTIENT(LP-MODULE, LP-SEMINORM) (nsq-vocab.scm): the quotient
;;;                                 module by the null functions with the induced norm.  Its vectors are the
;;;                                 classes of LP-AE-SETOID (theorem lp-space-vec).
;;; THE COMPLEX DEFAULT (K = CC-NORMED-FIELD), printed without the last parameter:
;;;   CLP-FUNCTIONS(X, A, mu, p), CLP-SEMINORMED, CLP-QUOTIENT, CLP-SPACE, CLP-CLASS(X, A, mu, p, f).
;;; The real case is K = RR-NORMED-FIELD.
;;;
;;; BINDERS: lpv?_ (lpvp_ lpvk_ lpvf_ lpvg_ lpvx_ lpvc_), used by nothing else in the tree.

(def-functoid 'LP-MAG-NORM '(omega cA mu lpvp_ lpvf_)
  '(IF (= lpvp_ POS-INF)
       (LINF-NORM omega cA mu (VNB-LAMBDA lpvx_ omega (magnitude (lpvf_ lpvx_))))
       (EP-NORM omega cA mu lpvp_ (VNB-LAMBDA lpvx_ omega (magnitude (lpvf_ lpvx_))))))
(notation! 'LP-MAG-NORM 'kind 'functoid 'arity 5
           'english "the L^$4 norm of $5 over $1 with respect to $3"
           'noun "||$5||_{$4}"
           'tex "\\|{$5}\\|_{$4}")

(def-functoid 'LP-FUNCTIONS '(omega cA mu lpvp_ lpvk_)
  '(SEP lpvf_ (FUN omega (CARR lpvk_))
     (AND (IS-COMPLEX-MEASURABLE-FN omega cA lpvf_)
          (IN (LP-MAG-NORM omega cA mu lpvp_ lpvf_) RR))))
(notation! 'LP-FUNCTIONS 'kind 'functoid 'arity 5
           'english "the measurable functions from $1 to $5 with finite L^$4 norm with respect to $3"
           'tex "\\mathcal{L}^{$4}({$1}, {$2}, {$3}, {$5})")

(def-functoid 'LP-SEMINORM '(omega cA mu lpvp_ lpvk_)
  '(VNB-LAMBDA lpvf_ (LP-FUNCTIONS omega cA mu lpvp_ lpvk_) (LP-MAG-NORM omega cA mu lpvp_ lpvf_)))
(notation! 'LP-SEMINORM 'kind 'functoid 'arity 5
           'english "the L^$4 seminorm on the functions from $1 to $5 with respect to $3"
           'tex "\\|\\cdot\\|_{$4}")

(def-functoid 'LP-MODULE '(omega cA mu lpvp_ lpvk_)
  '(LIST (NORMED-FIELD-AS-COMMUTATIVE-RING lpvk_)
         (LP-FUNCTIONS omega cA mu lpvp_ lpvk_)
         (VNB-LAMBDA (LIST lpvf_ lpvg_)
                     (CARTESIAN (LP-FUNCTIONS omega cA mu lpvp_ lpvk_) (LP-FUNCTIONS omega cA mu lpvp_ lpvk_))
           (VNB-LAMBDA lpvx_ omega (+ (lpvf_ lpvx_) (lpvg_ lpvx_))))
         (VNB-LAMBDA lpvx_ omega 0)
         (VNB-LAMBDA lpvf_ (LP-FUNCTIONS omega cA mu lpvp_ lpvk_) (VNB-LAMBDA lpvx_ omega (- (lpvf_ lpvx_))))
         (VNB-LAMBDA (LIST lpvc_ lpvf_) (CARTESIAN (CARR lpvk_) (LP-FUNCTIONS omega cA mu lpvp_ lpvk_))
           (VNB-LAMBDA lpvx_ omega (* lpvc_ (lpvf_ lpvx_))))))
(notation! 'LP-MODULE 'kind 'functoid 'arity 5
           'english "the vector space of the measurable functions from $1 to $5 with finite L^$4 norm")

(def-functoid 'LP-SEMINORMED '(omega cA mu lpvp_ lpvk_)
  '(MODULE-WITH-NORM (LP-MODULE omega cA mu lpvp_ lpvk_) (LP-SEMINORM omega cA mu lpvp_ lpvk_)))
(notation! 'LP-SEMINORMED 'kind 'functoid 'arity 5
           'english "the seminormed space of the measurable functions from $1 to $5 with finite L^$4 norm with respect to $3"
           'tex "\\mathcal{L}^{$4}({$1}, {$2}, {$3}, {$5})")

(def-functoid 'LP-AE-SETOID '(omega cA mu lpvp_ lpvk_)
  '(AE-SETOID omega cA mu (LP-FUNCTIONS omega cA mu lpvp_ lpvk_)))
(notation! 'LP-AE-SETOID 'kind 'functoid 'arity 5
           'english "the functions of finite L^$4 norm from $1 to $5 under equality almost everywhere with respect to $3")

(def-functoid 'LP-CLASS '(omega cA mu lpvp_ lpvk_ lpvf_)
  '(CLASS (LP-AE-SETOID omega cA mu lpvp_ lpvk_) lpvf_))
(notation! 'LP-CLASS 'kind 'functoid 'arity 6
           'english "the class of $6 in L^$4 of $3 with values in $5"
           'tex "[{$6}]")

(def-functoid 'LP-QUOTIENT '(omega cA mu lpvp_ lpvk_)
  '(QUOTIENT (LP-AE-SETOID omega cA mu lpvp_ lpvk_)))
(notation! 'LP-QUOTIENT 'kind 'functoid 'arity 5
           'english "the classes modulo equality almost everywhere of the functions from $1 to $5 with finite L^$4 norm"
           'tex "\\mathbf{L}^{$4}({$1}, {$2}, {$3}, {$5})")

(def-functoid 'LP-SPACE '(omega cA mu lpvp_ lpvk_)
  '(SEMINORM-QUOTIENT (LP-MODULE omega cA mu lpvp_ lpvk_) (LP-SEMINORM omega cA mu lpvp_ lpvk_)))
(notation! 'LP-SPACE 'kind 'functoid 'arity 5
           'english "the Banach space L^$4 of $3 on $1 with values in $5"
           'tex "\\mathbf{L}^{$4}({$1}, {$2}, {$3}, {$5})")

;;; ---- the complex default ---------------------------------------------------------------------------
(def-functoid 'CLP-FUNCTIONS '(omega cA mu lpvp_)
  '(LP-FUNCTIONS omega cA mu lpvp_ CC-NORMED-FIELD))
(notation! 'CLP-FUNCTIONS 'kind 'functoid 'arity 4
           'english "the measurable complex functions on $1 with finite L^$4 norm with respect to $3"
           'tex "\\mathcal{L}^{$4}({$1}, {$2}, {$3})")

(def-functoid 'CLP-SEMINORMED '(omega cA mu lpvp_)
  '(LP-SEMINORMED omega cA mu lpvp_ CC-NORMED-FIELD))
(notation! 'CLP-SEMINORMED 'kind 'functoid 'arity 4
           'english "the seminormed space of the measurable complex functions on $1 with finite L^$4 norm with respect to $3"
           'tex "\\mathcal{L}^{$4}({$1}, {$2}, {$3})")

(def-functoid 'CLP-QUOTIENT '(omega cA mu lpvp_)
  '(LP-QUOTIENT omega cA mu lpvp_ CC-NORMED-FIELD))
(notation! 'CLP-QUOTIENT 'kind 'functoid 'arity 4
           'english "the classes modulo equality almost everywhere of the complex functions on $1 with finite L^$4 norm"
           'tex "\\mathbf{L}^{$4}({$1}, {$2}, {$3})")

(def-functoid 'CLP-SPACE '(omega cA mu lpvp_)
  '(LP-SPACE omega cA mu lpvp_ CC-NORMED-FIELD))
(notation! 'CLP-SPACE 'kind 'functoid 'arity 4
           'english "the complex Banach space L^$4 of $3 on $1"
           'tex "\\mathbf{L}^{$4}({$1}, {$2}, {$3})")

(def-functoid 'CLP-CLASS '(omega cA mu lpvp_ lpvf_)
  '(LP-CLASS omega cA mu lpvp_ CC-NORMED-FIELD lpvf_))
(notation! 'CLP-CLASS 'kind 'functoid 'arity 5
           'english "the class of $5 in complex L^$4 of $3"
           'tex "[{$5}]")
