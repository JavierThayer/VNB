;;; mcc-radon-vocab.scm -- Radon functionals on a metric space and their content
;;; (construction-of-measures.pdf ch. 6 s.2: Def 6.13, Eq. (166)).
;;; DEFINITIONS ONLY.  Agent MC6-C, wave M67 (2026-12-08).  Destination: structure-library/mcc-radon-vocab.scm.
;;; Library: measure.  Load window: after structure-library/mcb-cc-vocab (CC-FNS) and
;;; structure-library/mca-content-vocab (COMPACT-SUBSETS); before theorem-library/mcc-radon.scm.
;;;
;;;   IS-RADON-FUNCTIONAL(s, lam)   Def 6.13 (the notes' "Radon measure"): lam : CC-FNS(s) -> RR is additive,
;;;                                 real-homogeneous, and lam(f) >= 0 whenever f >= 0 at every point.  The
;;;                                 clauses are those of IS-POSITIVE-FUNCTIONAL with CC-FNS(s) for CONT-FNS(s),
;;;                                 the sum and the multiple written as the same lambdas (binder sx_), so that
;;;                                 on a compact space the two predicates agree (radon-iff-positive-compact).
;;;                                 The local compactness of s is a hypothesis of the theorems, as in the notes
;;;                                 ("for the remainder of this section X is a locally compact metric space").
;;;   RADON-CONTENT(s, lam)         Eq. (166): rho_Lambda(K) = inf { lam(f) : f in CC-FNS(s), 1_K <= f <= 1_X },
;;;                                 as a function on COMPACT-SUBSETS(s); an EINF in [0, +inf].  1_K <= f <= 1_X
;;;                                 is written 0 <= f(x) <= 1 for x in PTS s and f(x) = 1 for x in K.

(def-predicate 'IS-RADON-FUNCTIONAL '(s lam)
  (conjuncts->and
    (list
      '(IN lam (FUN (CC-FNS s) RR))
      '(FORALL rff_ (IMPLIES (IN rff_ (CC-FNS s))
         (FORALL rfg_ (IMPLIES (IN rfg_ (CC-FNS s))
           (= (lam (VNB-LAMBDA sx_ (PTS s) (+ (rff_ sx_) (rfg_ sx_))))
              (+ (lam rff_) (lam rfg_)))))))
      '(FORALL rfc_ (IMPLIES (IN rfc_ RR)
         (FORALL rff_ (IMPLIES (IN rff_ (CC-FNS s))
           (= (lam (VNB-LAMBDA sx_ (PTS s) (* rfc_ (rff_ sx_))))
              (* rfc_ (lam rff_)))))))
      '(FORALL rff_ (IMPLIES (IN rff_ (CC-FNS s))
         (IMPLIES (FORALL rfx_ (IMPLIES (IN rfx_ (PTS s)) (<= 0 (rff_ rfx_))))
                  (<= 0 (lam rff_))))))))
(notation! 'IS-RADON-FUNCTIONAL 'kind 'predicate 'arity 2
           'english "$2 is a Radon functional (Radon measure, Def 6.13) on $1")

(def-functoid 'RADON-CONTENT '(s lam)
  '(VNB-LAMBDA rck_ (COMPACT-SUBSETS s)
     (EINF (SEP rcv_ RR-POS-STAR
             (FORSOME rcf_ (AND (IN rcf_ (CC-FNS s))
                           (AND (FORALL rcx_ (IMPLIES (IN rcx_ (PTS s))
                                  (AND (<= 0 (rcf_ rcx_)) (<= (rcf_ rcx_) 1))))
                           (AND (FORALL rcx_ (IMPLIES (IN rcx_ rck_) (= (rcf_ rcx_) 1)))
                                (= rcv_ (lam rcf_))))))))))
(notation! 'RADON-CONTENT 'kind 'functoid 'arity 2
           'english "the content rho_$2 of the Radon functional $2 on $1"
           'noun "rho_$2")
