;;; mca-content-vocab.scm -- contents on a metric space and their outer measure
;;; (construction-of-measures.pdf ch. 6 s.1: Def 6.1, Eq. (142), Eq. (153), Def 6.10).
;;; DEFINITIONS ONLY.  Agent MC6-A, wave M67 (2026-12-08).  Destination: structure-library/mca-content-vocab.scm.
;;; Library: measure.  Load window: after structure-library/metric-outer-measure.scm (and the files defining
;;; IS-COMPACT, SUBSPACE-MS, IS-OPEN, INTERIOR, ESUP, EINF, EPLUS); before theorem-library/mca-content.scm.
;;;
;;;   COMPACT-SUBSETS(s)        the set of compact subsets K of the metric space s (the subspace on K is
;;;                             compact); the domain of a content.  The empty set is one (compact-subsets-empty).
;;;   IS-CONTENT(s, rho)        Def 6.1: rho on the compact subsets, values in [0, inf), monotone, additive on
;;;                             disjoint pairs, subadditive.
;;;   IS-EXT-CONTENT(s, rho)    the same with values in [0, +inf] (RR-POS-STAR), EPLUS for +, and rho(empty) = 0
;;;                             stated (for a content it is Remark 6.2).  Every content is one
;;;                             (content-is-ext-content).  The development of ch. 6 s.1 is proven for these
;;;                             (map decision S2: the covering content of 7.48 may be +inf on a compact set).
;;;   CONTENT-INNER(s, rho, u)  Eq. (142): rho-circle(U) = sup { rho(K) : K compact, K in U }, an ESUP in
;;;                             [0, +inf] (the sup of the empty set is 0, Remark 6.3).
;;;   CONTENT-OUTER(s, rho)     Eq. (153): rho*(E) = inf { rho-circle(U) : U open, E in U }, as a function on
;;;                             POWER(PTS s).  The witness U is confined to POWER(PTS s) (every open set of s is
;;;                             there, is-open-in-power): NBG separation refuses an unconfined FORSOME.
;;;   IS-REGULAR-CONTENT(s, rho)  Def 6.10: rho(K) = inf { rho(A) : A compact, K in int A } for every compact K.

(def-functoid 'COMPACT-SUBSETS '(s)
  '(SEP mcak_ (POWER (PTS s)) (IS-COMPACT (SUBSPACE-MS s mcak_))))
(notation! 'COMPACT-SUBSETS 'kind 'functoid 'arity 1
           'english "the set of compact subsets of $1")

(def-predicate 'IS-CONTENT '(s rho)
  '(AND (IS-METRIC-SPACE s)
   (AND (IN rho (FUN (COMPACT-SUBSETS s) RR))
   (AND (FORALL mcak_ (IMPLIES (IN mcak_ (COMPACT-SUBSETS s)) (<= 0 (rho mcak_))))
   (AND (FORALL mcaa_ (IMPLIES (IN mcaa_ (COMPACT-SUBSETS s))
          (FORALL mcab_ (IMPLIES (IN mcab_ (COMPACT-SUBSETS s))
            (IMPLIES (SUBSET mcaa_ mcab_) (<= (rho mcaa_) (rho mcab_)))))))
   (AND (FORALL mcaa_ (IMPLIES (IN mcaa_ (COMPACT-SUBSETS s))
          (FORALL mcab_ (IMPLIES (IN mcab_ (COMPACT-SUBSETS s))
            (IMPLIES (= (INTERSECTION mcaa_ mcab_) EMPTY-SET)
              (= (rho (UNION mcaa_ mcab_)) (+ (rho mcaa_) (rho mcab_))))))))
        (FORALL mcaa_ (IMPLIES (IN mcaa_ (COMPACT-SUBSETS s))
          (FORALL mcab_ (IMPLIES (IN mcab_ (COMPACT-SUBSETS s))
            (<= (rho (UNION mcaa_ mcab_)) (+ (rho mcaa_) (rho mcab_)))))))))))))
(notation! 'IS-CONTENT 'kind 'predicate 'arity 2
           'english "$2 is a content on $1")

(def-predicate 'IS-EXT-CONTENT '(s rho)
  '(AND (IS-METRIC-SPACE s)
   (AND (IN rho (FUN (COMPACT-SUBSETS s) RR-POS-STAR))
   (AND (= (rho EMPTY-SET) 0)
   (AND (FORALL mcaa_ (IMPLIES (IN mcaa_ (COMPACT-SUBSETS s))
          (FORALL mcab_ (IMPLIES (IN mcab_ (COMPACT-SUBSETS s))
            (IMPLIES (SUBSET mcaa_ mcab_) (<= (rho mcaa_) (rho mcab_)))))))
   (AND (FORALL mcaa_ (IMPLIES (IN mcaa_ (COMPACT-SUBSETS s))
          (FORALL mcab_ (IMPLIES (IN mcab_ (COMPACT-SUBSETS s))
            (IMPLIES (= (INTERSECTION mcaa_ mcab_) EMPTY-SET)
              (= (rho (UNION mcaa_ mcab_)) (EPLUS (rho mcaa_) (rho mcab_))))))))
        (FORALL mcaa_ (IMPLIES (IN mcaa_ (COMPACT-SUBSETS s))
          (FORALL mcab_ (IMPLIES (IN mcab_ (COMPACT-SUBSETS s))
            (<= (rho (UNION mcaa_ mcab_)) (EPLUS (rho mcaa_) (rho mcab_)))))))))))))
(notation! 'IS-EXT-CONTENT 'kind 'predicate 'arity 2
           'english "$2 is an extended content on $1")

(def-functoid 'CONTENT-INNER '(s rho u)
  '(ESUP (SEP mcav_ RR-POS-STAR
           (FORSOME mcak_ (AND (IN mcak_ (COMPACT-SUBSETS s))
                          (AND (SUBSET mcak_ u) (= mcav_ (rho mcak_))))))))
(notation! 'CONTENT-INNER 'kind 'functoid 'arity 3
           'english "the inner content $2-circle($3) on $1")

(def-functoid 'CONTENT-OUTER '(s rho)
  '(VNB-LAMBDA mcae_ (POWER (PTS s))
     (EINF (SEP mcaw_ RR-POS-STAR
             (FORSOME mcau_ (AND (IN mcau_ (POWER (PTS s))) (AND (IS-OPEN s mcau_)
                            (AND (SUBSET mcae_ mcau_) (= mcaw_ (CONTENT-INNER s rho mcau_))))))))))
(notation! 'CONTENT-OUTER 'kind 'functoid 'arity 2
           'english "the outer measure $2* of the content $2 on $1")

(def-predicate 'IS-REGULAR-CONTENT '(s rho)
  '(AND (IS-EXT-CONTENT s rho)
        (FORALL mcak_ (IMPLIES (IN mcak_ (COMPACT-SUBSETS s))
          (= (rho mcak_)
             (EINF (SEP mcaw_ RR-POS-STAR
                     (FORSOME mcaa_ (AND (IN mcaa_ (COMPACT-SUBSETS s))
                                    (AND (SUBSET mcak_ (INTERIOR s mcaa_)) (= mcaw_ (rho mcaa_))))))))))))
(notation! 'IS-REGULAR-CONTENT 'kind 'predicate 'arity 2
           'english "$2 is a regular content on $1")
