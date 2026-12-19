;;; mcb-cc-vocab.scm -- the continuous functions of compact support on a metric space, and the support.
;;; DEFINITIONS ONLY.  Agent MC6-B, wave M67 (construction-of-measures ch. 6, s.2).
;;; Destination: structure-library/mcb-cc-vocab.scm.  Library: analysis.
;;; Load window: after structure-library/positive-functional (CONT-FNS) and structure-library/baire-category
;;; (CLOSURE); before theorem-library/mcb-cc-fns.scm.
;;;
;;;   CC-FNS(s)      C_c(X): the continuous real functions on the metric space s that vanish outside some
;;;                  compact subset of PTS(s) (the notes: "continuous real-valued functions on X having
;;;                  compact support"; cc-fns-iff-support proves the two readings agree)
;;;   CSUPP(s, f)    supp f: the closure in s of {x in PTS(s) : f(x) /= 0}

(def-functoid 'CC-FNS '(s)
  '(SEP cczf_ (CONT-FNS s)
     (FORSOME cczk_ (AND (IN cczk_ (POWER (PTS s)))
                    (AND (IS-COMPACT (SUBSPACE-MS s cczk_))
                         (FORALL cczy_ (IMPLIES (IN cczy_ (PTS s))
                           (IMPLIES (NOT (IN cczy_ cczk_)) (= (cczf_ cczy_) 0)))))))))
(notation! 'CC-FNS 'kind 'functoid 'arity 1
           'english "the continuous real functions of compact support on $1"
           'noun "C_c($1)"
           'tex "\\mathbf{C}_{c}({$1})")

(def-functoid 'CSUPP '(s f)
  '(CLOSURE s (SEP cczx_ (PTS s) (NOT (= (f cczx_) 0)))))
(notation! 'CSUPP 'kind 'functoid 'arity 2
           'english "the support of $2 in $1"
           'noun "supp $2"
           'tex "\\operatorname{supp}{$2}")
