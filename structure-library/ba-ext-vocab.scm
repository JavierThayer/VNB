;;; ba-ext-vocab.scm -- the objects of the existence proof of BanachAlgebras.pdf Prop 1.64 for a compact metric
;;; space X = PTS(METRIC-TOP s), with the Baire (= Borel) sets BAIRE-SIGMA(METRIC-TOP s).
;;; DEFINITIONS ONLY.  Agent BA-1125-C, 2026-11-25.  DESTINATION: structure-library/ba-ext-vocab.scm.
;;; Library: operator-algebras.  Load window: after ba-spec-vocab.scm and ba-baire-vocab.scm (BAIRE-SIGMA).
;;;
;;;   IS-REP-MEASURE(s, v, pi, xi, eta, nu)  nu is a complex Baire measure with int f d nu = <pi(f) xi | eta>
;;;                                          for every f in C(X): the notes' (30)
;;;   REP-MEASURE(s, v, pi, xi, eta)         a chosen such measure: the notes' nu_(xi, eta)
;;;   REP-FORM(s, v, pi, f, xi, eta)         a chosen c with c = int f d nu_(xi, eta), f in M(X)
;;;   EXT-REP(s, v, pi)                      f |-> a chosen bounded operator T with <T xi | eta> = REP-FORM(f, xi, eta)
;;;                                          for all xi, eta: the notes' pi~ of (32)

(def-predicate 'IS-REP-MEASURE '(s v hpi xi eta nu)
  '(AND (IS-COMPLEX-MEASURE (PTS (METRIC-TOP s)) (BAIRE-SIGMA (METRIC-TOP s)) nu)
        (FORALL erf_ (IMPLIES (IN erf_ (CCONT (METRIC-TOP s)))
          (IS-COMPLEX-MEASURE-INTEGRAL (PTS (METRIC-TOP s)) (BAIRE-SIGMA (METRIC-TOP s)) nu erf_ ((IP v) ((hpi erf_) xi) eta))))))
(def-functoid 'REP-MEASURE '(s v hpi xi eta)
  '(CHOICE (SEP ern_ (FUN (BAIRE-SIGMA (METRIC-TOP s)) CC) (IS-REP-MEASURE s v hpi xi eta ern_))))
(def-functoid 'REP-FORM '(s v hpi f xi eta)
  '(CHOICE (SEP erc_ CC (IS-COMPLEX-MEASURE-INTEGRAL (PTS (METRIC-TOP s)) (BAIRE-SIGMA (METRIC-TOP s))
                          (REP-MEASURE s v hpi xi eta) f erc_))))
(def-functoid 'EXT-REP '(s v hpi)
  '(VNB-LAMBDA erg_ (BMEAS (PTS (METRIC-TOP s)) (BAIRE-SIGMA (METRIC-TOP s)))
     (CHOICE (SEP ert_ (BOUNDED-OPS v v)
       (FORALL erx_ (IMPLIES (IN erx_ (VEC v)) (FORALL ery_ (IMPLIES (IN ery_ (VEC v))
         (= (REP-FORM s v hpi erg_ erx_ ery_) ((IP v) (ert_ erx_) ery_))))))))))
(notation! 'IS-REP-MEASURE 'kind 'predicate 'arity 6
           'english "$6 is a complex Baire measure on the compact metric space $1 representing <$3(f) $4 | $5> on C(X)")
(notation! 'REP-MEASURE 'kind 'functoid 'arity 5 'english "the complex Baire measure nu_($4, $5) of $3")
(notation! 'REP-FORM 'kind 'functoid 'arity 6 'english "the integral of $4 against nu_($5, $6) of $3")
(notation! 'EXT-REP 'kind 'functoid 'arity 3 'english "the extension of $3 to the bounded Baire functions")
