;;; cg-orth-vocab.scm -- CHARACTERS AND THE ORTHOGONALITY RELATIONS (Thayer, "Compact Groups and their
;;; Representations", ch. 3 s.2): the complex Haar integral of a continuous complex function, the inner
;;; product (42) of two continuous functions, the averaging operator P_pi of (39), the space of fixed vectors.
;;; Agent CG-ORTH, 2026-11-29 (scratchpad/triage/CG-ORTH.md; the map CG-MAP-REPORT.md s.4.1-4.2).
;;; DEFINITIONS ONLY: no proof, no support, no axiom.
;;; Destination: structure-library/cg-orth-vocab.scm.  Library: compact-groups.
;;; Load window: after structure-library/cg-rep-vocab (UREP-COEFF), hc3-vocab (HAAR-INTEGRAL).
;;;
;;;   HAAR-CINT(g, f)        int_G f dmu := HAAR-INTEGRAL(g)(Re f) + i HAAR-INTEGRAL(g)(Im f), for f a
;;;                          continuous map METRIC-GROUP-MS(g) -> CC-MS (the theorems carry that hypothesis)
;;;   HAAR-CIP(g, f, h)      <f | h> := int_G f(x) conj(h(x)) dmu(x), the inner product (42)
;;;   UREP-FIXED(g, v, p)    the vectors fixed by every p(a)
;;;   UREP-AVG(g, v, p)      P_pi: the bounded operator with <P x | y> = int_G <p(a) x | y> dmu(a)   (39)
;;;
;;; Binders cgo*_, used by no other file.

(def-functoid 'HAAR-CINT '(cgog_ cgof_)
  '(+ ((HAAR-INTEGRAL cgog_) (VNB-LAMBDA cgox_ (PTS (METRIC-GROUP-MS cgog_)) (REAL-PART (cgof_ cgox_))))
      (* +i ((HAAR-INTEGRAL cgog_) (VNB-LAMBDA cgox_ (PTS (METRIC-GROUP-MS cgog_)) (IMAG-PART (cgof_ cgox_)))))))

(def-functoid 'HAAR-CIP '(cgog_ cgof_ cgoh_)
  '(HAAR-CINT cgog_ (VNB-LAMBDA cgox_ (PTS (METRIC-GROUP-MS cgog_))
                      (* (cgof_ cgox_) (conjugate (cgoh_ cgox_))))))

(def-functoid 'UREP-FIXED '(cgog_ cgov_ cgop_)
  '(SEP cgoy_ (VEC cgov_)
     (FORALL cgoa_ (IMPLIES (IN cgoa_ (PTS (METRIC-GROUP-MS cgog_))) (= ((cgop_ cgoa_) cgoy_) cgoy_)))))

(def-functoid 'UREP-AVG '(cgog_ cgov_ cgop_)
  '(IOTA cgos_ (AND (IN cgos_ (BOUNDED-OPS cgov_ cgov_))
     (FORALL cgoy_ (IMPLIES (IN cgoy_ (VEC cgov_)) (FORALL cgoz_ (IMPLIES (IN cgoz_ (VEC cgov_))
       (= ((IP cgov_) (cgos_ cgoy_) cgoz_) (HAAR-CINT cgog_ (UREP-COEFF cgog_ cgov_ cgop_ cgoy_ cgoz_))))))))))

;;; Notation -- read by wff->english / the proof reader (operators.scm).
(notation! 'HAAR-CINT 'kind 'functoid 'arity 2 'english "the Haar integral of $2 over $1"
           'tex "\\int_{$1} {$2}\\,d\\mu")
(notation! 'HAAR-CIP 'kind 'functoid 'arity 3 'english "the inner product of $2 and $3 in L^2($1)"
           'tex "\\langle {$2} \\mid {$3} \\rangle")
(notation! 'UREP-FIXED 'kind 'functoid 'arity 3 'english "the vectors fixed by $3")
(notation! 'UREP-AVG 'kind 'functoid 'arity 3 'english "the averaging operator of $3" 'tex "P_{$3}")
