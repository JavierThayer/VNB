;;; fb4-vocab.scm -- AN EXHAUSTION OF AN OPEN SET OF R^n BY COMPACTS; LOCALLY FINITE FAMILIES OF FUNCTIONS AND
;;; THEIR SUMS.  DEFINITIONS ONLY.
;;; Agent FT-BUMP4, wave FT3 (2026-12-07), plan row 7 (the locally finite partition of unity).
;;; New definitions, the user's to confirm.  DESTINATION: structure-library/fb4-vocab.scm.  Library: analysis.
;;; Load window: after structure-library/fpt-vocab (FT-PART: FN-SUPPORT, TEST-FNS) and structure-library/rn-vocab
;;; (RN); before theorem-library/fb4-exh.
;;;
;;; E = NVS-METRIC-SPACE(RN(n)) (the sup metric), 0 = VZERO(RN(n)).
;;;
;;;   RN-EXHAUST(n, u, m)   K_m = { x in u : d(0, x) + 2 <= m and BALL(E, x, 1/(m+1)) inside u }.  For u open
;;;                         (theorem-library/fb4-exh.scm): K_m is compact, K_m lies in the interior of K_{m+1},
;;;                         and the K_m cover u.  The offset 2 makes K_0 = K_1 = EMPTY-SET, so the compact shells
;;;                         K_{m+2} \ interior K_{m+1} (m in NN) cover u without a separate first shell.
;;;   IS-LOC-FINITE(n, u, jj, F)  F in FUN(jj, FUN(u, CC)) is a locally finite family on u: every x in u has a
;;;                         ball B(x, r), r > 0, meeting {F(j) /= 0} for finitely many j only.
;;;   LF-NZ(jj, F, y)       { j in jj : F(j)(y) /= 0 }, the indices of the terms not vanishing at y.
;;;   LF-SUM(u, jj, F)      the function y |-> sum_{j in LF-NZ(jj, F, y)} F(j)(y) on u (complex values,
;;;                         AG = NORMED-AG-AS-ABELIAN-GROUP(CC-NAG)): the pointwise sum of the family, a finite
;;;                         sum at each point when the family is locally finite.
;;;
;;; BINDERS: every bound name starts with `fb4' and ends with `_', used by no other body in the tree.

(def-functoid 'RN-EXHAUST '(n u m)
  '(SEP fb4ex_ u
     (AND (<= (+ ((DIST (NVS-METRIC-SPACE (RN n))) (VZERO (RN n)) fb4ex_) 2) m)
          (SUBSET (BALL (NVS-METRIC-SPACE (RN n)) fb4ex_ (RECIP (+ m 1))) u))))
(notation! 'RN-EXHAUST 'kind 'functoid 'arity 3
           'english "the $3-th compact of the exhaustion of the open set $2 of R^$1")

(def-functoid 'LF-NZ '(jj F y)
  '(SEP fb4nj_ jj (NOT (= ((F fb4nj_) y) 0))))
(notation! 'LF-NZ 'kind 'functoid 'arity 3
           'english "the indices j in $1 with $2(j)($3) /= 0")

(def-predicate 'IS-LOC-FINITE '(n u jj F)
  '(AND (IN F (FUN jj (FUN u CC)))
        (FORALL fb4lx_ (IMPLIES (IN fb4lx_ u)
          (FORSOME fb4lr_
            (AND (POS-RR fb4lr_)
                 (IN (CARD (SEP fb4lj_ jj
                             (FORSOME fb4ly_
                               (AND (IN fb4ly_ u)
                                    (AND (IN fb4ly_ (BALL (NVS-METRIC-SPACE (RN n)) fb4lx_ fb4lr_))
                                         (NOT (= ((F fb4lj_) fb4ly_) 0)))))))
                     NN)))))))
(notation! 'IS-LOC-FINITE 'kind 'predicate 'arity 4
           'english "the family $4 of functions on $2, indexed by $3, is locally finite in R^$1")

(def-functoid 'LF-SUM '(u jj F)
  '(VNB-LAMBDA fb4sy_ u
     (FINSUM (NORMED-AG-AS-ABELIAN-GROUP CC-NAG)
             (VNB-LAMBDA fb4sj_ jj ((F fb4sj_) fb4sy_))
             (LF-NZ jj F fb4sy_))))
(notation! 'LF-SUM 'kind 'functoid 'arity 3
           'english "the pointwise sum on $1 of the family $3 indexed by $2")
