;;; qgrp-vocab.scm -- RIGHT COSETS, THE COSET SETOIDS, AND THE QUOTIENT GROUP G/N (agent QGRP, 2026-12-10).
;;; DEFINITIONS ONLY; the theorems are in qgrp-laws.scm (library algebra) and qgrp-bridge.scm (library
;;; linear-algebra).  Destination: structure-library/qgrp-vocab.scm.  Library: algebra.
;;; LOAD WINDOW: after structure-library/group-cosets-vocab (LEFT-COSET, LEFT-COSETS), cg2-vocab (IS-SUBGROUP,
;;; IS-NORMAL-SUBGROUP) and setoid (CLASS, QUOTIENT, DESCEND, DESCEND2); before theorem-library/qgrp-laws.
;;;
;;;   RIGHT-COSET(G, a, H)      Ha = {y a : y in H}, the mirror of LEFT-COSET
;;;   RIGHT-COSETS(G, H)        the set of right cosets Ha, a in G
;;;   LEFT-COSET-SETOID(G, N)   CARR G with a ~ b iff a^-1 b in N; its classes are the left cosets aN
;;;   RIGHT-COSET-SETOID(G, N)  CARR G with a ~ b iff a b^-1 in N; its classes are the right cosets Na
;;;                             (the relation of QMOD-SETOID read in a group: QUOTIENT-AG's congruence)
;;;   SET-INVERSE(G, X)         X^-1 = {z in G : z^-1 in X}, the elementwise inverse of X (X a subset of G)
;;;   QUOTIENT-GROUP(G, N)      G/N for a normal subgroup N: the classes of LEFT-COSET-SETOID(G, N), with
;;;                             [a][b] = [ab] (DESCEND2), identity [e], inverse [a]^-1 = [a^-1] (DESCEND)
;;;
;;; The relations are SEPs over CARTESIAN(CARR G, CARR G) read through NTH, the shape of QMOD-REL
;;; (la-z3-vocab), so that RIGHT-COSET-SETOID(G, H) of an abelian G is QMOD-SETOID(AG-ZZ-MODULE G, H) after the
;;; read-offs of AG-ZZ-MODULE (qgrp-bridge.scm).
;;; BINDERS: qcg_ qch_ qca_ qcx_ qcy_ qcc_ qcp_ qcz_ qcw_ qcm_ qcq_ (names no other definition, statement or driver
;;; uses).
(def-functoid 'RIGHT-COSET '(qcg_ qca_ qch_)
  '(SEP qcx_ (CARR qcg_) (FORSOME qcy_ (AND (IN qcy_ qch_) (= qcx_ ((OPR qcg_) qcy_ qca_))))))
(notation! 'RIGHT-COSET 'kind 'functoid 'arity 3 'english "the right coset of $3 by $2 in $1" 'tex "{$3}{$2}")
(def-functoid 'RIGHT-COSETS '(qcg_ qch_)
  '(SEP qcc_ (POWER (CARR qcg_)) (FORSOME qca_ (AND (IN qca_ (CARR qcg_)) (= qcc_ (RIGHT-COSET qcg_ qca_ qch_))))))
(notation! 'RIGHT-COSETS 'kind 'functoid 'arity 2 'english "the set of right cosets of $2 in $1"
           'tex "{$2}\\backslash {$1}")
(def-functoid 'LEFT-COSET-SETOID '(qcg_ qch_)
  '(LIST (CARR qcg_)
         (SEP qcp_ (CARTESIAN (CARR qcg_) (CARR qcg_))
              (IN ((OPR qcg_) ((INV qcg_) (NTH 1 qcp_)) (NTH 2 qcp_)) qch_))))
(notation! 'LEFT-COSET-SETOID 'kind 'functoid 'arity 2
           'english "$1 under the left coset relation of $2"
           'tex "\\left({$1}, \\sim^{\\ell}_{{$2}}\\right)")
(def-functoid 'RIGHT-COSET-SETOID '(qcg_ qch_)
  '(LIST (CARR qcg_)
         (SEP qcp_ (CARTESIAN (CARR qcg_) (CARR qcg_))
              (IN ((OPR qcg_) (NTH 1 qcp_) ((INV qcg_) (NTH 2 qcp_))) qch_))))
(notation! 'RIGHT-COSET-SETOID 'kind 'functoid 'arity 2
           'english "$1 under the right coset relation of $2"
           'tex "\\left({$1}, \\sim^{r}_{{$2}}\\right)")
(def-functoid 'SET-INVERSE '(qcg_ qcw_)
  '(SEP qcz_ (CARR qcg_) (IN ((INV qcg_) qcz_) qcw_)))
(notation! 'SET-INVERSE 'kind 'functoid 'arity 2 'english "the set of inverses of the elements of $2 in $1"
           'tex "{$2}^{-1}")
(def-functoid 'QUOTIENT-GROUP '(qcg_ qch_)
  '(LIST (QUOTIENT (LEFT-COSET-SETOID qcg_ qch_))
         (DESCEND2 (LEFT-COSET-SETOID qcg_ qch_)
                   (VNB-LAMBDA (LIST qcm_ qcq_) (CARTESIAN (CARR qcg_) (CARR qcg_))
                     (CLASS (LEFT-COSET-SETOID qcg_ qch_) ((OPR qcg_) qcm_ qcq_))))
         (CLASS (LEFT-COSET-SETOID qcg_ qch_) (IDEN qcg_))
         (DESCEND (LEFT-COSET-SETOID qcg_ qch_)
                  (VNB-LAMBDA qcm_ (CARR qcg_) (CLASS (LEFT-COSET-SETOID qcg_ qch_) ((INV qcg_) qcm_))))))
(notation! 'QUOTIENT-GROUP 'kind 'functoid 'arity 2 'english "the quotient group $1/$2" 'tex "{$1}/{$2}")
;;; the TeX of the existing LEFT-COSET (group-cosets-vocab); the integrator may move this line there
(notation! 'LEFT-COSET 'tex "{$2}{$3}")
