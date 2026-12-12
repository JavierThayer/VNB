;;; d1c-vocab.scm -- DO-1C (wave FT3): th-main 6.2, the L^2 operators of a differential operator.
;;; DEFINITIONS ONLY: no proof, no support, no axiom.  Agent DO-1C, worker-10.
;;; DESTINATION: structure-library/d1c-vocab.scm.  Library: compact-groups (L2-OMEGA is a CL2D-HILBERT,
;;; whose vocabulary cl2-direct-vocab sits in compact-groups; GEN-LAMBDA / GEN-TRANSPOSE are operator-algebras).
;;; Load window: after structure-library/cl2-direct-vocab, gf1-vocab, do1-vocab, fla-vocab (LEB, RN-MS),
;;; fpt-vocab (TEST-FNS); before theorem-library/d1c-l2.scm.
;;;
;;;   LEB-ON(n, u)        the Lebesgue measure of R^n restricted to u: E |-> LEB(n)(E meet u) on the Borel sets
;;;                       of R^n, written as the measure with density 1_u, E |-> int 1_u 1_E dLEB(n)
;;;                       (density-measure), so that the tree's density theorems apply to it as stated.
;;;                       L^2 of it is L^2(u): two functions on R^n are identified when they agree a.e. on u.
;;;   L2-OMEGA(n, u)      L^2(u) of th-main 6.2: CL2D-HILBERT(R^n, Borel, LEB-ON(n, u)).
;;;   TEST-GRAPH(n, u, q) the graph in L^2(u) x L^2(u) of an operator q on C_0^inf(u) (the minimal-domain
;;;                       operator of Def 6.7 when q = DIFF-OP): the pairs ([phi], [q phi]) of classes of the
;;;                       zero extensions, phi in TEST-FNS(n, u).
;;;   WEAK-MAX-GRAPH(n, u, q)  the pairs ([f], [g]) of L^2(u) with Lambda_g = q^t Lambda_f on C_0^inf(u), where
;;;                       q^t w (phi) = w(q phi) (GEN-TRANSPOSE).  For q = P this is the weak extension of P^0
;;;                       restricted to L^2 (th-main Prop 6.13: P^0~ u (phi) = u(P^00 phi) = u(P phi)); for
;;;                       q = P^0 it is the maximal operator of P (P~ on L^2).
;;;
;;; Binders dcl*_ (dcle_ dclp_ dclf_ dclg_ dclt_), used by no other file.

(def-functoid 'LEB-ON '(n u)
  '(VNB-LAMBDA dcle_ (BOREL-SETS (RN-MS n))
     (INTEGRAL (FUN (INTERVAL 1 n) RR) (BOREL-SETS (RN-MS n)) (LEB n)
       (PTWISE-ETIMES (FUN (INTERVAL 1 n) RR) (INDICATOR (FUN (INTERVAL 1 n) RR) u)
                      (INDICATOR (FUN (INTERVAL 1 n) RR) dcle_)))))
(notation! 'LEB-ON 'kind 'functoid 'arity 2
           'english "the Lebesgue measure of R^$1 restricted to $2"
           'noun "lambda_$2")

(def-functoid 'L2-OMEGA '(n u)
  '(CL2D-HILBERT (FUN (INTERVAL 1 n) RR) (BOREL-SETS (RN-MS n)) (LEB-ON n u)))
(notation! 'L2-OMEGA 'kind 'functoid 'arity 2
           'english "the complex Hilbert space L^2 of the open set $2 of R^$1"
           'noun "L^2($2)"
           'tex "\\mathbf{L}^{2}($2)")   ; FNSPACE-2

(def-functoid 'TEST-GRAPH '(n u q)
  '(SEP dclp_ (CARTESIAN (VEC (L2-OMEGA n u)) (VEC (L2-OMEGA n u)))
     (FORSOME dclf_ (AND (IN dclf_ (TEST-FNS n u))
       (AND (= (NTH 1 dclp_)
               (CL2D-CLASS (FUN (INTERVAL 1 n) RR) (BOREL-SETS (RN-MS n)) (LEB-ON n u)
                           (ZERO-EXTEND u (FUN (INTERVAL 1 n) RR) dclf_)))
            (= (NTH 2 dclp_)
               (CL2D-CLASS (FUN (INTERVAL 1 n) RR) (BOREL-SETS (RN-MS n)) (LEB-ON n u)
                           (ZERO-EXTEND u (FUN (INTERVAL 1 n) RR) (q dclf_)))))))))
(notation! 'TEST-GRAPH 'kind 'functoid 'arity 3
           'english "the graph in L^2($2) of the operator $3 with domain the test functions on $2 in R^$1")

(def-functoid 'WEAK-MAX-GRAPH '(n u q)
  '(SEP dclp_ (CARTESIAN (VEC (L2-OMEGA n u)) (VEC (L2-OMEGA n u)))
     (FORSOME dclf_ (AND (IN dclf_ (CL2D-SET (FUN (INTERVAL 1 n) RR) (BOREL-SETS (RN-MS n)) (LEB-ON n u)))
       (FORSOME dclg_ (AND (IN dclg_ (CL2D-SET (FUN (INTERVAL 1 n) RR) (BOREL-SETS (RN-MS n)) (LEB-ON n u)))
         (AND (= (NTH 1 dclp_) (CL2D-CLASS (FUN (INTERVAL 1 n) RR) (BOREL-SETS (RN-MS n)) (LEB-ON n u) dclf_))
           (AND (= (NTH 2 dclp_) (CL2D-CLASS (FUN (INTERVAL 1 n) RR) (BOREL-SETS (RN-MS n)) (LEB-ON n u) dclg_))
                (FORALL dclt_ (IMPLIES (IN dclt_ (TEST-FNS n u))
                  (= ((GEN-LAMBDA n u dclg_) dclt_)
                     ((GEN-TRANSPOSE n u q (GEN-LAMBDA n u dclf_)) dclt_))))))))))))
(notation! 'WEAK-MAX-GRAPH 'kind 'functoid 'arity 3
           'english "the pairs (f, g) of L^2($2) with Lambda_g = Lambda_f o $3 on the test functions on $2 in R^$1")
