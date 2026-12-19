;;; do1-vocab.scm -- DIFFERENTIAL OPERATORS ON AN OPEN SUBSET OF R^n (th-main 6.2).  DEFINITIONS ONLY.
;;; Agent DO-1, wave FT3 (2026-12-07), plan row 14 of scratchpad/triage/FOURIER-MAP-REPORT.md.
;;; DESTINATION: structure-library/do1-vocab.scm.  Library: operator-algebras (it uses GF-1's GEN-LAMBDA,
;;; operator-algebras, and FT-PART's MI-DERIV / TEST-FNS).  Load window: after structure-library/gf1-vocab and
;;; structure-library/fpt-vocab; before theorem-library/do1-*.scm.
;;;
;;; A point of R^n is an element of FUN(INTERVAL(1, n), RR); u is an open subset for NVS-METRIC-SPACE(RN(n));
;;; T = TEST-FNS(n, u) = C_0^infty(u); a multi-index is an element of FUN(INTERVAL(1, n), NN); d^al = MI-DERIV;
;;; finite sums of complex numbers are FINSUM over NORMED-AG-AS-ABELIAN-GROUP(CC-NAG) (as FT-BUMP3, FT-PART2).
;;; The pairing <f | g> of L^2(u) is GF-1's GEN-LAMBDA(n, u, f)(g) = int_u f conj(g) dx.
;;;
;;;   MI-BALL(n, m)                 the multi-indices al with |al| <= m (the index set of th-main (6.1))
;;;   IS-DIFF-COEFFS(n, u, m, a)    a assigns to each al in MI-BALL(n, m) a smooth function a(al) on u
;;;   DIFF-OP-APPLY(n, u, m, a, f)  the function x |-> sum_{|al| <= m} a(al)(x) (d^al f)(x)   (th-main (6.1))
;;;   DIFF-OP(n, u, m, a)           P = DIFF-OP-APPLY(n, u, m, a, .) on C_0^infty(u), the operator with minimal
;;;                                 domain (Def 6.7)
;;;   IS-DIFF-OP-MIN(n, u, p)       Def 6.7: p maps C_0^infty(u) into itself and is given by (6.1) for some m, a
;;;   IS-TEST-LINEAR(n, u, q)       q : C_0^infty(u) -> C_0^infty(u) is linear (pointwise on u)
;;;   FORMAL-ADJ-APPLY(n, u, m, a, f) the function x |-> sum_{|al| <= m} (-1)^|al| d^al(conj(a(al)) f)(x)  ((6.4))
;;;   FORMAL-ADJOINT(n, u, m, a)    P^0 = FORMAL-ADJ-APPLY(n, u, m, a, .) on C_0^infty(u)
;;;   IS-FORMAL-ADJOINT(n, u, p, q) (6.2): <p phi | psi> = <phi | q psi> for all test functions phi, psi
;;;   GEN-TRANSPOSE(n, u, q, w)     the generalized function phi |-> w(q phi)
;;;   WEAK-EXT(n, u, m, a, w)       Def 6.11: the weak extension P~ w (phi) = w(P^0 phi)
;;;   GEN-DERIV(n, u, al, w)        the weak derivative d^al w (phi) = (-1)^|al| w(d^al phi): WEAK-EXT for P = d^al,
;;;                                 whose formal adjoint is (-1)^|al| d^al
;;;   IS-WEAK-DERIV(n, u, al, f, g) g is the weak derivative d^al f: d^al Lambda_f = Lambda_g
;;;   LP-FNS(n, u, p)               L^p(u) as functions: measurable (extended by zero) with finite p-norm
;;;   SOBOLEV-W(n, u, m, p)         Def 6.17: W^{m,p}(u), the f in L^p(u) whose weak derivatives d^al f,
;;;                                 |al| <= m, are in L^p(u)
;;;
;;; BINDERS: every bound name starts with `dov' and ends with `_', used by no other body in the tree.

(def-functoid 'MI-BALL '(n m)
  '(SEP dova_ (FUN (INTERVAL 1 n) NN) (<= (MI-ABS n dova_) m)))
(notation! 'MI-BALL 'kind 'functoid 'arity 2
           'english "the multi-indices on [1, $1] of order at most $2")

(def-predicate 'IS-DIFF-COEFFS '(n u m a)
  '(AND (IN a (FUN (MI-BALL n m) (FUN u CC)))
        (FORALL dova_ (IMPLIES (IN dova_ (MI-BALL n m)) (IS-SMOOTH-ON n u (a dova_))))))
(notation! 'IS-DIFF-COEFFS 'kind 'predicate 'arity 4
           'english "$4 is a family of smooth coefficients on the open set $2 of R^$1 indexed by the multi-indices of order at most $3")

(def-functoid 'DIFF-OP-APPLY '(n u m a f)
  '(VNB-LAMBDA dovx_ u
     (FINSUM (NORMED-AG-AS-ABELIAN-GROUP CC-NAG)
       (VNB-LAMBDA dova_ (MI-BALL n m) (* ((a dova_) dovx_) ((MI-DERIV n u dova_ f) dovx_)))
       (MI-BALL n m))))
(notation! 'DIFF-OP-APPLY 'kind 'functoid 'arity 5
           'english "the differential operator with coefficients $4 of order at most $3 applied to $5 on $2 in R^$1")

(def-functoid 'DIFF-OP '(n u m a)
  '(VNB-LAMBDA dovp_ (TEST-FNS n u) (DIFF-OP-APPLY n u m a dovp_)))
(notation! 'DIFF-OP 'kind 'functoid 'arity 4
           'english "the differential operator with minimal domain with coefficients $4 of order at most $3 on $2 in R^$1")

(def-predicate 'IS-DIFF-OP-MIN '(n u p)
  '(AND (IN p (FUN (TEST-FNS n u) (TEST-FNS n u)))
        (FORSOME dovm_ (AND (IN dovm_ NN)
          (FORSOME dovc_ (AND (IS-DIFF-COEFFS n u dovm_ dovc_)
            (FORALL dovp_ (IMPLIES (IN dovp_ (TEST-FNS n u))
              (= (p dovp_) (DIFF-OP-APPLY n u dovm_ dovc_ dovp_))))))))))
(notation! 'IS-DIFF-OP-MIN 'kind 'predicate 'arity 3
           'english "$3 is a differential operator with minimal domain on the open set $2 of R^$1")

(def-predicate 'IS-TEST-LINEAR '(n u q)
  '(AND (IN q (FUN (TEST-FNS n u) (TEST-FNS n u)))
        (FORALL dovc_ (IMPLIES (IN dovc_ CC)
          (FORALL dovp_ (IMPLIES (IN dovp_ (TEST-FNS n u))
            (FORALL dovq_ (IMPLIES (IN dovq_ (TEST-FNS n u))
              (FORALL dovx_ (IMPLIES (IN dovx_ u)
                (= ((q (VNB-LAMBDA gfgy_ u (+ (* dovc_ (dovp_ gfgy_)) (dovq_ gfgy_)))) dovx_)
                   (+ (* dovc_ ((q dovp_) dovx_)) ((q dovq_) dovx_)))))))))))))
(notation! 'IS-TEST-LINEAR 'kind 'predicate 'arity 3
           'english "$3 is a linear operator on the test functions on $2 in R^$1")

(def-functoid 'FORMAL-ADJ-APPLY '(n u m a f)
  '(VNB-LAMBDA dovx_ u
     (FINSUM (NORMED-AG-AS-ABELIAN-GROUP CC-NAG)
       (VNB-LAMBDA dova_ (MI-BALL n m)
         (* (power -1 (MI-ABS n dova_))
            ((MI-DERIV n u dova_ (VNB-LAMBDA dovy_ u (* (conjugate ((a dova_) dovy_)) (f dovy_)))) dovx_)))
       (MI-BALL n m))))
(notation! 'FORMAL-ADJ-APPLY 'kind 'functoid 'arity 5
           'english "the formal adjoint of the differential operator with coefficients $4 of order at most $3 applied to $5 on $2 in R^$1")

(def-functoid 'FORMAL-ADJOINT '(n u m a)
  '(VNB-LAMBDA dovp_ (TEST-FNS n u) (FORMAL-ADJ-APPLY n u m a dovp_)))
(notation! 'FORMAL-ADJOINT 'kind 'functoid 'arity 4
           'english "the formal adjoint of the differential operator with coefficients $4 of order at most $3 on $2 in R^$1")

(def-predicate 'IS-FORMAL-ADJOINT '(n u p q)
  '(AND (IN p (FUN (TEST-FNS n u) (TEST-FNS n u)))
        (AND (IN q (FUN (TEST-FNS n u) (TEST-FNS n u)))
             (FORALL dovp_ (IMPLIES (IN dovp_ (TEST-FNS n u))
               (FORALL dovq_ (IMPLIES (IN dovq_ (TEST-FNS n u))
                 (= ((GEN-LAMBDA n u (p dovp_)) dovq_) ((GEN-LAMBDA n u dovp_) (q dovq_))))))))))
(notation! 'IS-FORMAL-ADJOINT 'kind 'predicate 'arity 4
           'english "$4 is a formal adjoint of $3 on the test functions on $2 in R^$1")

(def-functoid 'GEN-TRANSPOSE '(n u q w)
  '(VNB-LAMBDA dovp_ (TEST-FNS n u) (w (q dovp_))))
(notation! 'GEN-TRANSPOSE 'kind 'functoid 'arity 4
           'english "the generalized function phi |-> $4($3 phi) on $2 in R^$1")

(def-functoid 'WEAK-EXT '(n u m a w)
  '(GEN-TRANSPOSE n u (FORMAL-ADJOINT n u m a) w))
(notation! 'WEAK-EXT 'kind 'functoid 'arity 5
           'english "the weak extension of the differential operator with coefficients $4 of order at most $3 applied to the generalized function $5 on $2 in R^$1")

(def-functoid 'GEN-DERIV '(n u al w)
  '(VNB-LAMBDA dovp_ (TEST-FNS n u) (* (power -1 (MI-ABS n al)) (w (MI-DERIV n u al dovp_)))))
(notation! 'GEN-DERIV 'kind 'functoid 'arity 4
           'english "the weak derivative of multi-index $3 of the generalized function $4 on $2 in R^$1")

(def-predicate 'IS-WEAK-DERIV '(n u al f g)
  '(FORALL dovp_ (IMPLIES (IN dovp_ (TEST-FNS n u))
     (= ((GEN-LAMBDA n u g) dovp_) ((GEN-DERIV n u al (GEN-LAMBDA n u f)) dovp_)))))
(notation! 'IS-WEAK-DERIV 'kind 'predicate 'arity 5
           'english "$5 is the weak derivative of multi-index $3 of $4 on $2 in R^$1")

(def-functoid 'LP-FNS '(n u p)
  '(SEP dovf_ (FUN u CC)
     (AND (IS-COMPLEX-MEASURABLE-FN (FUN (INTERVAL 1 n) RR) (BOREL-SETS (RN-MS n))
                                    (ZERO-EXTEND u (FUN (INTERVAL 1 n) RR) dovf_))
          (IN (EP-NORM (FUN (INTERVAL 1 n) RR) (BOREL-SETS (RN-MS n)) (LEB n) p
                       (VNB-LAMBDA dovx_ (FUN (INTERVAL 1 n) RR)
                         (magnitude (IF (IN dovx_ u) (dovf_ dovx_) 0))))
              RR))))
(notation! 'LP-FNS 'kind 'functoid 'arity 3
           'english "the complex functions of finite $3-norm on the open set $2 of R^$1"
           'noun "L^$3($2)"
           'tex "\\mathcal{L}^{$3}($2)")   ; FNSPACE-2: a set of functions (the a.e.-setoid level)

(def-functoid 'SOBOLEV-W '(n u m p)
  '(SEP dovf_ (LP-FNS n u p)
     (FORALL dova_ (IMPLIES (IN dova_ (MI-BALL n m))
       (FORSOME dovg_ (AND (IN dovg_ (LP-FNS n u p)) (IS-WEAK-DERIV n u dova_ dovf_ dovg_)))))))
(notation! 'SOBOLEV-W 'kind 'functoid 'arity 4
           'english "the Sobolev space of order $3 modelled on L^$4 of the open set $2 of R^$1"
           'noun "W^{$3,$4}($2)"
           'tex "\\mathcal{W}^{$3,$4}($2)")   ; FNSPACE-2: a set of functions
