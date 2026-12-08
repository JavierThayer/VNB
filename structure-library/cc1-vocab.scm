;;; cc1-vocab.scm -- CC-1 (wave FT3): th-main 7.4, constant-coefficient operators on L^2(R^n).
;;; DEFINITIONS ONLY: no proof, no support, no axiom.  Agent CC-1, worker-10.
;;; DESTINATION: structure-library/cc1-vocab.scm.  Library: compact-groups (L2-OMEGA is a CL2D-HILBERT and
;;; MULT-GRAPH is stated with CL2D, both compact-groups).
;;; Load window: after structure-library/d1c-vocab (L2-OMEGA, LEB-ON), ccm-vocab (UNITARY-CONJ-GRAPH),
;;; ccm-mult-vocab (MULT-GRAPH), fla-vocab (LEB, RN-MS), flb-vocab (RN-ENORM); before theorem-library/cc1-ess.
;;;
;;;   FN-OF-D(n, r, f)     th-main 7.4: f(D) = F^ M(f) F for f : R^n -> R Borel, as a graph in L^2(R^n) =
;;;                        L2-OMEGA(n, R^n).  The parameter r is the Fourier-Plancherel unitary F~ on L^2(R^n)
;;;                        (FT-PL); the graph is UNITARY-CONJ-GRAPH(L^2, r, M(f)): the pairs (a, b) with
;;;                        (r a, r b) in M(f), i.e. a in dom f(D) iff F~ a in dom M(f), and f(D) a = F~^-1 (f F~ a).
;;;   IS-POLY-GROWTH(n, f) th-main 7.4: |f(t)| <= C (1 + |t|)^m on R^n for some C > 0 and m in NN (|t| the
;;;                        Euclidean norm RN-ENORM).
;;;
;;; Binders cc1v*_ (cc1vc_ cc1vm_ cc1vt_), used by no other file.

(def-functoid 'FN-OF-D '(n r f)
  '(UNITARY-CONJ-GRAPH (L2-OMEGA n (FUN (INTERVAL 1 n) RR)) r
     (MULT-GRAPH (FUN (INTERVAL 1 n) RR) (BOREL-SETS (RN-MS n)) (LEB-ON n (FUN (INTERVAL 1 n) RR)) f)))
(notation! 'FN-OF-D 'kind 'functoid 'arity 3
           'english "the operator $3(D) on L^2(R^$1), conjugate of M($3) by the Fourier-Plancherel unitary $2"
           'noun "$3(D)" 'tex "{$3}(D)")

(def-predicate 'IS-POLY-GROWTH '(n f)
  '(FORSOME cc1vc_ (AND (IN cc1vc_ RR) (AND (< 0 cc1vc_)
     (FORSOME cc1vm_ (AND (IN cc1vm_ NN)
       (FORALL cc1vt_ (IMPLIES (IN cc1vt_ (FUN (INTERVAL 1 n) RR))
         (<= (abs (f cc1vt_)) (* cc1vc_ (power (+ 1 (RN-ENORM n cc1vt_)) cc1vm_)))))))))))
(notation! 'IS-POLY-GROWTH 'kind 'predicate 'arity 2
           'english "$2 has polynomial growth on R^$1")
