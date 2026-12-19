;;; elliptic-vocab.scm -- vocabulary for elliptic operators on R^n, th-main sec. 9.1 (PARTIAL-B49, 2026-12-15).
;;; A differential operator is a map p of the test functions of R^n; its weak extension w |-> (phi |-> w(p* phi)), p* the formal adjoint,
;;; acts on the generalized functions.

(def-predicate 'IS-SOBOLEV-BOUNDED '(sbon_ sboq_ sbok_)
  '(FORALL sbos_ (IMPLIES (IN sbos_ RR)
     (FORSOME sboc_ (AND (IN sboc_ RR) (AND (<= 0 sboc_)
       (FORALL sbof_ (IMPLIES (IN sbof_ (TEST-FNS sbon_ (FUN (INTERVAL 1 sbon_) RR)))
         (<= (SOBOLEV-NORM sbon_ (- sbos_ sbok_) (GEN-LAMBDA sbon_ (FUN (INTERVAL 1 sbon_) RR) (sboq_ sbof_)))
             (* sboc_ (SOBOLEV-NORM sbon_ sbos_ (GEN-LAMBDA sbon_ (FUN (INTERVAL 1 sbon_) RR) sbof_))))))))))))
(notation! 'IS-SOBOLEV-BOUNDED 'kind 'predicate 'arity 3
           'english "$2 maps the test functions of R^$1 continuously from the norm of order s to the norm of order s - $3, for every real s")

(def-functoid 'SOBOLEV-OPS '(sbon_ sbok_)
  '(SEP sboq_ (FUN (TEST-FNS sbon_ (FUN (INTERVAL 1 sbon_) RR)) (TEST-FNS sbon_ (FUN (INTERVAL 1 sbon_) RR)))
     (AND (IS-DIFF-OP-MIN sbon_ (FUN (INTERVAL 1 sbon_) RR) sboq_)
       (AND (IS-SOBOLEV-BOUNDED sbon_ sboq_ sbok_)
         (FORALL sboi_ (IMPLIES (IN sboi_ (INTERVAL 1 sbon_))
           (FORALL sbor_ (IMPLIES (IN sbor_ (FUN (TEST-FNS sbon_ (FUN (INTERVAL 1 sbon_) RR)) (TEST-FNS sbon_ (FUN (INTERVAL 1 sbon_) RR))))
             (IMPLIES (FORALL sbof_ (IMPLIES (IN sbof_ (TEST-FNS sbon_ (FUN (INTERVAL 1 sbon_) RR)))
                        (FORALL sboy_ (IMPLIES (IN sboy_ (FUN (INTERVAL 1 sbon_) RR))
                          (= ((sbor_ sbof_) sboy_)
                             (- ((PARTIAL-D sbon_ (FUN (INTERVAL 1 sbon_) RR) sboi_ (sboq_ sbof_)) sboy_)
                                ((sboq_ (PARTIAL-D sbon_ (FUN (INTERVAL 1 sbon_) RR) sboi_ sbof_)) sboy_)))))))
               (IS-SOBOLEV-BOUNDED sbon_ sbor_ sbok_))))))))))
(notation! 'SOBOLEV-OPS 'kind 'functoid 'arity 2
           'english "the differential operators on the test functions of R^$1 that are, together with their commutators with the partial derivatives, of order at most $2 for the Sobolev norms")
