;;; klk-vocab.scm -- THE WEAK (PETTIS) VECTOR INTEGRAL of th-main 3.8 (Karhunen-Loeve).  Agent KL-KL, 2026-12-02.
;;; Destination: structure-library/kl-kl-vocab.scm.  Library: operator-algebras.  Vocabulary only: no proof.
;;; Load window: anywhere after COMPLEX-INTEGRAL, BOREL-SETS and the complex inner product space vocabulary.
;;;
;;; T a metric space with a measure mu on its Borel sets, H a complex inner product space, X : T -> H,
;;; phi : T -> C.  y in H is THE WEAK INTEGRAL  y = int_T phi(t) X_t dmu(t)  when, for every w in H,
;;;      <y | w> = int_T phi(t) <X_t | w> dmu(t)
;;; (th-main: the inner product is linear in its first argument, conjugate linear in the second).
;;; The integral is COMPLEX-INTEGRAL over (PTS s, BOREL-SETS s, mu).  Uniqueness and existence (H Hilbert,
;;; T compact, mu finite, phi and X continuous) are theorems of theorem-library/kl-kl-weak.scm.

(def-predicate 'IS-WEAK-INTEGRAL '(klks_ klkv_ klkmu_ klkph_ klkxp_ klky_)
  '(AND (IN klky_ (VEC klkv_))
        (FORALL klkw_ (IMPLIES (IN klkw_ (VEC klkv_))
          (= ((IP klkv_) klky_ klkw_)
             (COMPLEX-INTEGRAL (PTS klks_) (BOREL-SETS klks_) klkmu_
               (VNB-LAMBDA klkt_ (PTS klks_) (* (klkph_ klkt_) ((IP klkv_) (klkxp_ klkt_) klkw_)))))))))
(notation! 'IS-WEAK-INTEGRAL 'kind 'predicate 'arity 6
           'english "$6 is the weak integral over $1 of $4(t) $5(t) d$3(t) in $2"
           'tex "{$6} = \\int_{$1} {$4}(t)\\, {$5}(t)\\, d{$3}(t) \\text{ (weakly, in } {$2})")
