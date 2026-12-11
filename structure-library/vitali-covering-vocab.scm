;;; mmi-vocab.scm -- the greedy sequence of Vitali's covering theorem (construction-of-measures.pdf ch. 7 s.2.2,
;;; Theorem 7.40).  DEFINITIONS ONLY.  Bundle MC7-F (wave M67, 2026-12-08).  Helper prefix mmi-.
;;; DESTINATION: structure-library/vitali-covering-vocab.scm.  Library: measure.
;;; Load window: after structure-library/metric-topology (CLOSED-BALL), the ESUP definition
;;; (extended-reals-pos) and ORD-SEGMENT; before theorem-library/vitali-covering.scm (mmi-vitali.scm).
;;;
;;; VITALI-REST(s, u, x, r, k)      U minus the first k closed balls: U \ (V_0 u ... u V_(k-1)),
;;;                                 V_i = closed-ball(s, x(i), r(i)).  (The notes count from 1.)
;;; VITALI-RADII(s, w, rho)         { t : 0 < t <= rho and closed-ball(s, y, t) in w for some y }: its supremum
;;;                                 is the notes' R_(m+1) for w = U \ (V_1 u ... u V_m).
;;; IS-VITALI-SEQUENCE(s, u, rho, ix, x, rbig, r)
;;;                                 the inductive construction of Theorem 7.40: ix is NN (the sequences never
;;;                                 stop) or ord-segment(m) with U = V_0 u ... u V_(m-1) (they stop after m
;;;                                 steps, clause (1)); x, rbig, r are functions on ix; for k in ix,
;;;                                 rbig(k) = sup VITALI-RADII(s, VITALI-REST(s, u, x, r, k), rho)  (clause (2)),
;;;                                 3 r(k) = 2 rbig(k) and closed-ball(s, x(k), r(k)) in VITALI-REST(...)
;;;                                 (clause (3)).

(def-functoid 'VITALI-REST '(s u x r k)
  '(COMPLEMENT-IN u (BIG-UNION vri_ (ORD-SEGMENT k) (CLOSED-BALL s (x vri_) (r vri_)))))
(notation! 'VITALI-REST 'kind 'functoid 'arity 5
           'english "$2 minus the first $5 closed balls with centres $3 and radii $4 in $1")

(def-functoid 'VITALI-RADII '(s w rho)
  '(SEP vrt_ RR-POS-STAR
     (AND (POS-RR vrt_) (AND (<= vrt_ rho)
       (FORSOME vry_ (AND (IN vry_ (PTS s)) (SUBSET (CLOSED-BALL s vry_ vrt_) w)))))))
(notation! 'VITALI-RADII 'kind 'functoid 'arity 3
           'english "the radii at most $3 of the closed balls of $1 inside $2")

(def-predicate 'IS-VITALI-SEQUENCE '(s u rho ix x rbig r)
  '(AND (OR (= ix NN)
            (FORSOME vsm_ (AND (IN vsm_ NN) (AND (= ix (ORD-SEGMENT vsm_)) (= (VITALI-REST s u x r vsm_) EMPTY-SET)))))
    (AND (IN x (FUN ix (PTS s)))
    (AND (IN rbig (FUN ix RR))
    (AND (IN r (FUN ix RR))
      (FORALL vsk_ (IMPLIES (IN vsk_ ix)
        (AND (= (rbig vsk_) (ESUP (VITALI-RADII s (VITALI-REST s u x r vsk_) rho)))
          (AND (= (* 3 (r vsk_)) (* 2 (rbig vsk_)))
               (SUBSET (CLOSED-BALL s (x vsk_) (r vsk_)) (VITALI-REST s u x r vsk_)))))))))))
(notation! 'IS-VITALI-SEQUENCE 'kind 'predicate 'arity 7
           'english "$5, $6, $7 are a Vitali greedy sequence of closed balls in $2 below radius $3 indexed by $4 in $1")
