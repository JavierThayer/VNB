;;; partial-b7-vocab.scm -- the F[x]-module of a linear operator (PARTIAL-B7, 2026-12-13).  DEFINITION ONLY.
;;;
;;;   OP-MODULE(md, T)   the vectors of md with the action p . w = p(T) w of F[x], F = SCAL(md)
;;;                      (galois-theory, section 1.7: "p . v = p(T) v gives E the structure of an F[x] module").
;;;
;;; Needs: structure-library/gal-op-vocab (POLY-OP).  The laws are in theorem-library/partial-b7-op.
;;; Library: linear-algebra (as gal-op-vocab).

(def-functoid 'OP-MODULE '(gpm-md_ gpm-t_)
  '(LIST (POLY (SCAL gpm-md_)) (VEC gpm-md_) (VADD gpm-md_) (VZERO gpm-md_) (VNEG gpm-md_)
     (VNB-LAMBDA (LIST gpmp_ gpmx_) (CARTESIAN (CARR (POLY (SCAL gpm-md_))) (VEC gpm-md_)) (POLY-OP gpm-md_ gpm-t_ gpmp_ gpmx_))))
(notation! 'OP-MODULE 'kind 'functoid 'arity 2
           'english "the module of $1 over the polynomials, acting through $2")

;;; E = Z_{T,v_1} + ... + Z_{T,v_l}, a direct sum of T-cyclic subspaces, with kappa_{T,v_i} = k(i) and
;;; k(i) dividing k(j) for i <= j (galois-theory, Proposition 1.40).  v is an l x 1 column; LINCOMB over OP-MODULE
;;; is the sum p_1(T) v_1 + ... + p_l(T) v_l.
(def-predicate 'IS-CYCLIC-DECOMPOSITION '(gcd-md_ gcd-t_ gcd-l_ gcd-v_ gcd-k_)
  '(AND (IN gcd-l_ NN)
   (AND (IN gcd-v_ (MAT gcd-l_ 1 (VEC gcd-md_)))
   (AND (FORALL gcdx_ (IMPLIES (IN gcdx_ (VEC gcd-md_))
          (FORSOME gcdp_ (AND (IN gcdp_ (MAT 1 gcd-l_ (CARR (POLY (SCAL gcd-md_)))))
                              (= gcdx_ (LINCOMB (OP-MODULE gcd-md_ gcd-t_) gcd-l_ gcdp_ gcd-v_))))))
   (AND (FORALL gcdp_ (IMPLIES (IN gcdp_ (MAT 1 gcd-l_ (CARR (POLY (SCAL gcd-md_)))))
          (IMPLIES (= (LINCOMB (OP-MODULE gcd-md_ gcd-t_) gcd-l_ gcdp_ gcd-v_) (VZERO gcd-md_))
            (FORALL gcdi_ (IMPLIES (IN gcdi_ (INTERVAL 1 gcd-l_))
              (= (POLY-OP gcd-md_ gcd-t_ (ENTRY gcdp_ 1 gcdi_) (ENTRY gcd-v_ gcdi_ 1)) (VZERO gcd-md_)))))))
   (AND (FORALL gcdi_ (IMPLIES (IN gcdi_ (INTERVAL 1 gcd-l_))
          (IS-ANNIHILATING-POLY gcd-md_ gcd-t_ (ENTRY gcd-v_ gcdi_ 1) (gcd-k_ gcdi_))))
        (FORALL gcdi_ (IMPLIES (IN gcdi_ (INTERVAL 1 gcd-l_)) (FORALL gcdj_ (IMPLIES (IN gcdj_ (INTERVAL 1 gcd-l_))
          (IMPLIES (<= gcdi_ gcdj_) (DIVIDES (POLY (SCAL gcd-md_)) (gcd-k_ gcdi_) (gcd-k_ gcdj_)))))))))))))
(notation! 'IS-CYCLIC-DECOMPOSITION 'kind 'predicate 'arity 5
           'english "$1 is the direct sum of the $2-cyclic subspaces of the $3 vectors of $4, with annihilating polynomials $5, each dividing the next")
