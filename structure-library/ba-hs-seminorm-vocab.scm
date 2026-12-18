;;; ba-hs-seminorm-vocab.scm -- B19 (2026-12-13): the seminorms (148) and (149) of F. J. Thayer, "Banach Algebras and
;;; Applications" (docs/BanachAlgebras.pdf), chapter 5 section 9.  DEFINITIONS ONLY: no proof, no support, no axiom.
;;; Library: operator-algebras.
;;; DESTINATION: structure-library/ba-hs-seminorm-vocab.scm.
;;; Load window: after structure-library/th3-vocab (HS-IP, HS-NORM) and ba-optop-vocab.
;;;
;;;   HS-PAIRING-PF(v, d)   (148): for T, S in d, the function A |-> |<A T | S>_HS| on L(H)
;;;   HS-NORM-PF(v, d)      (149): for T in d, the function A |-> ||A T||_HS on L(H)
;;;
;;; d is HS-OPS(v, v) for the ultraweak and ultrastrong topologies, FINITE-RANK-OPS(v, v) for the weak and strong ones.
;;; Binders hsq*_, used by no other file.

(def-functoid 'HS-PAIRING-PF '(hsqv_ hsqd_)
  '(VNB-LAMBDA hsqp_ (CARTESIAN hsqd_ hsqd_)
     (VNB-LAMBDA hsqa_ (BOUNDED-OPS hsqv_ hsqv_)
       (magnitude (HS-IP hsqv_ hsqv_ (BOP-COMP hsqv_ hsqa_ (NTH 1 hsqp_)) (NTH 2 hsqp_))))))
(def-functoid 'HS-NORM-PF '(hsqv_ hsqd_)
  '(VNB-LAMBDA hsqt_ hsqd_
     (VNB-LAMBDA hsqa_ (BOUNDED-OPS hsqv_ hsqv_)
       (HS-NORM hsqv_ hsqv_ (BOP-COMP hsqv_ hsqa_ hsqt_)))))

(notation! 'HS-PAIRING-PF 'kind 'functoid 'arity 2 'english "the seminorms A |-> |<A T | S>| of the Hilbert-Schmidt inner product, T and S in $2")
(notation! 'HS-NORM-PF 'kind 'functoid 'arity 2 'english "the seminorms A |-> ||A T|| of the Hilbert-Schmidt norm, T in $2")
