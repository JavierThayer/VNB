;;; cl2-vec-vocab.scm -- the vector of complex L^2 carried by a complex function.  DEFINITIONS ONLY.
;;; Agent CG-1, 2026-11-28 (a new definition, the user's to confirm).
;;; DESTINATION: structure-library/cl2-vec-vocab.scm.  Library: measure.
;;; Load window: after the vocabulary of CL2-HILBERT / L2-SPACE / SIP-SETOID (sip-l2-vocab, l2c-vocab).
;;;
;;;   CL2-VEC(omega, cA, mu, f)  for f : omega -> CC whose real and imaginary parts are square integrable,
;;;                              the vector [CLASS(re o f), CLASS(im o f)] of CL2-HILBERT(omega, cA, mu)
;;;                              (complex L^2 is the complexification of real L^2: pairs of classes).
;;;
;;; BINDERS: cvo_ cva_ cvm_ cvf_ cvx_.  Used by nothing else in the tree.

(def-functoid 'CL2-VEC '(cvo_ cva_ cvm_ cvf_)
  '(LIST (CLASS (SIP-SETOID (L2-SPACE cvo_ cva_ cvm_)) (VNB-LAMBDA cvx_ cvo_ (REAL-PART (cvf_ cvx_))))
         (CLASS (SIP-SETOID (L2-SPACE cvo_ cva_ cvm_)) (VNB-LAMBDA cvx_ cvo_ (IMAG-PART (cvf_ cvx_))))))
(notation! 'CL2-VEC 'kind 'functoid 'arity 4 'english "the vector of complex L^2 of $3 carried by $4"
           'tex "[{$4}]")
