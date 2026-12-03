;;; fbf-ccr-2-14.scm -- CCR Corollary 2.14: for a non-discrete locally compact NV field K, Z(K) is a PID.
;;;
;;; Statement: forall K. IS-LOCAL-NV-FIELD(K) => IS-NV-PID(K, NV-INTEGERS(K)).
;;; Plan (the notes' route, through the converse of 2.13):
;;;   ccr-local-integers-compact  Z(K) compact (as a subspace of K's metric space)
;;;   nv-integers-domain          Z(K) is an NV domain       => IS-COMPACT-NV-DOMAIN(K, Z(K))
;;;   nv-field-fractions-of-integers  K = Frac Z(K)
;;;   ccr-2-13-converse           compact NV domain with fraction field K => PID.
;;; Library: complex-analysis (with qp-laws and ccr1109a-nv).
;;; Load window: after theorem-library/ccr1109a-nv (ccr-2-13-converse, the latest citation, load.scm 4410).

(sp (make-wff '(FORALL K (IMPLIES (IS-LOCAL-NV-FIELD K) (IS-NV-PID K (NV-INTEGERS K))))))
(dk-peel!)
(dk-project! '(IS-NV-FIELD K) (lambda () (mac-h 'is-local-nv-field '(IS-LOCAL-NV-FIELD K))))
(dk-cite! 'nv-field-normed 'K)   ; IS-NORMED-FIELD(K) certifies CARR(K), hence NV-INTEGERS(K)
(dk-cite! 'ccr-local-integers-compact 'K)
(dk-cite! 'nv-integers-domain 'K)
(dk-cite! 'nv-field-fractions-of-integers 'K)
(let ((iff (dk-cite! 'is-compact-nv-domain 'K '(NV-INTEGERS K))))
  (dk-have! (caddr iff) (lambda () (dk-conj-close! dk-ass!)))
  (ai iff)
  (detach! (list 'IMPLIES (caddr iff) (cadr iff))))
(dk-have! '(= (NV-INTEGERS K) (NV-INTEGERS K)) (lambda () (rfl)))   ; the converse's antecedent A = Z(K)
(dk-chain-ass! (dk-cite! 'ccr-2-13-converse 'K '(NV-INTEGERS K)))
(dk-close-if-asm!)
(qed 'ccr-2-14)

(display ";; FBF qed failures: ") (display *vnb-qed-failures*) (newline)
