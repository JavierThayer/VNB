;;; sob-4b-vocab.scm -- th-main ch. 8 bundle 10, second half (SOB-4B): the statements of Ex 8.6.  DEFINITIONS ONLY:
;;; no proof, no support, no axiom.
;;; DESTINATION: structure-library/sob-4b-vocab.scm.  Library: compact-groups (after sob-4a-vocab).
;;;
;;;   C-OMEGA-FNS(s)                  the notes' C_omega(X) (Example 1.32), X = PTS(s): the continuous functions X -> C
;;;                                   that vanish at infinity (for eps > 0 there is a compact q with |f| <= eps off q).
;;;   SOB-SUPP-DENSITY(n, s, kk, v)   for v in script K = SOBOLEV-H-SUPP(n, s, kk), s >= 0: the function h in L^2(kk)
;;;                                   (square integrable, integrable, 0 off kk) with v = Lambda_h; a choice, unique
;;;                                   almost everywhere.
;;;   SOB-SUPP-FOURIER(n, s, kk, v)   F v as a function on R^n: the Fourier integral of that h.  It does not depend on
;;;                                   the choice (sob-supp-fourier-unique).
;;;
;;; Binders s4w*_ , s4x*_ ; used by no other file.

(def-functoid 'C-OMEGA-FNS '(s4ws_)
  '(SEP s4wf_ (FUN (PTS s4ws_) CC)
     (AND (IS-CONTINUOUS s4ws_ CC-MS s4wf_)
       (FORALL s4we_ (IMPLIES (POS-RR s4we_)
         (FORSOME s4wq_ (AND (IN s4wq_ (POWER (PTS s4ws_)))
           (AND (IS-COMPACT (SUBSPACE-MS s4ws_ s4wq_))
             (FORALL s4wx_ (IMPLIES (IN s4wx_ (PTS s4ws_)) (IMPLIES (NOT (IN s4wx_ s4wq_))
               (<= (MAGNITUDE (s4wf_ s4wx_)) s4we_))))))))))))
(notation! 'C-OMEGA-FNS 'kind 'functoid 'arity 1
           'english "the continuous functions on $1 that vanish at infinity" 'noun "C_omega($1)"
           'tex "\\boldsymbol{C}_{\\omega}($1)")

(def-functoid 'SOB-SUPP-DENSITY '(s4xn_ s4xs_ s4xk_ s4xv_)
  '(CHOICE (SEP s4xh_ (CL2D-SET (FUN (INTERVAL 1 s4xn_) RR) (BOREL-SETS (RN-MS s4xn_)) (LEB s4xn_))
     (AND (IS-C-INTEGRABLE (FUN (INTERVAL 1 s4xn_) RR) (BOREL-SETS (RN-MS s4xn_)) (LEB s4xn_) s4xh_)
       (AND (FORALL s4xx_ (IMPLIES (IN s4xx_ (FUN (INTERVAL 1 s4xn_) RR)) (IMPLIES (NOT (IN s4xx_ s4xk_)) (= (s4xh_ s4xx_) 0))))
         (AND (FORALL s4xp_ (IMPLIES (IN s4xp_ (TEST-FNS s4xn_ (FUN (INTERVAL 1 s4xn_) RR)))
                (= (s4xv_ s4xp_) (COMPLEX-INTEGRAL (FUN (INTERVAL 1 s4xn_) RR) (BOREL-SETS (RN-MS s4xn_)) (LEB s4xn_)
                                   (VNB-LAMBDA s4xy_ (FUN (INTERVAL 1 s4xn_) RR) (* (s4xh_ s4xy_) (CONJUGATE (s4xp_ s4xy_))))))))
           (AND (IN (FOURIER s4xn_ s4xh_) (CL2D-SET (FUN (INTERVAL 1 s4xn_) RR) (BOREL-SETS (RN-MS s4xn_)) (SOB-MEASURE s4xn_ s4xs_)))
             (FORALL s4xq_ (IMPLIES (IN s4xq_ (TEST-FNS s4xn_ (FUN (INTERVAL 1 s4xn_) RR)))
                (= (s4xv_ s4xq_) (SOB-PAIR s4xn_ (FOURIER s4xn_ s4xh_) s4xq_))))))))))) 
(notation! 'SOB-SUPP-DENSITY 'kind 'functoid 'arity 4
           'english "the density of $4, an L^2 function vanishing off $3" 'noun "the density of $4"
           'tex "h_{$4}")

(def-functoid 'SOB-SUPP-FOURIER '(s4xn_ s4xs_ s4xk_ s4xv_)
  '(FOURIER s4xn_ (SOB-SUPP-DENSITY s4xn_ s4xs_ s4xk_ s4xv_)))
(notation! 'SOB-SUPP-FOURIER 'kind 'functoid 'arity 4
           'english "the Fourier transform of $4" 'noun "F $4"
           'tex "\\mathcal{F} $4")
