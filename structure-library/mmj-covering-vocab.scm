;;; mmj-covering-vocab.scm -- covering numbers N_sigma and the covering content
;;; (construction-of-measures.pdf ch. 7 s.3: Eq. (243), Eq. (251)).  DEFINITIONS ONLY.
;;; Agent MC7-G, wave M67 (2026-12-08).  Destination: structure-library/mmj-covering-vocab.scm.
;;; Library: measure.  Load window: after structure-library/mmj-ultrafilter-vocab.scm (ULIM, EQUOT) and the
;;; files defining BALL, CLOSED-BALL, CARD, EINF; before theorem-library/mmj-covering.scm.
;;;
;;;   IS-FINITE-BALL-COVER(s, sig, es, cf)   cf is a finite set of points of s and every point of es lies
;;;                      in an open ball B(c, sig), c in cf.
;;;   COVN(s, sig, es)   Eq. (243): N_sigma(E), the least number of open balls of radius sig (centres in
;;;                      PTS s) covering es, as an EINF in [0, +inf]: the infimum of card(F) over the finite
;;;                      sets F of centres with every point of es in a ball B(c, sig), c in F.  It is +inf when
;;;                      no finite family covers (EINF of the empty set), and 0 for es empty (Remark 7.41).
;;;                      A family of centres listed with repetitions covers with no fewer balls than its set
;;;                      of distinct centres, so the minimum over sets is the notes' minimum over lists.
;;;   COV-SEQ(s, a, rs, es)   the sequence n |-> N_(1/(n+1))(E) / N_(1/(n+1))(closed B(a, rs)) in [0, +inf]
;;;                      (the quotient EQUOT), the argument of lim* in Eq. (251).
;;;   COV-CONTENT(s, a, rs, uf, es)   Eq. (251): rho(E) = lim*_n N_(1/n)(E) / N_(1/n)(closed B(a, rs)),
;;;                      along the ultrafilter uf, with 1/n read 1/(n+1) for n in NN.

(def-predicate 'IS-FINITE-BALL-COVER '(s sig es cf)
  '(AND (SUBSET cf (PTS s))
   (AND (IN (CARD cf) NN)
        (FORALL mjx_ (IMPLIES (IN mjx_ es)
          (FORSOME mjc_ (AND (IN mjc_ cf) (IN mjx_ (BALL s mjc_ sig)))))))))
(notation! 'IS-FINITE-BALL-COVER 'kind 'predicate 'arity 4
           'english "$4 is a finite set of points of $1 whose open balls of radius $2 cover $3")

(def-functoid 'COVN '(s sig es)
  '(EINF (SEP mjv_ RR-POS-STAR
           (FORSOME mjf_ (AND (IN mjf_ SET) (AND (IS-FINITE-BALL-COVER s sig es mjf_) (= mjv_ (CARD mjf_))))))))
(notation! 'COVN 'kind 'functoid 'arity 3
           'english "the covering number N_$2($3): the least number of open balls of radius $2 in $1 covering $3")

(def-functoid 'COV-SEQ '(s a rs es)
  '(VNB-LAMBDA mjn_ NN
     (EQUOT (COVN s (recip (+ mjn_ 1)) es) (COVN s (recip (+ mjn_ 1)) (CLOSED-BALL s a rs)))))
(notation! 'COV-SEQ 'kind 'functoid 'arity 4
           'english "the sequence of quotients N_(1/(n+1))($4) / N_(1/(n+1))(closed ball of centre $2 and radius $3) in $1")

(def-functoid 'COV-CONTENT '(s a rs uf es)
  '(ULIM uf (COV-SEQ s a rs es)))
(notation! 'COV-CONTENT 'kind 'functoid 'arity 5
           'english "the covering content of $5 in $1, relative to the closed ball of centre $2 and radius $3, along the ultrafilter $4")
