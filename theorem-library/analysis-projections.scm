;;; analysis-projections -- the laws of complex inner product spaces, the slots of the two metric constructions, complete
;;; spaces, preimages, and the members of RR-STAR and RR-POS-STAR.
;;;
;;; PROVEN 2026-12-16 (FACTS-107).  Each was installed with add-axiom! under a hand-written
;;; `definitional' mark, with no defining command and no proof behind it; the statements are unchanged.
;;; Each is a part of a definition, read off by the commands of law-projection.scm.

(law! 'rr-star-membership
  '(FORALL x
      (IFF (IN x RR-STAR)
           (OR (IN x RR)
               (OR (= x POS-INF) (= x NEG-INF)))))
  (lambda () (let ()
     ;; the two points are sets: they lie in RR-STAR by the order axioms
     (dk-have! '(IN 0 RR) (lambda () (arith)))
     (fact 'membership-implies-sethood 0 'RR)
     (dk-have! '(IN 0 RR-STAR) (lambda () (subst (dk-cite! 'rr-star-def)) (dk-each-leaf! (lambda () (sep-mi)) (lambda () (if (dk-asm? (dk-goal)) (dk-ass!) (prop))))))
     (for-each (lambda (p)
         (fact (car p) 0)
         (dk-split-all! (list (dk-cite! 'rr-star-leq-domain (cadr p) (caddr p)))))
       '((pos-inf-upper-bound 0 POS-INF) (neg-inf-lower-bound NEG-INF 0)))
     (fact 'membership-implies-sethood 'POS-INF 'RR-STAR)
     (fact 'membership-implies-sethood 'NEG-INF 'RR-STAR)
     (subst (dk-cite! 'rr-star-def))
     (let* ((g (dk-goal)) (l (cadr g)) (r (caddr g)))
       (dk-have! (list 'IMPLIES l r) (lambda () (di) (sep-me l) (prop)))
       (dk-have! (list 'IMPLIES r l) (lambda () (di)
         (dk-have! '(IN x SET) (lambda ()
           (dk-each-leaf! (lambda () (ai r)) (lambda ()
             (let more ()
               (let ((e (find-first (lambda (e) (dk-asm? (list '= 'x e))) '(POS-INF NEG-INF)))
                     (o (find-first (lambda (f) (memq (car f) '(AND OR))) (dk-asms))))
                 (cond (e (subst (list '= 'x e)) (ass))
                       ((dk-asm? '(IN x RR)) (fact 'membership-implies-sethood 'x 'RR) (ass))
                       (o (dk-each-leaf! (lambda () (ai o)) more))
                       (#t (ass)))))))))
         (dk-each-leaf! (lambda () (sep-mi)) (lambda () (dk-ass!)))))
       (prop)))))

(law! 'rr-pos-star-membership
  '(FORALL x
      (IFF (IN x RR-POS-STAR)
           (OR (AND (IN x RR) (<= 0 x))
               (= x POS-INF))))
  (lambda () (let ()
     ;; the two points are sets: they lie in RR-STAR by the order axioms
     (dk-have! '(IN 0 RR) (lambda () (arith)))
     (fact 'membership-implies-sethood 0 'RR)
     (dk-have! '(IN 0 RR-STAR) (lambda () (subst (dk-cite! 'rr-star-def)) (dk-each-leaf! (lambda () (sep-mi)) (lambda () (if (dk-asm? (dk-goal)) (dk-ass!) (prop))))))
     (for-each (lambda (p)
         (fact (car p) 0)
         (dk-split-all! (list (dk-cite! 'rr-star-leq-domain (cadr p) (caddr p)))))
       '((pos-inf-upper-bound 0 POS-INF) (neg-inf-lower-bound NEG-INF 0)))
     (fact 'membership-implies-sethood 'POS-INF 'RR-STAR)
     (fact 'membership-implies-sethood 'NEG-INF 'RR-STAR)
     (subst (dk-cite! 'rr-pos-star-def))
     (let* ((g (dk-goal)) (l (cadr g)) (r (caddr g)))
       (dk-have! (list 'IMPLIES l r) (lambda () (di) (sep-me l) (prop)))
       (dk-have! (list 'IMPLIES r l) (lambda () (di)
         (dk-have! '(IN x SET) (lambda ()
           (dk-each-leaf! (lambda () (ai r)) (lambda ()
             (let more ()
               (let ((e (find-first (lambda (e) (dk-asm? (list '= 'x e))) '(POS-INF NEG-INF)))
                     (o (find-first (lambda (f) (memq (car f) '(AND OR))) (dk-asms))))
                 (cond (e (subst (list '= 'x e)) (ass))
                       ((dk-asm? '(IN x RR)) (fact 'membership-implies-sethood 'x 'RR) (ass))
                       (o (dk-each-leaf! (lambda () (ai o)) more))
                       (#t (ass)))))))))
         (dk-each-leaf! (lambda () (sep-mi)) (lambda () (dk-ass!)))))
       (prop)))))

(law! 'preimage-membership
  '(FORALL s (FORALL f (FORALL V (FORALL a
     (IFF (IN a (PREIMAGE s f V))
          (AND (IN a (PTS s)) (IN (f a) V)))))))
  (lambda () (law-sep! 'PREIMAGE)))

(law! 'complete-cauchy-converges
  '(FORALL s
     (IMPLIES (IS-COMPLETE s)
       (FORALL f (IMPLIES (IS-CAUCHY-SEQ s f)
                          (CONVERGES s f)))))
  (lambda () (law-project! '((is-complete (IS-COMPLETE s))) '(f))))

(law! 'nf-metric-carrier
  '(FORALL nf
     (IMPLIES (IS-NORMED-FIELD nf)
       (== (PTS (NF-METRIC-SPACE nf)) (CARR nf))))
  (lambda () (law-slot! 'NF-METRIC-SPACE 'PTS)))

(law! 'nf-metric-distance
  '(FORALL nf
     (IMPLIES (IS-NORMED-FIELD nf)
       (FORALL x (IMPLIES (IN x (CARR nf))
         (FORALL y (IMPLIES (IN y (CARR nf))
           (= ((DIST (NF-METRIC-SPACE nf)) x y)
              ((FNRM nf) ((ADD nf) x ((NEG nf) y))))))))))
  (lambda () (law-open! 'is-normed-field '(IS-NORMED-FIELD nf)) (dk-have! '(IN ((NEG nf) y) (CARR nf)) (lambda () (law-typed! '() '(NEG nf) '(y) '((CARR nf)) '(CARR nf)))) (dk-have! '(IN ((ADD nf) x ((NEG nf) y)) (CARR nf)) (lambda () (law-typed! '() '(ADD nf) '(x ((NEG nf) y)) '((CARR nf) (CARR nf)) '(CARR nf)))) (dk-have! '(IN ((FNRM nf) ((ADD nf) x ((NEG nf) y))) RR) (lambda () (law-typed! '() '(FNRM nf) '(((ADD nf) x ((NEG nf) y))) '((CARR nf)) 'RR))) (law-slot! 'NF-METRIC-SPACE 'DIST)))

(law! 'ip-normed-ag-carrier
  '(FORALL v (IMPLIES (IS-COMPLEX-INNER-PRODUCT-SPACE v) (== (CARR (IP-NORMED-AG v)) (VEC v))))
  (lambda () (law-slot! 'IP-NORMED-AG 'CARR)))

(law! 'ip-normed-ag-norm-value
  '(FORALL v (IMPLIES (IS-COMPLEX-INNER-PRODUCT-SPACE v) (FORALL x (IMPLIES (IN x (VEC v))
       (== ((NRM (IP-NORMED-AG v)) x) (IP-NORM v x))))))
  (lambda () (law-slot! 'IP-NORMED-AG 'NRM)))

(law! 'cips-scal-carrier
  '(FORALL v (IMPLIES (IS-COMPLEX-INNER-PRODUCT-SPACE v)
       (= (CARR (SCAL v)) CC)))
  (lambda () (law-project! '((is-complex-inner-product-space (IS-COMPLEX-INNER-PRODUCT-SPACE v))) '())))

(law! 'cips-vzero-in
  '(FORALL v (IMPLIES (IS-COMPLEX-INNER-PRODUCT-SPACE v)
       (IN (VZERO v) (VEC v))))
  (lambda () (law-project! '((is-complex-inner-product-space (IS-COMPLEX-INNER-PRODUCT-SPACE v))) '())))

(law! 'cips-vadd-vzero
  '(FORALL v (IMPLIES (IS-COMPLEX-INNER-PRODUCT-SPACE v)
       (FORALL x_ (IMPLIES (IN x_ (VEC v))
         (= ((VADD v) (VZERO v) x_) x_)))))
  (lambda () (law-project! '((is-complex-inner-product-space (IS-COMPLEX-INNER-PRODUCT-SPACE v)) (is-identity (is-identity (VADD v) (VZERO v) (VEC v)))) '(x_))))

(law! 'cips-vadd-type
  '(FORALL v (IMPLIES (IS-COMPLEX-INNER-PRODUCT-SPACE v)
       (FORALL x_ (IMPLIES (IN x_ (VEC v))
         (FORALL y_ (IMPLIES (IN y_ (VEC v))
           (IN ((VADD v) x_ y_) (VEC v))))))))
  (lambda () (law-typed! '((is-complex-inner-product-space (IS-COMPLEX-INNER-PRODUCT-SPACE v))) '(VADD v) '(x_ y_) '((VEC v) (VEC v)) '(VEC v))))

(law! 'cips-act-type
  '(FORALL v (IMPLIES (IS-COMPLEX-INNER-PRODUCT-SPACE v)
       (FORALL a_ (IMPLIES (IN a_ CC)
         (FORALL x_ (IMPLIES (IN x_ (VEC v))
           (IN ((ACT v) a_ x_) (VEC v))))))))
  (lambda () (law-open! 'is-complex-inner-product-space '(IS-COMPLEX-INNER-PRODUCT-SPACE v)) (dk-have! '(IN a_ (CARR (SCAL v))) (lambda () (subst '(= (CARR (SCAL v)) CC)) (ass))) (law-typed! '() '(ACT v) '(a_ x_) '((CARR (SCAL v)) (VEC v)) '(VEC v))))

(law! 'cips-ip-type
  '(FORALL v (IMPLIES (IS-COMPLEX-INNER-PRODUCT-SPACE v)
       (FORALL x_ (IMPLIES (IN x_ (VEC v))
         (FORALL y_ (IMPLIES (IN y_ (VEC v))
           (IN ((IP v) x_ y_) CC)))))))
  (lambda () (law-typed! '((is-complex-inner-product-space (IS-COMPLEX-INNER-PRODUCT-SPACE v))) '(IP v) '(x_ y_) '((VEC v) (VEC v)) 'CC)))

(law! 'cips-ip-add-left
  '(FORALL v (IMPLIES (IS-COMPLEX-INNER-PRODUCT-SPACE v)
       (FORALL x_ (IMPLIES (IN x_ (VEC v))
         (FORALL y_ (IMPLIES (IN y_ (VEC v))
           (FORALL z_ (IMPLIES (IN z_ (VEC v))
             (= ((IP v) ((VADD v) x_ y_) z_)
                (+ ((IP v) x_ z_) ((IP v) y_ z_)))))))))))
  (lambda () (law-project! '((is-complex-inner-product-space (IS-COMPLEX-INNER-PRODUCT-SPACE v))) '(x_ y_ z_))))

(law! 'cips-ip-homog-left
  '(FORALL v (IMPLIES (IS-COMPLEX-INNER-PRODUCT-SPACE v)
       (FORALL a_ (IMPLIES (IN a_ CC)
         (FORALL x_ (IMPLIES (IN x_ (VEC v))
           (FORALL y_ (IMPLIES (IN y_ (VEC v))
             (= ((IP v) ((ACT v) a_ x_) y_)
                (* a_ ((IP v) x_ y_)))))))))))
  (lambda () (law-project! '((is-complex-inner-product-space (IS-COMPLEX-INNER-PRODUCT-SPACE v))) '(a_ x_ y_))))

(law! 'cips-ip-conj-sym
  '(FORALL v (IMPLIES (IS-COMPLEX-INNER-PRODUCT-SPACE v)
       (FORALL x_ (IMPLIES (IN x_ (VEC v))
         (FORALL y_ (IMPLIES (IN y_ (VEC v))
           (= ((IP v) y_ x_) (conjugate ((IP v) x_ y_)))))))))
  (lambda () (law-project! '((is-complex-inner-product-space (IS-COMPLEX-INNER-PRODUCT-SPACE v))) '(x_ y_))))

(law! 'cips-ip-self-real
  '(FORALL v (IMPLIES (IS-COMPLEX-INNER-PRODUCT-SPACE v)
       (FORALL x_ (IMPLIES (IN x_ (VEC v))
         (IN ((IP v) x_ x_) RR)))))
  (lambda () (law-project! '((is-complex-inner-product-space (IS-COMPLEX-INNER-PRODUCT-SPACE v))) '(x_))))

(law! 'cips-ip-self-nonneg
  '(FORALL v (IMPLIES (IS-COMPLEX-INNER-PRODUCT-SPACE v)
       (FORALL x_ (IMPLIES (IN x_ (VEC v))
         (<= 0 ((IP v) x_ x_))))))
  (lambda () (law-project! '((is-complex-inner-product-space (IS-COMPLEX-INNER-PRODUCT-SPACE v))) '(x_))))

(law! 'cips-ip-definite
  '(FORALL v (IMPLIES (IS-COMPLEX-INNER-PRODUCT-SPACE v)
       (FORALL x_ (IMPLIES (IN x_ (VEC v))
         (IFF (= ((IP v) x_ x_) 0) (= x_ (VZERO v)))))))
  (lambda () (law-project! '((is-complex-inner-product-space (IS-COMPLEX-INNER-PRODUCT-SPACE v))) '(x_))))

(law! 'cips-ip-zero-vector
  '(FORALL v (IMPLIES (IS-COMPLEX-INNER-PRODUCT-SPACE v)
       (FORALL x_ (IMPLIES (IN x_ (VEC v))
         (IMPLIES (= ((IP v) x_ x_) 0) (= x_ (VZERO v)))))))
  (lambda () (dk-cite! 'cips-ip-definite 'v 'x_) (prop)))

