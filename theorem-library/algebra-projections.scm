;;; algebra-projections -- the laws of rings, fields, ringoids and the ringoid quotient, the two ideals given by
;;; separation, and the bridge from the parser's + * - to binplus, bintimes, binneg.
;;;
;;; PROVEN 2026-12-16 (FACTS-107).  Each was installed with add-axiom! under a hand-written
;;; `definitional' mark, with no defining command and no proof behind it; the statements are unchanged.
;;; Each is a part of a definition, read off by the commands of law-projection.scm.

(law! 'nary-plus-2
  '(FORALL x (FORALL y
        (== (+ x y) (binplus x y))))
  (lambda () (subst (dk-cite! 'binplus-apply 'x 'y)) (qrfl)))

(law! 'nary-times-2
  '(FORALL x (FORALL y
        (== (* x y) (bintimes x y))))
  (lambda () (subst (dk-cite! 'bintimes-apply 'x 'y)) (qrfl)))

(law! 'nary-neg-1
  '(FORALL x
        (== (- x) (binneg x)))
  (lambda () (subst (dk-cite! 'binneg-apply 'x)) (qrfl)))

(law! 'field-non-zero-carrier
  '(FORALL s (IMPLIES (IS-FIELD s)
       (= (NON-ZERO s) (DIFFERENCE (CARR s) (SINGLETON (ZERO s))))))
  (lambda () (law-project! '((is-field (IS-FIELD s))) '())))

(law! 'principal-ideal-membership
  '(FORALL s (FORALL a (FORALL x
       (IFF (IN x (PRINCIPAL-IDEAL s a))
            (AND (IN x (CARR s))
                 (FORSOME r (AND (IN r (CARR s)) (= x ((MUL s) r a)))))))))
  (lambda () (law-sep! 'PRINCIPAL-IDEAL)))

(law! 'ring-left-dist
  '(FORALL s
     (IMPLIES (IS-RING s)
       (FORALL a (IMPLIES (IN a (CARR s))
         (FORALL b (IMPLIES (IN b (CARR s))
           (FORALL c (IMPLIES (IN c (CARR s))
             (= ((MUL s) a ((ADD s) b c))
                ((ADD s) ((MUL s) a b) ((MUL s) a c)))))))))))
  (lambda () (law-project! '((is-ring (IS-RING s)) (is-distributive (is-distributive (ADD s) (MUL s) (CARR s)))) '(a b c))))
(view--transport! 'ring-left-dist 0)          ; its copy for every view declared so far

(law! 'ring-add-comm
  '(FORALL s
     (IMPLIES (IS-RING s)
       (FORALL a (IMPLIES (IN a (CARR s))
         (FORALL b (IMPLIES (IN b (CARR s))
           (= ((ADD s) a b) ((ADD s) b a))))))))
  (lambda () (law-project! '((is-ring (IS-RING s)) (is-commutative (is-commutative (ADD s) (CARR s)))) '(a b))))
(view--transport! 'ring-add-comm 0)          ; its copy for every view declared so far

(law! 'ring-mul-right-id
  '(FORALL s
     (IMPLIES (IS-RING s)
       (FORALL a (IMPLIES (IN a (CARR s))
         (= ((MUL s) a (ONE s)) a)))))
  (lambda () (law-project! '((is-ring (IS-RING s)) (is-identity (is-identity (MUL s) (ONE s) (CARR s)))) '(a))))
(view--transport! 'ring-mul-right-id 0)          ; its copy for every view declared so far

(law! 'ring-zero-in
  '(FORALL r (IMPLIES (IS-RING r) (IN (ZERO r) (CARR r))))
  (lambda () (law-project! '((is-ring (IS-RING r))) '())))
(view--transport! 'ring-zero-in 0)          ; its copy for every view declared so far

(law! 'ring-mul-assoc
  '(FORALL s
     (IMPLIES (IS-RING s)
       (FORALL a (IMPLIES (IN a (CARR s))
         (FORALL b (IMPLIES (IN b (CARR s))
           (FORALL c (IMPLIES (IN c (CARR s))
             (= ((MUL s) ((MUL s) a b) c)
                ((MUL s) a ((MUL s) b c)))))))))))
  (lambda () (law-project! '((is-ring (IS-RING s)) (is-associative (is-associative (MUL s) (CARR s)))) '(a b c))))
(view--transport! 'ring-mul-assoc 0)          ; its copy for every view declared so far

(law! 'ring-add-left-id
  '(FORALL s
     (IMPLIES (IS-RING s)
       (FORALL a (IMPLIES (IN a (CARR s))
         (= ((ADD s) (ZERO s) a) a)))))
  (lambda () (law-project! '((is-ring (IS-RING s)) (is-identity (is-identity (ADD s) (ZERO s) (CARR s)))) '(a))))
(view--transport! 'ring-add-left-id 0)          ; its copy for every view declared so far

(law! 'ring-add-left-inv
  '(FORALL s
     (IMPLIES (IS-RING s)
       (FORALL a (IMPLIES (IN a (CARR s))
         (= ((ADD s) ((NEG s) a) a) (ZERO s))))))
  (lambda () (law-project! '((is-ring (IS-RING s)) (has-inverses (has-inverses (ADD s) (ZERO s) (NEG s) (CARR s)))) '(a))))
(view--transport! 'ring-add-left-inv 0)          ; its copy for every view declared so far

(law! 'ring-carrier-closed-add
  '(FORALL r (FORALL a (FORALL b
      (IMPLIES (AND (IS-RING r) (AND (IN a (CARR r)) (IN b (CARR r))))
               (IN ((ADD r) a b) (CARR r))))))
  (lambda () (dk-split-all!) (law-typed! '((is-ring (IS-RING r))) '(ADD r) '(a b) '((CARR r) (CARR r)) '(CARR r))))
(view--transport! 'ring-carrier-closed-add 0)          ; its copy for every view declared so far

(law! 'ring-right-dist
  '(FORALL s
     (IMPLIES (IS-RING s)
       (FORALL a (IMPLIES (IN a (CARR s))
         (FORALL b (IMPLIES (IN b (CARR s))
           (FORALL c (IMPLIES (IN c (CARR s))
             (= ((MUL s) ((ADD s) a b) c)
                ((ADD s) ((MUL s) a c) ((MUL s) b c)))))))))))
  (lambda () (law-project! '((is-ring (IS-RING s)) (is-distributive (is-distributive (ADD s) (MUL s) (CARR s)))) '(a b c))))
(view--transport! 'ring-right-dist 0)          ; its copy for every view declared so far

(law! 'ring-add-assoc
  '(FORALL s
     (IMPLIES (IS-RING s)
       (FORALL a (IMPLIES (IN a (CARR s))
         (FORALL b (IMPLIES (IN b (CARR s))
           (FORALL c (IMPLIES (IN c (CARR s))
             (= ((ADD s) ((ADD s) a b) c)
                ((ADD s) a ((ADD s) b c)))))))))))
  (lambda () (law-project! '((is-ring (IS-RING s)) (is-associative (is-associative (ADD s) (CARR s)))) '(a b c))))
(view--transport! 'ring-add-assoc 0)          ; its copy for every view declared so far

(law! 'ring-mul-left-id
  '(FORALL s
     (IMPLIES (IS-RING s)
       (FORALL a (IMPLIES (IN a (CARR s))
         (= ((MUL s) (ONE s) a) a)))))
  (lambda () (law-project! '((is-ring (IS-RING s)) (is-identity (is-identity (MUL s) (ONE s) (CARR s)))) '(a))))
(view--transport! 'ring-mul-left-id 0)          ; its copy for every view declared so far

(law! 'zz-bezout-set-membership
  (nest-quantifiers 'FORALL '(a b z_)
      '(IFF (IN z_ (ZZ-BEZOUT-SET a b))
            (AND (IN z_ ZZ)
                 (FORSOME x_ (AND (IN x_ ZZ)
                   (FORSOME y_ (AND (IN y_ ZZ)
                     (= z_ (+ (* x_ a) (* y_ b))))))))))
  (lambda () (law-sep! 'ZZ-BEZOUT-SET)))

(law! 'ringoid-carr-in-set
  (forall-guarded '(r) '((IS-RINGOID r)) '(IN (CARR r) SET))
  (lambda () (law-project! '((is-ringoid (IS-RINGOID r))) '())))

(law! 'ringoid-add-right-inv
  (forall-guarded '(r a) '((IS-RINGOID r) (IN a (CARR r)))
      '(= ((ADD r) a ((NEG r) a)) (ZERO r)))
  (lambda () (law-project! '((is-ringoid (IS-RINGOID r)) (has-inverses (has-inverses (ADD r) (ZERO r) (NEG r) (CARR r)))) '(a))))

(law! 'ringoid-ideal-subset
  (forall-guarded '(r) '((IS-RINGOID r)) '(SUBSET (IDL r) (CARR r)))
  (lambda () (law-project! '((is-ringoid (IS-RINGOID r)) (is-ideal-in (is-ideal-in (IDL r) (CARR r) (ADD r) (MUL r) (NEG r) (ZERO r)))) '())))

(law! 'ringoid-ideal-zero
  (forall-guarded '(r) '((IS-RINGOID r)) '(IN (ZERO r) (IDL r)))
  (lambda () (law-project! '((is-ringoid (IS-RINGOID r)) (is-ideal-in (is-ideal-in (IDL r) (CARR r) (ADD r) (MUL r) (NEG r) (ZERO r)))) '())))

(law! 'ringoid-ideal-add
  (forall-guarded '(r a b) '((IS-RINGOID r) (IN a (IDL r)) (IN b (IDL r)))
      '(IN ((ADD r) a b) (IDL r)))
  (lambda () (law-project! '((is-ringoid (IS-RINGOID r)) (is-ideal-in (is-ideal-in (IDL r) (CARR r) (ADD r) (MUL r) (NEG r) (ZERO r)))) '(a b))))

(law! 'ringoid-ideal-neg
  (forall-guarded '(r a) '((IS-RINGOID r) (IN a (IDL r)))
      '(IN ((NEG r) a) (IDL r)))
  (lambda () (law-project! '((is-ringoid (IS-RINGOID r)) (is-ideal-in (is-ideal-in (IDL r) (CARR r) (ADD r) (MUL r) (NEG r) (ZERO r)))) '(a))))

(law! 'ringoid-ideal-mul-left
  (forall-guarded '(r x_ a) '((IS-RINGOID r) (IN x_ (CARR r)) (IN a (IDL r)))
      '(IN ((MUL r) x_ a) (IDL r)))
  (lambda () (law-project! '((is-ringoid (IS-RINGOID r)) (is-ideal-in (is-ideal-in (IDL r) (CARR r) (ADD r) (MUL r) (NEG r) (ZERO r)))) '(x_ a))))

(law! 'ringoid-ideal-mul-right
  (forall-guarded '(r a x_) '((IS-RINGOID r) (IN a (IDL r)) (IN x_ (CARR r)))
      '(IN ((MUL r) a x_) (IDL r)))
  (lambda () (law-project! '((is-ringoid (IS-RINGOID r)) (is-ideal-in (is-ideal-in (IDL r) (CARR r) (ADD r) (MUL r) (NEG r) (ZERO r)))) '(x_ a))))

(law! 'ringoid-rel-mem
  (forall-iff '(r a b)
      '(IN (LIST a b) (RINGOID-REL r))
      (list '(IN (LIST a b) (CARTESIAN (CARR r) (CARR r)))
            '(IN ((ADD r) a ((NEG r) b)) (IDL r))))
  (lambda () 
   (mac 'RINGOID-REL)
   (let* ((g (dk-goal)) (l (cadr g)) (r (caddr g)))
     (dk-have! (list 'IMPLIES l r) (lambda () (di)
       (dk-nth-h! (find-first (lambda (f) (dk-contains? f 'NTH)) (dk-landed* (lambda () (sep-me l)))))
       (dk-conj-close! law-finish!)))
     (dk-have! (list 'IMPLIES r l) (lambda () (di) (ai r)
       (dk-each-leaf! (lambda () (sep-mi))
         (lambda () (if (dk-contains? (dk-goal) 'NTH) (nth-r)) (if (not (proof-done? *ps*)) (law-finish!))))))
     (prop))))

(law! 'ringoid-setoid-pts
  '(FORALL r (IMPLIES (IS-RINGOID r) (== (PTS (RINGOID-SETOID r)) (CARR r))))
  (lambda () (law-slot! 'RINGOID-SETOID 'PTS)))

(law! 'rq-carr
  '(FORALL r (IMPLIES (IS-RINGOID r) (== (CARR (RINGOID-QUOTIENT-RING r)) (QUOTIENT (RINGOID-SETOID r)))))
  (lambda () (law-slot! 'RINGOID-QUOTIENT-RING 'CARR)))

(law! 'rq-add
  '(FORALL r (IMPLIES (IS-RINGOID r) (== (ADD (RINGOID-QUOTIENT-RING r))
                   (DESCEND2 (RINGOID-SETOID r) (VNB-LAMBDA (LIST a b) (CARTESIAN (CARR r) (CARR r)) (CLASS (RINGOID-SETOID r) ((ADD r) a b)))))))
  (lambda () (law-slot! 'RINGOID-QUOTIENT-RING 'ADD)))

(law! 'rq-mul
  '(FORALL r (IMPLIES (IS-RINGOID r) (== (MUL (RINGOID-QUOTIENT-RING r))
                   (DESCEND2 (RINGOID-SETOID r) (VNB-LAMBDA (LIST a b) (CARTESIAN (CARR r) (CARR r)) (CLASS (RINGOID-SETOID r) ((MUL r) a b)))))))
  (lambda () (law-slot! 'RINGOID-QUOTIENT-RING 'MUL)))

(law! 'rq-neg
  '(FORALL r (IMPLIES (IS-RINGOID r) (== (NEG (RINGOID-QUOTIENT-RING r))
                   (DESCEND (RINGOID-SETOID r) (VNB-LAMBDA a (CARR r) (CLASS (RINGOID-SETOID r) ((NEG r) a)))))))
  (lambda () (law-slot! 'RINGOID-QUOTIENT-RING 'NEG)))

(law! 'rq-zero
  '(FORALL r (IMPLIES (IS-RINGOID r) (== (ZERO (RINGOID-QUOTIENT-RING r)) (CLASS (RINGOID-SETOID r) (ZERO r)))))
  (lambda () (law-slot! 'RINGOID-QUOTIENT-RING 'ZERO)))

(law! 'rq-one
  '(FORALL r (IMPLIES (IS-RINGOID r) (== (ONE (RINGOID-QUOTIENT-RING r)) (CLASS (RINGOID-SETOID r) (ONE r)))))
  (lambda () (law-slot! 'RINGOID-QUOTIENT-RING 'ONE)))

