;;; splitting-field-vocab.scm -- VOCABULARY FOR EXTENSIONS OF FINITE FIELDS (finite-fields.pdf ch. 2, 2.11 to 2.23), B47b, 2026-12-15.
;;; An extension of a field k is a field e with a ring homomorphism h from k to e (it is one to one); a subfield is IS-NF-SUBFIELD.
;;;   POLY-MAP(h, p)        the polynomial with the coefficients h(p(i)): p read over the extension
;;;   SPLITS-OVER(k, p)     p in k[x] is a constant times a finite product of factors x - a(i), a(i) in k
;;;   SUBFIELD-RING(k, s)   the subfield s of k as a field of its own, with the operations of k
;;; Load after gal-poly-vocab.

(def-functoid 'POLY-MAP '(h p) '(VNB-LAMBDA k_ NN (h (p k_))))
(notation! 'POLY-MAP 'kind 'functoid 'arity 2 'english "the polynomial $2 with $1 applied to its coefficients")

(def-predicate 'SPLITS-OVER '(k p)
  '(FORSOME c_ (AND (IN c_ (CARR k)) (FORSOME n_ (AND (IN n_ NN) (FORSOME a_ (AND (IN a_ (FUN NN (CARR k)))
     (= p ((MUL (POLY k)) (MONOMIAL k c_ 0) (PROD-RING (POLY k) (VNB-LAMBDA i_ NN (X-MINUS k (a_ i_))) (INTERVAL 1 n_)))))))))))
(notation! 'SPLITS-OVER 'kind 'predicate 'arity 2 'english "$2 is a constant times a product of factors x - a with a in $1")

(def-functoid 'SUBFIELD-RING '(k s)
  '(LIST s (VNB-LAMBDA (LIST x_ y_) (CARTESIAN s s) ((ADD k) x_ y_)) (VNB-LAMBDA (LIST x_ y_) (CARTESIAN s s) ((MUL k) x_ y_)) (VNB-LAMBDA x_ s ((NEG k) x_)) (ZERO k) (ONE k)))
(notation! 'SUBFIELD-RING 'kind 'functoid 'arity 2 'english "the subfield $2 of $1 as a field")
