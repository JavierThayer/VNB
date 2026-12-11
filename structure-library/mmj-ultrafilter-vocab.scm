;;; mmj-ultrafilter-vocab.scm -- filters, ultrafilters, the ultrafilter limit lim* of a sequence in
;;; [0, +inf], and the extended quotient (construction-of-measures.pdf ch. 7 s.3.1: Remark 7.45, Eq. (246),
;;; Prop 7.47).  DEFINITIONS ONLY.  Agent MC7-G, wave M67 (2026-12-08).
;;; Destination: structure-library/mmj-ultrafilter-vocab.scm.  Library: analysis.
;;; Every quantifier over subsets of xs is guarded by (IN _ (POWER xs)), not (SUBSET _ xs): NBG refuses a
;;; SEP over a predicate whose definition quantifies over an unconfined class variable.
;;; Load window: after the files defining EINF, ESUP, IMAGE, COMPLEMENT-IN, CARD, ETIMES (extended-reals-pos,
;;; limsup-tests); before theorem-library/mmj-ultrafilter.scm.
;;;
;;;   IS-FILTER(xs, uf)        uf is a proper filter on the set xs: a family of subsets of xs containing xs,
;;;                            not containing the empty set, closed upward (inside xs) and under binary
;;;                            intersection.
;;;   IS-ULTRAFILTER(xs, uf)   a filter that contains, of every subset of xs, either it or its complement.
;;;   IS-NONPRINCIPAL-ULTRAFILTER(xs, uf)   an ultrafilter containing every cofinite subset of xs (the
;;;                            complement of every finite subset): the notes' ultrafilter of Remark 7.45.
;;;   ULIM(uf, xq)             Eq. (246), lim*_n x_n, read order-theoretically (map decision D1): the infimum
;;;                            in [0, +inf] over A in uf of the supremum of x on A.  For an ultrafilter it is
;;;                            the limit of x along uf in the order topology of [0, +inf] (the notes' net
;;;                            limit), and no topology on [0, +inf] is built.
;;;   SEQ-EPLUS(xq, yq)        the termwise sum n |-> eplus(xq(n), yq(n)) of two sequences in [0, +inf].
;;;   SEQ-EQUOT(yq, xq)        the termwise quotient n |-> EQUOT(yq(n), xq(n)) of two sequences in [0, +inf].
;;;   EQUOT(ey, ex)            the quotient ey / ex in [0, +inf] for ex in (0, +inf]: 0 when ex = +inf (the
;;;                            only case 7.47 (248) and the covering content (251) meet is ey finite there),
;;;                            otherwise etimes(ey, 1/ex).

(def-predicate 'IS-FILTER '(xs uf)
  '(AND (SUBSET uf (POWER xs))
   (AND (IN xs uf)
   (AND (NOT (IN EMPTY-SET uf))
   (AND (FORALL mja_ (IMPLIES (IN mja_ uf)
          (FORALL mjb_ (IMPLIES (IN mjb_ (POWER xs)) (IMPLIES (SUBSET mja_ mjb_) (IN mjb_ uf))))))
        (FORALL mja_ (IMPLIES (IN mja_ uf)
          (FORALL mjb_ (IMPLIES (IN mjb_ uf) (IN (INTERSECTION mja_ mjb_) uf))))))))))
(notation! 'IS-FILTER 'kind 'predicate 'arity 2
           'english "$2 is a proper filter on the set $1")

(def-predicate 'IS-ULTRAFILTER '(xs uf)
  '(AND (IS-FILTER xs uf)
        (FORALL mja_ (IMPLIES (IN mja_ (POWER xs)) (OR (IN mja_ uf) (IN (COMPLEMENT-IN xs mja_) uf))))))
(notation! 'IS-ULTRAFILTER 'kind 'predicate 'arity 2
           'english "$2 is an ultrafilter on the set $1")

(def-predicate 'IS-NONPRINCIPAL-ULTRAFILTER '(xs uf)
  '(AND (IS-ULTRAFILTER xs uf)
        (FORALL mjb_ (IMPLIES (IN mjb_ (POWER xs)) (IMPLIES (IN (CARD mjb_) NN) (IN (COMPLEMENT-IN xs mjb_) uf))))))
(notation! 'IS-NONPRINCIPAL-ULTRAFILTER 'kind 'predicate 'arity 2
           'english "$2 is an ultrafilter on the set $1 containing every cofinite subset of $1")

(def-functoid 'ULIM '(uf xq)
  '(EINF (SEP mjv_ RR-POS-STAR (FORSOME mja_ (AND (IN mja_ uf) (= mjv_ (ESUP (IMAGE xq mja_))))))))
(notation! 'ULIM 'kind 'functoid 'arity 2
           'english "the limit lim* of the sequence $2 along the ultrafilter $1")

(def-functoid 'SEQ-EPLUS '(xq yq)
  '(VNB-LAMBDA mjn_ NN (eplus (xq mjn_) (yq mjn_))))
(notation! 'SEQ-EPLUS 'kind 'functoid 'arity 2
           'english "the termwise sum of the sequences $1 and $2")

(def-functoid 'EQUOT '(ey ex)
  '(IF (= ex POS-INF) 0 (etimes ey (recip ex))))
(notation! 'EQUOT 'kind 'functoid 'arity 2
           'english "the quotient $1 / $2 in [0, +inf]")

(def-functoid 'SEQ-EQUOT '(yq xq)
  '(VNB-LAMBDA mjn_ NN (EQUOT (yq mjn_) (xq mjn_))))
(notation! 'SEQ-EQUOT 'kind 'functoid 'arity 2
           'english "the termwise quotient of the sequence $1 by the sequence $2")
