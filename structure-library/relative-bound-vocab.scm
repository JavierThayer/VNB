;;; relative-bound-vocab.scm -- the relative bound N_A(B) of an operator with respect to another (th-main 9.5).
;;; Vocabulary only.  (B48b, 2026-12-15.)
;;;
;;; IS-GRAPH-BOUND(v, g, b, al, be) is (9.9); see kato-rellich-vocab.
;;;   GRAPH-BOUND-SET(v, g, b)     the al for which some be satisfies (9.9).
;;;   IS-GRAPH-BOUNDED(v, g, b)    b is g-bounded: GRAPH-BOUND-SET is not empty.
;;;   GRAPH-REL-BOUND(v, g, b)     the infimum of GRAPH-BOUND-SET, the notes' N_A(B).
;;; Dependencies: kato-rellich-vocab, INF.  Library: compact-groups.

(def-functoid 'GRAPH-BOUND-SET '(krv_ krg_ krb_)
  '(SEP kral_ RR (FORSOME krbe_ (IS-GRAPH-BOUND krv_ krg_ krb_ kral_ krbe_))))
(def-predicate 'IS-GRAPH-BOUNDED '(krv_ krg_ krb_)
  '(FORSOME kral_ (IN kral_ (GRAPH-BOUND-SET krv_ krg_ krb_))))
(def-functoid 'GRAPH-REL-BOUND '(krv_ krg_ krb_)
  '(INF (GRAPH-BOUND-SET krv_ krg_ krb_)))

(notation! 'GRAPH-BOUND-SET 'kind 'functoid 'arity 3 'english "the set of relative bounds of $3 with respect to $2")
(notation! 'IS-GRAPH-BOUNDED 'kind 'predicate 'arity 3 'english "$3 is bounded relative to $2")
(notation! 'GRAPH-REL-BOUND 'kind 'functoid 'arity 3 'english "the relative bound of $3 with respect to $2" 'tex "N_{$2}({$3})")
