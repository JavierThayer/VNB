;;; mmn-haar-vocab.scm -- the left translate of a set in a group (construction-of-measures ch. 7 s.5,
;;; Prop 7.78: "invariant under left translation").  DEFINITIONS ONLY.  Bundle MC7-J (wave M67,
;;; 2026-12-08).  Helper prefix mmn-.
;;; Destination: structure-library/mmn-haar-vocab.scm.  Library: measure.
;;; Load window: after structure-library/group (CARR, OPR); before theorem-library/mmn-haar.
;;;
;;;   GROUP-LEFT-TRANSLATE(g, a, e)   a e = {a x : x in e}, the left translate of e by a in the group g.
;;;     For a metric group G the tree's LEFT-TRANSLATE(G, a, e) (cg-haar-vocab, library compact-groups) is
;;;     the same set; GROUP-LEFT-TRANSLATE takes a GROUP so the measure library can state invariance
;;;     (mmn-haar-groups proves left-translate-group-left-translate).
;;; BINDERS: hlgg_ hlga_ hlge_ hlgy_ hlgx_; bound nowhere else in the tree.

(def-functoid 'GROUP-LEFT-TRANSLATE '(hlgg_ hlga_ hlge_)
  '(SEP hlgy_ (CARR hlgg_) (FORSOME hlgx_ (AND (IN hlgx_ hlge_) (= hlgy_ ((OPR hlgg_) hlga_ hlgx_))))))
(notation! 'GROUP-LEFT-TRANSLATE 'kind 'functoid 'arity 3 'english "the left translate by $2 of the set $3 in the group $1"
           'tex "{$2}{$3}")
