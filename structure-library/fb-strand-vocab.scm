;;; fb-strand-vocab.scm -- UNIQUE ORIGINATION AMONG A SET OF NODES (the bundle form of the paper's
;;; "uniquely originating in C", Theorems 7.8 and 7.9 of Thayer, Herzog, Guttman, ~/docs/jcs_strand_spaces.pdf).
;;; Agent FB-STRAND, wave 2026-12-01.  Destination: structure-library/fb-strand-vocab.scm.  Library: strand.
;;; DEFINITIONS ONLY; the laws are proven in theorem-library/fb-strand-or.scm.
;;;
;;; The paper defines only origination unique among ALL nodes of the space (Def. 2.1 item 8, the library's
;;; UNIQUELY-ORIGINATES(sp, u), structure-library/strand-spaces.scm).  Theorems 7.8 and 7.9 say "Na (Nb) is
;;; uniquely originating in C" for a bundle C; the user's reading (2026-12-01): at most one node OF C at
;;; which the value originates.  Stated on a set N of nodes, so that the bundle form is N = BNODES(c):
;;;
;;;   UNIQUELY-ORIGINATES-IN(sp, u, N)   any two members of N on which u originates (in sp) are equal.
;;;
;;; UNIQUELY-ORIGINATES(sp, u) implies UNIQUELY-ORIGINATES-IN(sp, u, N) for every N
;;; (uniquely-originates-in-of-space); with u a subterm of some node of a bundle c, the form on BNODES(c)
;;; gives exactly one originating node of c (uniquely-originates-in-bundle-exists).
;;;
;;; STATEMENT CHECKS.  A definition; nothing asserted.  Binders fbu*_ are used by no other body in the tree.
;;; LOAD WINDOW: after structure-library/strand-spaces (ORIGINATES); anywhere in the strand block after it.

(def-predicate 'UNIQUELY-ORIGINATES-IN '(fbusp_ fbuu_ fbund_)
  '(FORALL fbux_ (IMPLIES (IN fbux_ fbund_) (IMPLIES (ORIGINATES fbusp_ fbuu_ fbux_)
     (FORALL fbuy_ (IMPLIES (IN fbuy_ fbund_) (IMPLIES (ORIGINATES fbusp_ fbuu_ fbuy_) (= fbuy_ fbux_))))))))
(notation! 'UNIQUELY-ORIGINATES-IN 'kind 'predicate 'arity 3
           'english "$2 originates on at most one node of $3 in the strand space $1")
