;;; list-recursion.scm -- the two axioms of lists, and CONS.
;;;
;;; A list is a function on {1, .., n}; TUPLES(A) is the class of the lists with entries in A.
;;; library.scm types LENGTH(L) (length-in-nn) and the entries (nth-in-range).  Two axioms say the rest
;;; (the user's decision, 2026-12-16; FACTS-107):
;;;
;;;   tuple-tabulation   n in NN, f(i) in A for 1 <= i <= n: there is a list over A of length n whose
;;;                      i-th entry is f(i).  A may be a proper class: {(i, f(i))} is a set by replacement.
;;;   tuple-equality     two lists of the same length with the same entries are equal, whatever classes
;;;                      they are typed in.  With ONE class A the laws below do not follow.
;;;
;;; They replace two earlier axioms, tuple-length-zero and tuple-cons-decompose, and the equations of
;;; CONS.  CONS is now DEFINED, and all of these are theorems: theorem-library/list-laws.scm.
;;; List induction is proven from them in theorem-library/tuples-induction.scm.

(fluid-let ((*current-provenance* 'primitive))

(add-axiom! *library* 'tuple-tabulation
  '(FORALL n (IMPLIES (IN n NN)
    (FORALL A (FORALL f
      (IMPLIES (FORALL i_ (IMPLIES (AND (IN i_ NN) (AND (<= 1 i_) (<= i_ n)))
                                   (IN (f i_) A)))
        (FORSOME L (AND (IN L (TUPLES A))
                   (AND (= (LENGTH L) n)
                        (FORALL i_ (IMPLIES (AND (IN i_ NN) (AND (<= 1 i_) (<= i_ n)))
                                            (= (NTH i_ L) (f i_)))))))))))))

(add-axiom! *library* 'tuple-equality
  '(FORALL A (FORALL B (FORALL L (FORALL M
     (IMPLIES (IN L (TUPLES A))
     (IMPLIES (IN M (TUPLES B))
     (IMPLIES (= (LENGTH L) (LENGTH M))
     (IMPLIES (FORALL k_ (IMPLIES (AND (IN k_ NN) (AND (<= 1 k_) (<= k_ (LENGTH L))))
                                  (= (NTH k_ L) (NTH k_ M))))
       (= L M))))))))))

)   ; end primitive -- 2 axioms
(topic! 'tuple-tabulation 'combinatorial)
(topic! 'tuple-equality 'combinatorial)

;;; CONS(x, L): the list with first entry x whose other entries are those of L.  It denotes for x in SET
;;; and L in TUPLES(SET) (cons-spec).  The laws cons-in-tuples, length-cons, nth-cons-1, nth-cons-succ,
;;; tuple-length-zero, tuple-cons-decompose, and makeset-cons and empty-in-tuples, are THEOREMS.
;;; The guards: `x in SET' (the user's decision, 2026-10-13): a list has sets for entries, so [ORD] and
;;; CONS(ORD, L) do not denote.  `L in TUPLES(SET)' (2026-11-22; on nth-cons-succ since 2026-12-16): no
;;; axiom says that LENGTH(L) denotes only for a list.  `tuples-in-tuples-set' gives it from L in TUPLES(A).
(def-functoid 'CONS '(x L)
  '(IOTA t_ (AND (IN t_ (TUPLES SET))
            (AND (= (LENGTH t_) (succ (LENGTH L)))
            (AND (= (NTH 1 t_) x)
                 (FORALL i_ (IMPLIES (AND (IN i_ NN) (AND (<= 1 i_) (<= i_ (LENGTH L))))
                                     (= (NTH (succ i_) t_) (NTH i_ L)))))))))

;;; -----------------------------------------------------------------------
;;; NO NATURAL NUMBER IS A LIST.  One primitive fact (agent SB-5, 2026-10-26; wired 2026-10-27).
;;;
;;; THE USER'S DECISION, 2026-10-26 (the token law, option (A) of scratchpad/triage/SB-5-REPORT.md).
;;;
;;; WHY THIS AXIOM IS INCLUDED.
;;;
;;; (1) No set is provably a non-list without it.  The base theory pins lists down only through their
;;;     length and their entries: TUPLES has typing, length and entry axioms and the two axioms above,
;;;     and CONS is defined from them.  None of these says WHICH sets [] and CONS(x, m) are, and none says that a
;;;     given set is NOT a list.  All of them remain true in a model in which every set is a list (under
;;;     global choice the classes V and V^{<omega} are equinumerous; encode the lists through such a
;;;     bijection).  Hence, for every particular x, "x is not a list" is independent of the base theory.
;;;
;;; (2) Without it the token law is satisfied only by the empty token set.  IS-TOKEN-SET(T)
;;;     (structure-library/strand-messages.scm) requires that no member of T be in TUPLES(SET).  In the
;;;     model of (1), TUPLES(SET) contains every set, so the only token set is EMPTY-SET and every strand
;;;     space has no tokens.  Every strand-space theorem is then a statement about structures the theory
;;;     cannot exhibit, and may hold vacuously; and no concrete bundle, in particular the counterexample of
;;;     strand-spaces section 7.3.3, can be constructed, since its names, nonces and keys must be distinct
;;;     tokens.  With the axiom, every subset of NN is a token set (nn-subset-token-set).
;;;
;;; (3) Relative consistency: the Kuratowski-pair model of lists.  Interpret the naturals as the von
;;;     Neumann naturals, [] as a set that is neither a natural nor a Kuratowski pair (for example
;;;     {2} = {{0, 1}}), and CONS(x, m) as the Kuratowski pair (x, m) = {{x}, {x, m}}, with LENGTH and NTH
;;;     defined by recursion on this encoding.  Every TUPLES, CONS, LENGTH and NTH axiom of the tree holds
;;;     in this interpretation.  No von Neumann natural is a Kuratowski pair: 0 is empty; 1 = {0} would
;;;     need {x} = 0; 2 = {0, 1} would need {x} = 1, so x = 0, and then {x, m} = 0, which is impossible;
;;;     every n >= 3 has at least three members, while a pair has at most two.  No natural is [] either.
;;;     So no natural is a list, and the axiom is consistent relative to NBG with the rest of the base
;;;     theory.  (The numbers of the tree are otherwise axiomatic, number-systems.scm and ordinals.scm,
;;;     so this interpretation of NN is compatible with them.)
;;;
;;; WHAT THE STAMP CLAIMS.  `primitive' contributes {} to every bill.  The claim is that a natural number
;;; is a number and not a finite sequence; this is part of what the two notions mean in this tree, in the
;;; way pos-inf-above-reals is part of what POS-INF means.  The decision is the user's, 2026-10-26 (option
;;; (A) of scratchpad/triage/SB-5-REPORT.md).
;;;
;;; SAFETY SCAN (2026-10-26, on the band 401ea2bd; SB-5-REPORT.md): no primitive, definitional or
;;; asserted fact, no kernel rule (tuples-intro and tuples-elim act on literal LIST terms only) and no
;;; oracle (arith decides membership in NN, ZZ, QQ, RR and CC only) places a natural in TUPLES of
;;; anything or equates [] or a CONS with a number.
(fluid-let ((*current-provenance* 'primitive))
  (add-axiom! *library* 'nn-not-a-list
    '(FORALL n (IMPLIES (IN n NN) (NOT (IN n (TUPLES SET)))))))
(topic! 'nn-not-a-list 'combinatorial)
