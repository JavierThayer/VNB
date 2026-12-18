;;; meta-core.scm -- THE CORE OF K2: well-formedness, sequents, the core rule relations,
;;; DERIVABLE, and the eight kernel relations transcribed (three in phase 2, five by META-KIT).
;;; (docs/meta-k2-admissibility-2026-10-08.md, sections 3, 4 and 5, phase 2.)
;;; DEFINITIONS ONLY; the laws are in theorem-library/meta-core-laws.scm.
;;; Agent META-2, 2026-10-08.  Builds on structure-library/meta-syntax.scm (phase 1), which it
;;; does not edit.  Every binder and parameter here is an mc*_ name.
;;;
;;; 1. THE HEAD TABLE.  Head codes are NUMERALS, not def-constants: two codes are told apart
;;;    by `arith' (3 /= 5), with no table of distinctness laws, exactly as phase 1 told the node
;;;    tags apart.  A def-constant per head would cost one unfold theorem and one distinctness
;;;    fact per pair.  The table (the translator of K3 must mirror it):
;;;
;;;      APP heads (node [3, h, l]):                   BIND heads (node [4, h, nb, a, b]):
;;;        0 TRUTH        arity 0  -> formula            20 FORALL      nb 1, a = []     body formula -> formula
;;;        1 FALSITY      arity 0  -> formula            21 FORSOME     nb 1, a = []     body formula -> formula
;;;        2 NOT          1 formula -> formula           22 SEP         nb 1, a = [A]    body formula -> term
;;;        3 AND  4 OR  5 IMPLIES  6 IFF                 23 COMP        nb 1, a = []     body formula -> term
;;;                       2 formulas -> formula          24 BIG-UNION   nb 1, a = [A]    body term    -> term
;;;        7 IN  8 =  9 ==  2 terms -> formula           25 IOTA        nb 1, a = []     body formula -> term
;;;       10 a PREDICATE application: any arity,         26 VNB-LAMBDA  nb 1, a = [A]    body term    -> term
;;;          terms -> formula (the first argument        27 IF          nb 0, a = [t1, t2] body formula -> term
;;;          a CONST naming the predicate)                  (IF p t1 t2 is a binder of NO variable:
;;;      >= 11 TERM heads, any arity, terms -> term:          its two branches are the outside list,
;;;         11 UNION 12 INTERSECTION 13 CARTESIAN             its condition the body, so the one
;;;         14 TUPLES 15 NTH 16 LENGTH 17 LIST                position of mixed kind is the body)
;;;         18 APPLY (set-function application f(a ..))
;;;         19 FUN; 30 and above: the named term constants (PAIR, succ, +, a functoid name ...);
;;;         30 succ, 31 succ_ORD, 33-44 the fixed heads below; 32 and 45 on the functoid rows (4.10)
;;;    CONST codes (node [2, c]): an EVEN code 2k is the numeral k (ENC-NUM); an ODD code is a
;;;    named constant, 1 = SET (ENC-SETC); the others (NN, RR, EMPTY-SET ...) are the
;;;    translator's to assign.  An odd code is either a TERM constant or a PREDICATE NAME (the
;;;    first argument of a head-10 atom); PRED-CODE (section 4.7, (8)) lists the predicate names:
;;;    7 ORD-LT, 9 LIMIT-ORD (meta-ind.scm), 11 <=, 13 < (meta-def.scm).  (META-10, 2026-10-17.)
;;;    The arity of the term heads >= 11 is NOT checked (TUPLES with three arguments is WF): the
;;;    schemas of the core name each head at its intended arity, so a mis-arity term is an
;;;    uninterpreted term no rule speaks of.  The connectives and relations are checked exactly.
;;;    K2R5 (2026-11-23, the user's approval): the two definedness schemas that name a head through
;;;    a head CLASS (CR-DEF-TOTAL through TOTAL-HEAD, CR-DEF-STRICT-ARG through STRICT-HEAD, section
;;;    4.7) used to accept every argument list, so the core derived  => succ() = succ()  and
;;;    => INTERSECTION() = INTERSECTION(), terms the reading gives no value.  Both now also name
;;;    HEAD-AR(h, n) (section 4.7): the head h is applied to n arguments, n an arity its axioms are
;;;    about (the arities of kernel formation, wff.scm make-wff, and of the kernel's total-head arity
;;;    list).  Formation itself still checks no arity of a term head; a mis-arity term is WF and no
;;;    definedness schema speaks of it.
;;;    THE FIXED TERM HEADS 33-44 (K2R5, 2026-11-23; the twelve heads of the kernel's *total-term-heads*
;;;    that had no code, approved 11-23 ~04:40Z), with their arities (HEAD-AR):
;;;        33 COMPLEMENT-IN 2    34 POWER (the power set) 1   35 IMAGE 2        36 ORD-SEGMENT 1
;;;        37 INJECTION 2        38 BIJECTION 2               39 MATRIX 1       40 MAKE-SET 1
;;;        41 PARTIAL-FUN 1 or 2 42 DOM 1                     43 RES 2          44 SQN 1
;;;    and the arities of the earlier heads: 7 IN, 8 = 2; 11 UNION, 12 INTERSECTION >= 2; 13 CARTESIAN
;;;    >= 1; 14 TUPLES 1; 15 NTH 2; 16 LENGTH 1; 17 LIST any; 18 APPLY 2; 19 FUN 1 or 2; 30 succ,
;;;    31 succ_ORD 1.  The codes 33-44 are FIXED heads, not rows of the functoid table FUN-DEF (4.10):
;;;    the translator of K3 gives the functoid rows the codes 32 and 45 onward.  SQN is a def-functoid
;;;    with a fixed code: the translator writes NO row for it, and its unfold SQN(a) == FUN(NN, a) is
;;;    then a member of T (an encoded definitional axiom), not an instance of CR-FUNCTOID-BETA-EQ.
;;;    POWER 34 is the one-argument power set only; the two-argument exponentiation x^n, which case
;;;    folding spells the same, is an arithmetic head and has no code here (K3).
;;;    The codes 33-44 are TOTAL-HEAD codes (K2R5) and STRICT-HEAD codes (STRICT12, 2026-11-23, D1).
;;;
;;; 2. WELL-FORMEDNESS (the phase-1 device: a map per stage with the KEEP clause, read at the
;;;    shared EXPR-RANK).  The value is a SET OF KINDS, 1 = term, 2 = formula, so that the APP and
;;;    BIND cases are SEPs over NN whose conditions name the children through MAKE-SET (the shape
;;;    of LCD, whose congruence driver applies unchanged):
;;;      WKS(FVAR n) = WKS(BVAR k) = WKS(CONST c) = {1}
;;;      WKS(APP h l)        = { kk | kk = HD-RES(h), APP-AR-OK(h, |l|), every child has kind HD-ARGK(h) }
;;;      WKS(BIND h nb a b)  = { kk | kk = HD-BRES(h), BIND-SIG(h, nb, |a|), every outside child has
;;;                                   kind 1, the body has kind HD-BODY(h) }
;;;    WF-TERM(e) is 1 in WKS(e), WF-FML(e) is 2 in WKS(e).  A node has at most one kind.
;;;    CLF (the sentences of the object language) = the WF formulas that are LOCALLY CLOSED (free
;;;    names allowed, no dangling index); CLT likewise for terms.
;;;
;;; 3. SEQUENTS.  CTX-SET = the FINITE subsets of CLF (carved out of POWER(CLF), so a SET);
;;;    SEQ-SET = CTX-SET x CLF; a sequent is the 2-list [Gamma, G]; Gamma + A is CTX-ADD(Gamma, A) =
;;;    Gamma u {A}; CTX-FV(Gamma) is the union of the free names of its members.
;;;
;;; 4. THE CORE RELATIONS CR-<NAME>(T, hs, c): T a set of formulas, hs a LIST of sequents, c a
;;;    sequent.  The core is the design note's (4.1-4.6), NOT the kernel checkers'; where the
;;;    note's wording is unsound or unencodable the relation below departs from it and the
;;;    departure is marked DEPARTS.  The elimination rules are stated KEEPING the eliminated
;;;    formula (the kernel's "replace" forms follow by weakening).  The well-formedness of the
;;;    conclusion is required once, in CORE-CLOSED (c in SEQ-SET), not in each relation.
;;;
;;; 5. CORE-RULE(T, hs, c) is the DISJUNCTION of the relations: a disjunction because a closure
;;;    theorem per relation is then one `prop' step from the relation to CORE-RULE (a tagged form
;;;    [tag, hs, c] would need a tag equation per relation and buys nothing here).
;;;    CORE-CLOSED(T, S): every instance with its hypotheses in S and its conclusion in SEQ-SET has its
;;;    conclusion in S.  DERIVABLE(T) is the intersection of the CORE-CLOSED subsets of SEQ-SET
;;;    (SUBTERM-REL's device, strand-messages.scm).
;;;
;;; Dependencies: structure-library/meta-syntax (EXPR-SET, the constructors, EXPR-FV, EXPR-SUBST,
;;; EXPR-OPEN, EXPR-LC, EXPR-RANK, EXPR-STAGE), structure-library/ordinals (def-by-nn-recursion),
;;; list-recursion (MAKE-SET), cardinality (CARD); app-in-set and expr-stage-in-set, for the two theorems
;;; before WKS-STAGE (its base and its step give sets).

;;; -----------------------------------------------------------------------
;;; 1. The head table.

(def-functoid 'HD-RES   '(mch_) '(IF (<= mch_ 10) 2 1))
(notation! 'HD-RES 'kind 'functoid 'arity 1 'english "the kind of an application of the head $1")
(def-functoid 'HD-ARGK  '(mch_) '(IF (<= mch_ 6) 2 1))
(notation! 'HD-ARGK 'kind 'functoid 'arity 1 'english "the kind of the arguments of the head $1")
(def-predicate 'APP-AR-OK '(mch_ mcn_)
  '(OR (<= 10 mch_)
       (OR (AND (<= mch_ 1) (= mcn_ 0))
           (OR (AND (= mch_ 2) (= mcn_ 1))
               (AND (<= 3 mch_) (= mcn_ 2))))))
(notation! 'APP-AR-OK 'kind 'predicate 'arity 2 'english "$2 is an arity allowed for the head $1")

(def-functoid 'HD-BRES  '(mch_) '(IF (<= mch_ 21) 2 1))
(notation! 'HD-BRES 'kind 'functoid 'arity 1 'english "the kind of a binder of head $1")
(def-functoid 'HD-BODY  '(mch_) '(IF (OR (= mch_ 24) (= mch_ 26)) 1 2))
(notation! 'HD-BODY 'kind 'functoid 'arity 1 'english "the kind of the body of a binder of head $1")
(def-predicate 'BIND-SIG '(mch_ mcnb_ mcn_)
  '(OR (AND (<= 20 mch_) (AND (<= mch_ 21) (AND (= mcnb_ 1) (= mcn_ 0))))
       (OR (AND (OR (= mch_ 22) (OR (= mch_ 24) (= mch_ 26))) (AND (= mcnb_ 1) (= mcn_ 1)))
           (OR (AND (OR (= mch_ 23) (= mch_ 25)) (AND (= mcnb_ 1) (= mcn_ 0)))
               (AND (= mch_ 27) (AND (= mcnb_ 0) (= mcn_ 2)))))))
(notation! 'BIND-SIG 'kind 'predicate 'arity 3
           'english "the head $1 binds $2 variables over $3 outside arguments")

;;; -----------------------------------------------------------------------
;;; 2. Well-formedness.

;;; The goal (IN T SET), with T = T in the context and the sethood of T's domain there: T is the
;;; value at 0 of the function  z -> T  on NN, and an application that denotes, denotes a set.
(define (mcw-value-in-set! t)
  (let* ((k (list 'VNB-LAMBDA 'wtcz_ 'NN t)) (k0 (list k 0)))
    (fact 'nn-zero-in)
    (dk-have! (list '== k0 t) (lambda () (dk-lam-b!) (qrfl)))
    (dk-have! (list '= k0 k0) (lambda () (subst (list '== k0 t)) (ass)))
    (fact 'app-in-set k 0)
    (subst (list '== t k0))
    (ass)))
;;; The same for a map given on EXPR-STAGE(n), or on EXPR-STAGE(n) x NN.
(define (mcw-stage-map-in-set! n)
  (dk-peel!)
  (let* ((t (cadr (dk-goal))) (dom (caddr t)) (st (list 'EXPR-STAGE n)))
    (if (pair? n) (fact 'nn-succ-closed (cadr n)) (fact 'nn-zero-in))
    (fact 'expr-stage-in-set n)
    (if (not (equal? dom st))
        (begin (fact 'nn-is-set) (fact 'cartesian-set-iff st 'NN)))
    (mcw-value-in-set! t)))
;; The recursion command asks that the base and the step give a set wherever they denote, the step
;; for every class g_ in the place of the recursive values.
(sp (make-wff (let ((t '(VNB-LAMBDA mce_ (EXPR-STAGE 0) (PAIR 1 1))))
  `(IMPLIES (= ,t ,t) (IN ,t SET)))))
(mcw-stage-map-in-set! 0)
(qed 'wks-stage-base-in-set)
(sp (make-wff (let ((t '(VNB-LAMBDA mce_ (EXPR-STAGE (succ mcn_))
                  (IF (IN mce_ (EXPR-STAGE mcn_))
                      ((g_ mcn_) mce_)
                      (IF (= (NTH 1 mce_) 3)
                          (SEP mckk_ NN (AND (= mckk_ (HD-RES (NTH 2 mce_)))
                                        (AND (APP-AR-OK (NTH 2 mce_) (LENGTH (NTH 3 mce_)))
                                             (FORALL mcw_ (IMPLIES (IN mcw_ (MAKE-SET (NTH 3 mce_)))
                                                                   (IN (HD-ARGK (NTH 2 mce_)) ((g_ mcn_) mcw_)))))))
                          (SEP mckk_ NN (AND (= mckk_ (HD-BRES (NTH 2 mce_)))
                                        (AND (BIND-SIG (NTH 2 mce_) (NTH 3 mce_) (LENGTH (NTH 4 mce_)))
                                        (AND (FORALL mcw_ (IMPLIES (IN mcw_ (MAKE-SET (NTH 4 mce_)))
                                                                   (IN 1 ((g_ mcn_) mcw_))))
                                             (IN (HD-BODY (NTH 2 mce_)) ((g_ mcn_) (NTH 5 mce_))))))))))))
  `(FORALL g_ (FORALL mcn_ (IMPLIES (IN mcn_ NN) (IMPLIES (= ,t ,t) (IN ,t SET))))))))
(mcw-stage-map-in-set! '(succ mcn_))
(qed 'wks-stage-step-in-set)
(definition-witness! 'WKS-STAGE 'wks-stage-base-in-set 'wks-stage-step-in-set)
(def-by-nn-recursion 'WKS-STAGE '()
  '(VNB-LAMBDA mce_ (EXPR-STAGE 0) (PAIR 1 1))
  '(mcn_ mcv_)
  '(VNB-LAMBDA mce_ (EXPR-STAGE (succ mcn_))
     (IF (IN mce_ (EXPR-STAGE mcn_))
         (mcv_ mce_)
         (IF (= (NTH 1 mce_) 3)
             (SEP mckk_ NN (AND (= mckk_ (HD-RES (NTH 2 mce_)))
                           (AND (APP-AR-OK (NTH 2 mce_) (LENGTH (NTH 3 mce_)))
                                (FORALL mcw_ (IMPLIES (IN mcw_ (MAKE-SET (NTH 3 mce_)))
                                                      (IN (HD-ARGK (NTH 2 mce_)) (mcv_ mcw_)))))))
             (SEP mckk_ NN (AND (= mckk_ (HD-BRES (NTH 2 mce_)))
                           (AND (BIND-SIG (NTH 2 mce_) (NTH 3 mce_) (LENGTH (NTH 4 mce_)))
                           (AND (FORALL mcw_ (IMPLIES (IN mcw_ (MAKE-SET (NTH 4 mce_)))
                                                      (IN 1 (mcv_ mcw_))))
                                (IN (HD-BODY (NTH 2 mce_)) (mcv_ (NTH 5 mce_)))))))))))
(notation! 'WKS-STAGE 'kind 'functoid 'arity 1 'english "the kind map on the stage $1")

(def-functoid 'EXPR-WKS '(mce_) '((WKS-STAGE (EXPR-RANK mce_)) mce_))
(notation! 'EXPR-WKS 'kind 'functoid 'arity 1 'english "the kinds of the expression $1")

(def-predicate 'WF-TERM '(mce_) '(IN 1 (EXPR-WKS mce_)))
(notation! 'WF-TERM 'kind 'predicate 'arity 1 'english "$1 is a well-formed term")
(def-predicate 'WF-FML '(mce_) '(IN 2 (EXPR-WKS mce_)))
(notation! 'WF-FML 'kind 'predicate 'arity 1 'english "$1 is a well-formed formula")

(def-constant 'CLF '(clf-def (== CLF (SEP mce_ EXPR-SET (AND (WF-FML mce_) (EXPR-LC mce_))))))
(notation! 'CLF 'kind 'constant 'arity 0 'english "the sentences (locally closed well-formed formulas)")
(def-constant 'CLT '(clt-def (== CLT (SEP mce_ EXPR-SET (AND (WF-TERM mce_) (EXPR-LC mce_))))))
(notation! 'CLT 'kind 'constant 'arity 0 'english "the locally closed well-formed terms")

;;; -----------------------------------------------------------------------
;;; The encoded constructors of the heads the core names.

(def-constant 'ENC-TRUTH   '(enc-truth-def   (== ENC-TRUTH (EAPP 0 (LIST)))))
(def-constant 'ENC-FALSITY '(enc-falsity-def (== ENC-FALSITY (EAPP 1 (LIST)))))
(def-functoid 'ENC-NOT '(mcp_)      '(EAPP 2 (LIST mcp_)))
(def-functoid 'ENC-AND '(mcp_ mcq_) '(EAPP 3 (LIST mcp_ mcq_)))
(def-functoid 'ENC-OR  '(mcp_ mcq_) '(EAPP 4 (LIST mcp_ mcq_)))
(def-functoid 'ENC-IMP '(mcp_ mcq_) '(EAPP 5 (LIST mcp_ mcq_)))
(def-functoid 'ENC-IFF '(mcp_ mcq_) '(EAPP 6 (LIST mcp_ mcq_)))
(def-functoid 'ENC-IN  '(mcp_ mcq_) '(EAPP 7 (LIST mcp_ mcq_)))
(def-functoid 'ENC-EQ  '(mcp_ mcq_) '(EAPP 8 (LIST mcp_ mcq_)))
(def-functoid 'ENC-QEQ '(mcp_ mcq_) '(EAPP 9 (LIST mcp_ mcq_)))
(def-functoid 'ENC-UNION '(mcl_)    '(EAPP 11 mcl_))
(def-functoid 'ENC-INTER '(mcl_)    '(EAPP 12 mcl_))
(def-functoid 'ENC-CART  '(mcl_)    '(EAPP 13 mcl_))
(def-functoid 'ENC-TUPLES '(mcp_)   '(EAPP 14 (LIST mcp_)))
(def-functoid 'ENC-NTH '(mcp_ mcq_) '(EAPP 15 (LIST mcp_ mcq_)))
(def-functoid 'ENC-LENGTH '(mcp_)   '(EAPP 16 (LIST mcp_)))
(def-functoid 'ENC-LIST '(mcl_)     '(EAPP 17 mcl_))
(def-functoid 'ENC-APPLY '(mcp_ mcq_) '(EAPP 18 (LIST mcp_ mcq_)))
(def-functoid 'ENC-FUN '(mcp_ mcq_) '(EAPP 19 (LIST mcp_ mcq_)))
(def-functoid 'ENC-ALL '(mcb_)      '(EBIND 20 1 (LIST) mcb_))
(def-functoid 'ENC-EX  '(mcb_)      '(EBIND 21 1 (LIST) mcb_))
(def-functoid 'ENC-SEP '(mca_ mcb_) '(EBIND 22 1 (LIST mca_) mcb_))
(def-functoid 'ENC-COMP '(mcb_)     '(EBIND 23 1 (LIST) mcb_))
(def-functoid 'ENC-BU  '(mca_ mcb_) '(EBIND 24 1 (LIST mca_) mcb_))
(def-functoid 'ENC-IOTA '(mcb_)     '(EBIND 25 1 (LIST) mcb_))
(def-functoid 'ENC-LAM '(mca_ mcb_) '(EBIND 26 1 (LIST mca_) mcb_))
(def-functoid 'ENC-IF  '(mcp_ mca_ mcb_) '(EBIND 27 0 (LIST mca_ mcb_) mcp_))
(def-functoid 'ENC-NUM '(mck_)      '(ECONST (* 2 mck_)))
(def-constant 'ENC-SETC '(enc-setc-def (== ENC-SETC (ECONST 1))))
(for-each (lambda (e) (notation! (car e) 'kind 'functoid 'arity (cadr e) 'english (caddr e)))
  '((ENC-NOT 1 "the encoded negation of $1") (ENC-AND 2 "the encoded conjunction of $1 and $2")
    (ENC-OR 2 "the encoded disjunction of $1 and $2") (ENC-IMP 2 "the encoded implication from $1 to $2")
    (ENC-IFF 2 "the encoded equivalence of $1 and $2") (ENC-IN 2 "the encoded membership of $1 in $2")
    (ENC-EQ 2 "the encoded equation $1 = $2") (ENC-QEQ 2 "the encoded quasi-equation $1 == $2")
    (ENC-UNION 1 "the encoded union of the list $1") (ENC-INTER 1 "the encoded intersection of the list $1")
    (ENC-CART 1 "the encoded product of the list $1") (ENC-TUPLES 1 "the encoded tuples over $1")
    (ENC-NTH 2 "the encoded $1-th entry of $2") (ENC-LENGTH 1 "the encoded length of $1")
    (ENC-LIST 1 "the encoded list of the entries of $1") (ENC-APPLY 2 "the encoded application of $1 to $2")
    (ENC-FUN 2 "the encoded functions from $1 to $2") (ENC-ALL 1 "the encoded universal with body $1")
    (ENC-EX 1 "the encoded existential with body $1") (ENC-SEP 2 "the encoded separation of $1 by $2")
    (ENC-COMP 1 "the encoded comprehension by $1") (ENC-BU 2 "the encoded union over $1 of $2")
    (ENC-IOTA 1 "the encoded description by $1") (ENC-LAM 2 "the encoded lambda over $1 with body $2")
    (ENC-IF 3 "the encoded conditional term on $1") (ENC-NUM 1 "the encoded numeral $1")))
(notation! 'ENC-TRUTH 'kind 'constant 'arity 0 'english "the encoded TRUTH")
(notation! 'ENC-FALSITY 'kind 'constant 'arity 0 'english "the encoded FALSITY")
(notation! 'ENC-SETC 'kind 'constant 'arity 0 'english "the encoded class SET")

;;; The n-ary formulas of 4.6, by recursion on a count n (the first n entries of a list),
;;; LEFT-nested over a TRUTH / FALSITY base:  ORL(x, l, 3) = ((FALSITY or x in l1) or x in l2) or x in l3.
;;; The shape is the core's choice: the kernel's n-ary UNION and INTERSECTION meet the right-nested
;;; connectives only through the schema, and a recursion on the count is an `ni' (no list
;;; induction, no subtraction).
(def-by-nn-recursion 'ENC-ORL '(mcx_ mcl_) 'ENC-FALSITY '(mcn_ mcv_)
  '(ENC-OR mcv_ (ENC-IN mcx_ (NTH (succ mcn_) mcl_))))
(def-by-nn-recursion 'ENC-ANDL '(mcx_ mcl_) 'ENC-TRUTH '(mcn_ mcv_)
  '(ENC-AND mcv_ (ENC-IN mcx_ (NTH (succ mcn_) mcl_))))
(def-by-nn-recursion 'ENC-ANDE '(mcl_ mca_) 'ENC-TRUTH '(mcn_ mcv_)
  '(ENC-AND mcv_ (ENC-IN (NTH (succ mcn_) mcl_) mca_)))
(def-by-nn-recursion 'ENC-CARTL '(mcx_ mcl_) 'ENC-TRUTH '(mcn_ mcv_)
  '(ENC-AND mcv_ (ENC-IN (ENC-NTH (ENC-NUM (succ mcn_)) mcx_) (NTH (succ mcn_) mcl_))))
(def-by-nn-recursion 'ENC-EQL '(mcl_ mca_) 'ENC-TRUTH '(mcn_ mcv_)
  '(ENC-AND mcv_ (ENC-EQ (NTH (succ mcn_) mcl_) (NTH (succ mcn_) mca_))))
(notation! 'ENC-ORL 'kind 'functoid 'arity 3 'english "the disjunction of $1 in the first $3 entries of $2")
(notation! 'ENC-ANDL 'kind 'functoid 'arity 3 'english "the conjunction of $1 in the first $3 entries of $2")
(notation! 'ENC-ANDE 'kind 'functoid 'arity 3 'english "the conjunction of the first $3 entries of $1 in $2")
(notation! 'ENC-CARTL 'kind 'functoid 'arity 3 'english "the componentwise memberships of $1 in the first $3 entries of $2")
(notation! 'ENC-EQL 'kind 'functoid 'arity 3 'english "the componentwise equations of the first $3 entries of $1 and $2")

;;; -----------------------------------------------------------------------
;;; 3. Contexts and sequents.

(def-constant 'CTX-SET '(ctx-def (== CTX-SET (SEP mcg_ (POWER CLF) (IN (CARD mcg_) NN)))))
(notation! 'CTX-SET 'kind 'constant 'arity 0 'english "the contexts (finite sets of sentences)")
(def-constant 'SEQ-SET '(seq-def (== SEQ-SET (CARTESIAN CTX-SET CLF))))
(notation! 'SEQ-SET 'kind 'constant 'arity 0 'english "the sequents")
(def-functoid 'CTX-ADD '(mcg_ mca_) '(UNION mcg_ (PAIR mca_ mca_)))
(notation! 'CTX-ADD 'kind 'functoid 'arity 2 'english "the context $1 extended by $2")
(def-functoid 'CTX-FV '(mcg_) '(BIG-UNION mcw_ mcg_ (EXPR-FV mcw_)))
(notation! 'CTX-FV 'kind 'functoid 'arity 1 'english "the free names of the context $1")

;;; -----------------------------------------------------------------------
;;; 4. The core relations.  (mc--ex VARS BODY) is the unguarded existential chain.

(define (mc--ex vars body)
  (if (null? vars) body `(FORSOME ,(car vars) ,(mc--ex (cdr vars) body))))
(define (mc--and . fs)
  (if (null? (cdr fs)) (car fs) `(AND ,(car fs) ,(apply mc--and (cdr fs)))))
(define mc--core-names '())
(define (mc--cr! name note body)
  (def-predicate name '(mct_ mchs_ mcc_) body)
  (notation! name 'kind 'predicate 'arity 3 'english note)
  (set! mc--core-names (append mc--core-names (list name))))

;;; 4.1 LOGIC (21 named in the note, which counts 22).
(mc--cr! 'CR-AND-INTRO "the core and-intro relates $2 to $3"
  (mc--ex '(mcg_ mca_ mcb_) (mc--and '(= mcc_ (LIST mcg_ (ENC-AND mca_ mcb_)))
                                     '(= mchs_ (LIST (LIST mcg_ mca_) (LIST mcg_ mcb_))))))
(mc--cr! 'CR-AND-ELIM "the core and-elim relates $2 to $3"
  (mc--ex '(mcg_ mcf_ mca_ mcb_) (mc--and '(= mcc_ (LIST mcg_ mcf_)) '(IN (ENC-AND mca_ mcb_) mcg_)
                                          '(= mchs_ (LIST (LIST (CTX-ADD (CTX-ADD mcg_ mca_) mcb_) mcf_))))))
(mc--cr! 'CR-OR-INTRO-LEFT "the core or-intro-left relates $2 to $3"
  (mc--ex '(mcg_ mca_ mcb_) (mc--and '(= mcc_ (LIST mcg_ (ENC-OR mca_ mcb_)))
                                     '(= mchs_ (LIST (LIST mcg_ mca_))))))
(mc--cr! 'CR-OR-INTRO-RIGHT "the core or-intro-right relates $2 to $3"
  (mc--ex '(mcg_ mca_ mcb_) (mc--and '(= mcc_ (LIST mcg_ (ENC-OR mca_ mcb_)))
                                     '(= mchs_ (LIST (LIST mcg_ mcb_))))))
(mc--cr! 'CR-OR-ELIM "the core or-elim relates $2 to $3"
  (mc--ex '(mcg_ mcf_ mca_ mcb_) (mc--and '(= mcc_ (LIST mcg_ mcf_)) '(IN (ENC-OR mca_ mcb_) mcg_)
                                          '(= mchs_ (LIST (LIST (CTX-ADD mcg_ mca_) mcf_) (LIST (CTX-ADD mcg_ mcb_) mcf_))))))
(mc--cr! 'CR-IMPLIES-INTRO "the core implies-intro relates $2 to $3"
  (mc--ex '(mcg_ mca_ mcb_) (mc--and '(= mcc_ (LIST mcg_ (ENC-IMP mca_ mcb_)))
                                     '(= mchs_ (LIST (LIST (CTX-ADD mcg_ mca_) mcb_))))))
(mc--cr! 'CR-BACKCHAIN "the core backchain relates $2 to $3"
  (mc--ex '(mcg_ mcf_ mca_) (mc--and '(= mcc_ (LIST mcg_ mcf_)) '(IN (ENC-IMP mca_ mcf_) mcg_)
                                     '(= mchs_ (LIST (LIST mcg_ mca_))))))
(mc--cr! 'CR-NOT-INTRO "the core not-intro relates $2 to $3"
  (mc--ex '(mcg_ mca_) (mc--and '(= mcc_ (LIST mcg_ (ENC-NOT mca_)))
                                '(= mchs_ (LIST (LIST (CTX-ADD mcg_ mca_) ENC-FALSITY))))))
(mc--cr! 'CR-NOT-ELIM "the core not-elim relates $2 to $3"
  (mc--ex '(mcg_ mcf_ mca_) (mc--and '(= mcc_ (LIST mcg_ mcf_)) '(IN (ENC-NOT mca_) mcg_) '(IN mca_ mcg_)
                                     '(= mchs_ (LIST)))))
(mc--cr! 'CR-IFF-INTRO "the core iff-intro relates $2 to $3"
  (mc--ex '(mcg_ mca_ mcb_) (mc--and '(= mcc_ (LIST mcg_ (ENC-IFF mca_ mcb_)))
                                     '(= mchs_ (LIST (LIST (CTX-ADD mcg_ mca_) mcb_) (LIST (CTX-ADD mcg_ mcb_) mca_))))))
(mc--cr! 'CR-IFF-ELIM "the core iff-elim relates $2 to $3"
  (mc--ex '(mcg_ mcf_ mca_ mcb_) (mc--and '(= mcc_ (LIST mcg_ mcf_)) '(IN (ENC-IFF mca_ mcb_) mcg_)
             '(= mchs_ (LIST (LIST (CTX-ADD (CTX-ADD mcg_ (ENC-IMP mca_ mcb_)) (ENC-IMP mcb_ mca_)) mcf_))))))
;; forall-intro: the eigenvariable condition by FV: the name y is free neither in Gamma nor in the body.
(mc--cr! 'CR-FORALL-INTRO "the core forall-intro relates $2 to $3"
  (mc--ex '(mcg_ mcb_ mcy_) (mc--and '(= mcc_ (LIST mcg_ (ENC-ALL mcb_))) '(IN mcy_ NN)
             '(NOT (IN mcy_ (UNION (CTX-FV mcg_) (EXPR-FV mcb_))))
             '(= mchs_ (LIST (LIST mcg_ (EXPR-OPEN mcb_ 0 (EFVAR mcy_))))))))
;; forall-elim: in the core the definedness side sequent  Gamma |- t = t  is ALWAYS a premise (4.7).
(mc--cr! 'CR-FORALL-ELIM "the core forall-elim relates $2 to $3"
  (mc--ex '(mcg_ mcf_ mcb_ mctm_) (mc--and '(= mcc_ (LIST mcg_ mcf_)) '(IN (ENC-ALL mcb_) mcg_) '(IN mctm_ CLT)
             '(= mchs_ (LIST (LIST (CTX-ADD mcg_ (EXPR-OPEN mcb_ 0 mctm_)) mcf_) (LIST mcg_ (ENC-EQ mctm_ mctm_)))))))
;; forsome-intro.  DEPARTS from the kernel (and from the note, which names no side condition): the
;; witness must DENOTE, so the core carries the same side sequent as forall-elim.  The kernel's
;; forsome-intro (`ew') has none, and with an undefined witness it proves FALSITY modulo 0
;; (scratchpad/meta2/exprobe.scm, 2026-10-08).
(mc--cr! 'CR-FORSOME-INTRO "the core forsome-intro relates $2 to $3"
  (mc--ex '(mcg_ mcb_ mctm_) (mc--and '(= mcc_ (LIST mcg_ (ENC-EX mcb_))) '(IN mctm_ CLT)
             '(= mchs_ (LIST (LIST mcg_ (EXPR-OPEN mcb_ 0 mctm_)) (LIST mcg_ (ENC-EQ mctm_ mctm_)))))))
(mc--cr! 'CR-FORSOME-ELIM "the core forsome-elim relates $2 to $3"
  (mc--ex '(mcg_ mcf_ mcb_ mcy_) (mc--and '(= mcc_ (LIST mcg_ mcf_)) '(IN (ENC-EX mcb_) mcg_) '(IN mcy_ NN)
             '(NOT (IN mcy_ (UNION (CTX-FV mcg_) (EXPR-FV mcf_))))
             '(= mchs_ (LIST (LIST (CTX-ADD mcg_ (EXPR-OPEN mcb_ 0 (EFVAR mcy_))) mcf_))))))
(mc--cr! 'CR-ASSUMPTION "the core assumption relates $2 to $3"
  (mc--ex '(mcg_ mca_) (mc--and '(= mcc_ (LIST mcg_ mca_)) '(IN mca_ mcg_) '(= mchs_ (LIST)))))
;; theorem-assumption: the goal form (any member of T); the kernel's context form is a cut away.
(mc--cr! 'CR-THEOREM-ASSUMPTION "the core theorem-assumption relates $2 to $3"
  (mc--ex '(mcg_ mca_) (mc--and '(= mcc_ (LIST mcg_ mca_)) '(IN mca_ mct_) '(= mchs_ (LIST)))))
(mc--cr! 'CR-CUT "the core cut relates $2 to $3"
  (mc--ex '(mcg_ mcf_ mca_) (mc--and '(= mcc_ (LIST mcg_ mcf_))
                                     '(= mchs_ (LIST (LIST mcg_ mca_) (LIST (CTX-ADD mcg_ mca_) mcf_))))))
(mc--cr! 'CR-WEAKENING "the core weakening relates $2 to $3"
  (mc--ex '(mcg_ mcf_ mcd_) (mc--and '(= mcc_ (LIST mcg_ mcf_)) '(SUBSET mcd_ mcg_)
                                     '(= mchs_ (LIST (LIST mcd_ mcf_))))))
(mc--cr! 'CR-CONTRADICTION "the core proof-by-contradiction relates $2 to $3"
  (mc--ex '(mcg_ mcf_) (mc--and '(= mcc_ (LIST mcg_ mcf_))
                                '(= mchs_ (LIST (LIST (CTX-ADD mcg_ (ENC-NOT mcf_)) ENC-FALSITY))))))
(mc--cr! 'CR-TRUTH-INTRO "the core truth-intro relates $2 to $3"
  (mc--ex '(mcg_) (mc--and '(= mcc_ (LIST mcg_ ENC-TRUTH)) '(= mchs_ (LIST)))))

;;; 4.2 EQUALITY.
;; eq-subst: "some occurrences of s replaced by t" is P[z := s] against P[z := t] for a name z;
;; the context equation is s = t or s == t, one orientation (the others are admissible).
(mc--cr! 'CR-EQ-SUBST "the core eq-subst relates $2 to $3"
  (mc--ex '(mcg_ mcp_ mcz_ mcs_ mctm_)
    (mc--and '(= mcc_ (LIST mcg_ (EXPR-SUBST mcp_ mcz_ mcs_))) '(IN mcz_ NN) '(IN mcp_ EXPR-SET)
             '(OR (IN (ENC-EQ mcs_ mctm_) mcg_) (IN (ENC-QEQ mcs_ mctm_) mcg_))
             '(= mchs_ (LIST (LIST mcg_ (EXPR-SUBST mcp_ mcz_ mctm_)))))))
;; eq-subst, THE OTHER ORIENTATION (the user's decision, 2026-10-13: the core's eq-subst is two-way).
;; THE CLAIM: the same rewriting step as CR-EQ-SUBST, licensed by the context equation read the other
;; way round, t = s or t == s.  The kernel's pi-eq-subst! (primitive-inferences.scm 604-622) accepts
;; any of the four forms (= s t), (= t s), (== s t), (== t s) for the step that replaces s by t, so the
;; one-way relation above under-describes the kernel.  It is a second relation rather than two more
;; disjuncts of the first so that no proof written against CR-EQ-SUBST changes; together the two are
;; the two-way rule.  With it, the strictness of = on the RIGHT is derived (meta-def-laws.scm,
;; adm-def-strict-eq-r) and leaves the table of schemas.  (Not named CR-EQ-SUBST-REV: def-predicate mints
;; cr-eq-subst-rev, the reversed companion of CR-EQ-SUBST's defining IFF, and the two would collide.)
(mc--cr! 'CR-EQ-SUBST-SYM "the core eq-subst (other orientation) relates $2 to $3"
  (mc--ex '(mcg_ mcp_ mcz_ mcs_ mctm_)
    (mc--and '(= mcc_ (LIST mcg_ (EXPR-SUBST mcp_ mcz_ mcs_))) '(IN mcz_ NN) '(IN mcp_ EXPR-SET)
             '(OR (IN (ENC-EQ mctm_ mcs_) mcg_) (IN (ENC-QEQ mctm_ mcs_) mcg_))
             '(= mchs_ (LIST (LIST mcg_ (EXPR-SUBST mcp_ mcz_ mctm_)))))))
;; reflexivity fires only on a free variable or an atomic constant (4.7).
(mc--cr! 'CR-REFLEXIVITY "the core reflexivity relates $2 to $3"
  (mc--ex '(mcg_ mctm_ mcn_)
    (mc--and '(= mcc_ (LIST mcg_ (ENC-EQ mctm_ mctm_))) '(IN mcn_ NN)
             '(OR (= mctm_ (EFVAR mcn_)) (= mctm_ (ECONST mcn_))) '(= mchs_ (LIST)))))
(mc--cr! 'CR-QUASI-REFLEXIVITY "the core quasi-reflexivity relates $2 to $3"
  (mc--ex '(mcg_ mctm_) (mc--and '(= mcc_ (LIST mcg_ (ENC-QEQ mctm_ mctm_))) '(= mchs_ (LIST)))))

;;; 4.6 STRUCTURAL MEMBERSHIP AND TUPLE SCHEMAS, each a goal with no premise unless marked.
;; K1FIX (2026-11-19, the user's decision): ONE PREMISE PER ENTRY, [g, S_i = S_i].  UNION is strict in every
;; entry (STRICT-HEAD 11): with S_2 non-denoting and x in S_1, the right side held and the left did not, and
;; the core derived FALSITY over T = {} (K1ARG K1-2).  The premises in the pattern of CR-DEF-TOTAL.
(mc--cr! 'CR-UNION-MEM "the core union-mem relates $2 to $3"
  (mc--ex '(mcg_ mcx_ mcl_)
    (mc--and '(= mcc_ (LIST mcg_ (ENC-IFF (ENC-IN mcx_ (ENC-UNION mcl_)) (ENC-ORL mcx_ mcl_ (LENGTH mcl_)))))
             '(= (LENGTH mchs_) (LENGTH mcl_))
             '(FORALL mci_ (IMPLIES (IN mci_ NN) (IMPLIES (<= 1 mci_) (IMPLIES (<= mci_ (LENGTH mcl_))
                (= (NTH mci_ mchs_) (LIST mcg_ (ENC-EQ (NTH mci_ mcl_) (NTH mci_ mcl_)))))))))))
;; DEPARTS: n >= 1.  For n = 0 the right side is TRUTH and x a proper class would satisfy it.
(mc--cr! 'CR-INTERSECTION-MEM "the core intersection-mem relates $2 to $3"
  (mc--ex '(mcg_ mcx_ mcl_)
    (mc--and '(= mcc_ (LIST mcg_ (ENC-IFF (ENC-IN mcx_ (ENC-INTER mcl_)) (ENC-ANDL mcx_ mcl_ (LENGTH mcl_)))))
             '(<= 1 (LENGTH mcl_)) '(= mchs_ (LIST)))))
;; DEPARTS: stated through NTH and LENGTH of x, not as the note's chain of n existentials (which in
;; the locally nameless encoding needs a list of n indices built by recursion); n >= 1.
(mc--cr! 'CR-CARTESIAN-MEM "the core cartesian-mem relates $2 to $3"
  (mc--ex '(mcg_ mcx_ mcl_)
    (mc--and '(= mcc_ (LIST mcg_ (ENC-IFF (ENC-IN mcx_ (ENC-CART mcl_))
                                          (ENC-AND (ENC-IN mcx_ (ENC-TUPLES ENC-SETC))
                                                   (ENC-AND (ENC-EQ (ENC-LENGTH mcx_) (ENC-NUM (LENGTH mcl_)))
                                                            (ENC-CARTL mcx_ mcl_ (LENGTH mcl_)))))))
             '(<= 1 (LENGTH mcl_)) '(= mchs_ (LIST)))))
;; K1FIX (2026-11-19, the user's decision): the PREMISE [g, A = A].  TUPLES is strict (STRICT-HEAD 14): at
;; n = 0 the right side is TRUTH, and for a non-denoting A the core derived FALSITY over T = {} (K1ARG K1-1).
(mc--cr! 'CR-TUPLES-MEM "the core tuples-mem relates $2 to $3"
  (mc--ex '(mcg_ mcl_ mca_)
    (mc--and '(= mcc_ (LIST mcg_ (ENC-IFF (ENC-IN (ENC-LIST mcl_) (ENC-TUPLES mca_)) (ENC-ANDE mcl_ mca_ (LENGTH mcl_)))))
             '(= mchs_ (LIST (LIST mcg_ (ENC-EQ mca_ mca_)))))))
;; DEPARTS: the list must DENOTE (a premise), by the list doctrine of 2026-10-01: [0, SET] denotes
;; nothing, so NTH(1, [0, SET]) == 0 is false.  The kernel's nth-reduce is unguarded.
(mc--cr! 'CR-NTH-EQ "the core nth-eq relates $2 to $3"
  (mc--ex '(mcg_ mcl_ mck_)
    (mc--and '(= mcc_ (LIST mcg_ (ENC-QEQ (ENC-NTH (ENC-NUM mck_) (ENC-LIST mcl_)) (NTH mck_ mcl_))))
             '(IN mck_ NN) '(<= 1 mck_) '(<= mck_ (LENGTH mcl_))
             '(= mchs_ (LIST (LIST mcg_ (ENC-EQ (ENC-LIST mcl_) (ENC-LIST mcl_))))))))
(mc--cr! 'CR-LENGTH-EQ "the core length-eq relates $2 to $3"
  (mc--ex '(mcg_ mcl_)
    (mc--and '(= mcc_ (LIST mcg_ (ENC-QEQ (ENC-LENGTH (ENC-LIST mcl_)) (ENC-NUM (LENGTH mcl_)))))
             '(= mchs_ (LIST (LIST mcg_ (ENC-EQ (ENC-LIST mcl_) (ENC-LIST mcl_))))))))
;; DEPARTS: both lists must denote (premises), for the same reason: [SET] = [SET] is false while
;; SET = SET is true.  The kernel's tuple-equality-decompose is unguarded.
(mc--cr! 'CR-TUPLE-EQ "the core tuple-eq relates $2 to $3"
  (mc--ex '(mcg_ mcl_ mca_)
    (mc--and '(= mcc_ (LIST mcg_ (ENC-IFF (ENC-EQ (ENC-LIST mcl_) (ENC-LIST mca_)) (ENC-EQL mcl_ mca_ (LENGTH mcl_)))))
             '(= (LENGTH mcl_) (LENGTH mca_))
             '(= mchs_ (LIST (LIST mcg_ (ENC-EQ (ENC-LIST mcl_) (ENC-LIST mcl_)))
                             (LIST mcg_ (ENC-EQ (ENC-LIST mca_) (ENC-LIST mca_))))))))

;;; 4.3 CONDITIONAL TERMS.  DEPARTS from the kernel: the main branch gains the QUASI-equation
;;; IF(p, a, b) == a.  The kernel's if-true gains the STRICT (= (IF p a b) a), which asserts that a
;;; denotes, and proves FALSITY modulo 0 with a = IOTA x. (x in NN and FALSITY)
;;; (scratchpad/meta2/ifprobe-falsity.scm, 2026-10-08).
;; VIAGAP (2026-10-29): the branches a, b are closed terms (IN CLT) in both IF rules, as the
;; instantiation term of CR-FORALL-ELIM is.  They are entries of ENC-IF inside a sentence of a
;; hypothesis' context, so well-formed hypotheses already make them closed terms; the conjunct
;; bounds them for the predicativity relation, which does not read CTX-ADD (a UNION) for list
;; components.
(mc--cr! 'CR-IF-TRUE "the core if-true relates $2 to $3"
  (mc--ex '(mcg_ mcf_ mcp_ mca_ mcb_)
    (mc--and '(= mcc_ (LIST mcg_ mcf_))
             '(= mchs_ (LIST (LIST mcg_ mcp_)
                             (LIST (CTX-ADD mcg_ (ENC-QEQ (ENC-IF mcp_ mca_ mcb_) mca_)) mcf_)))
             '(IN mca_ CLT) '(IN mcb_ CLT))))
(mc--cr! 'CR-IF-FALSE "the core if-false relates $2 to $3"
  (mc--ex '(mcg_ mcf_ mcp_ mca_ mcb_)
    (mc--and '(= mcc_ (LIST mcg_ mcf_))
             '(= mchs_ (LIST (LIST mcg_ (ENC-NOT mcp_))
                             (LIST (CTX-ADD mcg_ (ENC-QEQ (ENC-IF mcp_ mca_ mcb_) mcb_)) mcf_)))
             '(IN mca_ CLT) '(IN mcb_ CLT))))

;; THE FUNCTOID TABLE FUN-DEF (its claim and its one illustrative row are described at 4.10 below).  Defined
;; here, ahead of 4.10 (agent METACORE, 2026-10-29), because the predicativity walk of 4.3a reads it.
(def-predicate 'FUN-DEF '(mcfh_ mcfn_ mcfb_)
  '(AND (= mcfh_ 32) (AND (= mcfn_ 2) (= mcfb_ (ENC-SEP (EBVAR 0) (ENC-IN (EBVAR 0) (EBVAR 2)))))))
(notation! 'FUN-DEF 'kind 'predicate 'arity 3 'english "the functoid code $1 has arity $2 and body $3")

;;; -----------------------------------------------------------------------
;;; 4.3a NBG PREDICATIVITY (agent METACORE, 2026-10-29; item 2 of the user's approval of that day).
;;; Since NBGSEP (the user's decisions (i) of 2026-10-15 and (ii) of 2026-10-24) the kernel admits a
;;; COMP, a SEP, a BIG-UNION and a VNB-LAMBDA only with a PREDICATIVE condition or body.  Until this
;;; section the encoded schemas of 4.4 and 4.7 (CR-SEP-SETHOOD, CR-SEP-MEM, CR-COMP-MEM,
;;; CR-BIG-UNION-SETHOOD, CR-BIG-UNION-MEM, CR-LAMBDA-TYPE, CR-LAMBDA-BETA-EQ, CR-DEF-BINDER, CR-DEF-COMP)
;;; carried no such condition, so that the encoded core had the comprehension of Morse-Kelley.  Each of
;;; them now carries the premise NBG-OK(p) on the condition or body p.
;;; THE RELATION.  NBG-OK(p): every quantifier node of p, at any depth, is CONFINED to sets.  It is the
;;; relation that `pi--comp-unconfined-binder' (primitive-inferences.scm, the builder) and
;;; `rcs--quantifier-nodes' / `rcs--quantifier-confined?' (rule-checkers-schema.scm, the checker) decide,
;;; each stated there independently:
;;;   FORALL v B   is confined when, reading B down its implicational spine (through universals and
;;;                through the consequents of IMPLIES), some antecedent met has (IN v C) among its
;;;                conjuncts;
;;;   FORSOME v B  is confined when, reading B down its conjunctive spine (through existentials and
;;;                through both sides of AND), some node met is (IN v C);
;;;   IOTA v B     is confined when (IN v C) is a conjunct of B;
;;;   SEP, BIG-UNION, VNB-LAMBDA, COMP, IF: no condition on the node itself; their parts are walked.
;;; In the locally nameless encoding the variable of a node is the index 0 of its body, and the index d
;;; under d further binders of the spine; the kernel's "a universal that does not rebind v" is every
;;; universal of the spine, and its guard (IN v C) is ENC-IN(EBVAR(d), C) at the depth d where it is
;;; met.  The spines are least sets of pairs [e, d] (ALL-SPINE, EX-SPINE), the conjuncts of a formula
;;; the least set CONJ-REACH.
;;; THE WALK.  NBG-WALK(p) is the least set of expressions holding p and closed under NBG-STEP: an entry
;;; of an application's argument list; an entry of a binder's outside list; a binder's body; and two
;;; DEFINED-HEAD clauses:
;;;   (d1) the body b of the row (h, |l|, b) of the functoid table FUN-DEF (4.10), at an application
;;;        EAPP(h, l).  The kernel's walk reads an anonymous record's bindings and body (a record is
;;;        lambda-lifted into a row, 4.10); the clause reads every row, the def-functoids' included.
;;;   (d2) the body b of the row (k, |l|, b) of the predicate table PRED-DEF below, at a predicate atom
;;;        EAPP(10, l) whose first entry is ECONST(k).
;;; The kernel relation of a320cb6f reads through neither a def-functoid head nor a def-predicate head
;;; (agent VIAGAP is extending it to do so).  The encoded core cannot do without (d1): with
;;; F(x) := IF(phi(x), 0, 1), phi impredicative, the condition F(x) = 0 has no quantifier node of its
;;; own, CR-SEP-MEM would read the members of SEP x A. F(x) = 0, and CR-FUNCTOID-BETA-EQ would unfold F:
;;; the separation of Morse-Kelley again.  Clause (d2) is the same for a defined predicate, whose
;;; definition is in the encoding a member of T: the table PRED-DEF holds NO row here, and its rows are
;;; the K3 translator's (one per def-predicate and structure predicate whose code is in PRED-CODE, the
;;; body the defining IFF's right side over the parameters as indices).  THE OBLIGATION ON T that
;;; follows: a member of T that defines a predicate whose code has no PRED-DEF row must have a
;;; predicative body, or the core over T is not predicative.
;;; A row's body is walked as it stands, its parameters dangling indices: the confinement of a node is
;;; decided at the node, and the arguments of the application are walked as entries of its list.
;;; THE GUARDS.  Every quantifier of the definitions below is confined by a membership (in EXPR-SET, NN,
;;; SET, POWER(..) or CARTESIAN(EXPR-SET, NN)), so that the relation is itself predicative when it is
;;; read through its own defined heads.

;; The predicate table: NO ROW (the translator's; see (d2) above).
(def-predicate 'PRED-DEF '(mcdk_ mcdn_ mcdb_)
  '(AND (IN mcdk_ NN) (AND (IN mcdn_ NN) (AND (IN mcdb_ EXPR-SET) (= 0 1)))))
(notation! 'PRED-DEF 'kind 'predicate 'arity 3
           'english "the predicate code $1 at an atom of list length $2 has the definition body $3")

;; One step of the walk, from e to f.
(def-predicate 'NBG-STEP '(mnbe_ mnbf_)
  '(OR (FORSOME mnb1h_ (FORSOME mnb1l_ (FORSOME mnb1i_
         (AND (IN mnb1h_ NN) (AND (IN mnb1l_ SET) (AND (IN mnb1i_ NN)
              (AND (= mnbe_ (EAPP mnb1h_ mnb1l_))
                   (AND (<= 1 mnb1i_) (AND (<= mnb1i_ (LENGTH mnb1l_)) (= mnbf_ (NTH mnb1i_ mnb1l_)))))))))))
   (OR (FORSOME mnb2h_ (FORSOME mnb2n_ (FORSOME mnb2a_ (FORSOME mnb2b_ (FORSOME mnb2i_
         (AND (IN mnb2h_ NN) (AND (IN mnb2n_ NN) (AND (IN mnb2a_ SET) (AND (IN mnb2b_ EXPR-SET) (AND (IN mnb2i_ NN)
              (AND (= mnbe_ (EBIND mnb2h_ mnb2n_ mnb2a_ mnb2b_))
                   (AND (<= 1 mnb2i_) (AND (<= mnb2i_ (LENGTH mnb2a_)) (= mnbf_ (NTH mnb2i_ mnb2a_)))))))))))))))
   (OR (FORSOME mnb3h_ (FORSOME mnb3n_ (FORSOME mnb3a_
         (AND (IN mnb3h_ NN) (AND (IN mnb3n_ NN) (AND (IN mnb3a_ SET) (= mnbe_ (EBIND mnb3h_ mnb3n_ mnb3a_ mnbf_))))))))
   (OR (FORSOME mnb4h_ (FORSOME mnb4l_
         (AND (IN mnb4h_ NN) (AND (IN mnb4l_ SET)
              (AND (= mnbe_ (EAPP mnb4h_ mnb4l_)) (FUN-DEF mnb4h_ (LENGTH mnb4l_) mnbf_))))))
       (FORSOME mnb5l_ (FORSOME mnb5k_
         (AND (IN mnb5l_ SET) (AND (IN mnb5k_ NN)
              (AND (= mnbe_ (EAPP 10 mnb5l_))
                   (AND (= (NTH 1 mnb5l_) (ECONST mnb5k_)) (PRED-DEF mnb5k_ (LENGTH mnb5l_) mnbf_))))))))))))
(notation! 'NBG-STEP 'kind 'predicate 'arity 2 'english "$2 is one step of the predicativity walk below $1")
(def-predicate 'NBG-CLOSED '(mnbw_)
  '(FORALL mnbce_ (IMPLIES (IN mnbce_ mnbw_)
     (FORALL mnbcf_ (IMPLIES (IN mnbcf_ EXPR-SET) (IMPLIES (NBG-STEP mnbce_ mnbcf_) (IN mnbcf_ mnbw_)))))))
(notation! 'NBG-CLOSED 'kind 'predicate 'arity 1 'english "$1 is closed under the steps of the predicativity walk")
(def-functoid 'NBG-WALK '(mnbp_)
  '(SEP mnbz_ EXPR-SET (FORALL mnbv_ (IMPLIES (IN mnbv_ (POWER EXPR-SET))
      (IMPLIES (IN mnbp_ mnbv_) (IMPLIES (NBG-CLOSED mnbv_) (IN mnbz_ mnbv_)))))))
(notation! 'NBG-WALK 'kind 'functoid 'arity 1 'english "the expressions the predicativity walk reaches from $1")

;; The conjuncts of a formula (x itself included).
(def-predicate 'CONJ-STEP '(mnbx_ mnby_)
  '(FORSOME mnbcp_ (FORSOME mnbcq_
     (AND (IN mnbcp_ EXPR-SET) (AND (IN mnbcq_ EXPR-SET)
          (AND (= mnbx_ (ENC-AND mnbcp_ mnbcq_)) (OR (= mnby_ mnbcp_) (= mnby_ mnbcq_))))))))
(notation! 'CONJ-STEP 'kind 'predicate 'arity 2 'english "$2 is a side of the conjunction $1")
(def-predicate 'CONJ-CLOSED '(mnbw_)
  '(FORALL mnbce_ (IMPLIES (IN mnbce_ mnbw_)
     (FORALL mnbcf_ (IMPLIES (IN mnbcf_ EXPR-SET) (IMPLIES (CONJ-STEP mnbce_ mnbcf_) (IN mnbcf_ mnbw_)))))))
(notation! 'CONJ-CLOSED 'kind 'predicate 'arity 1 'english "$1 is closed under the sides of conjunctions")
(def-functoid 'CONJ-REACH '(mnbx_)
  '(SEP mnbz_ EXPR-SET (FORALL mnbv_ (IMPLIES (IN mnbv_ (POWER EXPR-SET))
      (IMPLIES (IN mnbx_ mnbv_) (IMPLIES (CONJ-CLOSED mnbv_) (IN mnbz_ mnbv_)))))))
(notation! 'CONJ-REACH 'kind 'functoid 'arity 1 'english "the conjuncts of $1")

;; The implicational spine of a universal's body: pairs [e, d], d the number of universals passed.
(def-predicate 'ALL-SPINE-STEP '(mnbu_ mnbt_)
  '(OR (FORSOME mnbsc_ (FORSOME mnbsd_
         (AND (IN mnbsc_ EXPR-SET) (AND (IN mnbsd_ NN)
              (AND (= mnbu_ (LIST (ENC-ALL mnbsc_) mnbsd_)) (= mnbt_ (LIST mnbsc_ (+ mnbsd_ 1))))))))
       (FORSOME mnbsx_ (FORSOME mnbsy_ (FORSOME mnbse_
         (AND (IN mnbsx_ EXPR-SET) (AND (IN mnbsy_ EXPR-SET) (AND (IN mnbse_ NN)
              (AND (= mnbu_ (LIST (ENC-IMP mnbsx_ mnbsy_) mnbse_)) (= mnbt_ (LIST mnbsy_ mnbse_)))))))))))
(notation! 'ALL-SPINE-STEP 'kind 'predicate 'arity 2 'english "$2 is one step down the implicational spine from $1")
(def-predicate 'ALL-SPINE-CLOSED '(mnbw_)
  '(FORALL mnbce_ (IMPLIES (IN mnbce_ mnbw_)
     (FORALL mnbcf_ (IMPLIES (IN mnbcf_ (CARTESIAN EXPR-SET NN)) (IMPLIES (ALL-SPINE-STEP mnbce_ mnbcf_) (IN mnbcf_ mnbw_)))))))
(notation! 'ALL-SPINE-CLOSED 'kind 'predicate 'arity 1 'english "$1 is closed under steps down implicational spines")
(def-functoid 'ALL-SPINE '(mnbb_)
  '(SEP mnbz_ (CARTESIAN EXPR-SET NN) (FORALL mnbv_ (IMPLIES (IN mnbv_ (POWER (CARTESIAN EXPR-SET NN)))
      (IMPLIES (IN (LIST mnbb_ 0) mnbv_) (IMPLIES (ALL-SPINE-CLOSED mnbv_) (IN mnbz_ mnbv_)))))))
(notation! 'ALL-SPINE 'kind 'functoid 'arity 1 'english "the implicational spine of the body $1, with depths")

;; The conjunctive spine of an existential's body.
(def-predicate 'EX-SPINE-STEP '(mnbu_ mnbt_)
  '(OR (FORSOME mnbsc_ (FORSOME mnbsd_
         (AND (IN mnbsc_ EXPR-SET) (AND (IN mnbsd_ NN)
              (AND (= mnbu_ (LIST (ENC-EX mnbsc_) mnbsd_)) (= mnbt_ (LIST mnbsc_ (+ mnbsd_ 1))))))))
       (FORSOME mnbsx_ (FORSOME mnbsy_ (FORSOME mnbse_
         (AND (IN mnbsx_ EXPR-SET) (AND (IN mnbsy_ EXPR-SET) (AND (IN mnbse_ NN)
              (AND (= mnbu_ (LIST (ENC-AND mnbsx_ mnbsy_) mnbse_))
                   (OR (= mnbt_ (LIST mnbsx_ mnbse_)) (= mnbt_ (LIST mnbsy_ mnbse_))))))))))))
(notation! 'EX-SPINE-STEP 'kind 'predicate 'arity 2 'english "$2 is one step down the conjunctive spine from $1")
(def-predicate 'EX-SPINE-CLOSED '(mnbw_)
  '(FORALL mnbce_ (IMPLIES (IN mnbce_ mnbw_)
     (FORALL mnbcf_ (IMPLIES (IN mnbcf_ (CARTESIAN EXPR-SET NN)) (IMPLIES (EX-SPINE-STEP mnbce_ mnbcf_) (IN mnbcf_ mnbw_)))))))
(notation! 'EX-SPINE-CLOSED 'kind 'predicate 'arity 1 'english "$1 is closed under steps down conjunctive spines")
(def-functoid 'EX-SPINE '(mnbb_)
  '(SEP mnbz_ (CARTESIAN EXPR-SET NN) (FORALL mnbv_ (IMPLIES (IN mnbv_ (POWER (CARTESIAN EXPR-SET NN)))
      (IMPLIES (IN (LIST mnbb_ 0) mnbv_) (IMPLIES (EX-SPINE-CLOSED mnbv_) (IN mnbz_ mnbv_)))))))
(notation! 'EX-SPINE 'kind 'functoid 'arity 1 'english "the conjunctive spine of the body $1, with depths")

;; The three confinements, of a node's BODY b (the node's variable is the index 0 of b).
(def-predicate 'ALL-CONFINED '(mnbb_)
  '(FORSOME mnbqx_ (FORSOME mnbqy_ (FORSOME mnbqd_ (FORSOME mnbqc_
     (AND (IN mnbqx_ EXPR-SET) (AND (IN mnbqy_ EXPR-SET) (AND (IN mnbqd_ NN) (AND (IN mnbqc_ EXPR-SET)
          (AND (IN (LIST (ENC-IMP mnbqx_ mnbqy_) mnbqd_) (ALL-SPINE mnbb_))
               (IN (ENC-IN (EBVAR mnbqd_) mnbqc_) (CONJ-REACH mnbqx_))))))))))))
(notation! 'ALL-CONFINED 'kind 'predicate 'arity 1 'english "the universal with body $1 is confined to sets")
(def-predicate 'EX-CONFINED '(mnbb_)
  '(FORSOME mnbqd_ (FORSOME mnbqc_
     (AND (IN mnbqd_ NN) (AND (IN mnbqc_ EXPR-SET)
          (IN (LIST (ENC-IN (EBVAR mnbqd_) mnbqc_) mnbqd_) (EX-SPINE mnbb_)))))))
(notation! 'EX-CONFINED 'kind 'predicate 'arity 1 'english "the existential with body $1 is confined to sets")
(def-predicate 'IOTA-CONFINED '(mnbb_)
  '(FORSOME mnbqc_ (AND (IN mnbqc_ EXPR-SET) (IN (ENC-IN (EBVAR 0) mnbqc_) (CONJ-REACH mnbb_)))))
(notation! 'IOTA-CONFINED 'kind 'predicate 'arity 1 'english "the description with body $1 is confined to sets")

;; A node is admissible when it is not an unconfined quantifier.
(def-predicate 'QNODE-OK '(mnbe_)
  '(FORALL mnbqb_ (IMPLIES (IN mnbqb_ EXPR-SET)
     (AND (IMPLIES (= mnbe_ (ENC-ALL mnbqb_)) (ALL-CONFINED mnbqb_))
          (AND (IMPLIES (= mnbe_ (ENC-EX mnbqb_)) (EX-CONFINED mnbqb_))
               (IMPLIES (= mnbe_ (ENC-IOTA mnbqb_)) (IOTA-CONFINED mnbqb_)))))))
(notation! 'QNODE-OK 'kind 'predicate 'arity 1 'english "the node $1 is not an unconfined quantifier")

;; THE RELATION.
(def-predicate 'NBG-OK '(mnbp_)
  '(FORALL mnboe_ (IMPLIES (IN mnboe_ (NBG-WALK mnbp_)) (QNODE-OK mnboe_))))
(notation! 'NBG-OK 'kind 'predicate 'arity 1 'english "$1 is predicative: every quantifier node in it is confined to sets")

;;; 4.4 SET FORMATION, DESCRIPTIONS, FUNCTIONS (9 of the note's 10: functoid-beta-eq had no
;;; encoding, the encoding having no functoid records -- META-2's finding; since 2026-10-21 it is 4.10,
;;; over the functoid table FUN-DEF).  Bodies use the index 0 for the
;;; bound variable; an outside argument is locally closed (it sits in a sentence), so it needs no
;;; shift under one more binder.
(mc--cr! 'CR-SEP-SETHOOD "the core sep-sethood relates $2 to $3"
  (mc--ex '(mcg_ mca_ mcp_)
    (mc--and '(= mcc_ (LIST mcg_ (ENC-IN (ENC-SEP mca_ mcp_) ENC-SETC)))
             '(NBG-OK mcp_)
             '(= mchs_ (LIST (LIST mcg_ (ENC-IN mca_ ENC-SETC)))))))
(mc--cr! 'CR-SEP-MEM "the core sep-mem relates $2 to $3"
  (mc--ex '(mcg_ mca_ mcp_ mctm_)
    (mc--and '(= mcc_ (LIST mcg_ (ENC-IFF (ENC-IN mctm_ (ENC-SEP mca_ mcp_))
                                          (ENC-AND (ENC-IN mctm_ mca_) (EXPR-OPEN mcp_ 0 mctm_)))))
             '(NBG-OK mcp_)
             '(= mchs_ (LIST)))))
(mc--cr! 'CR-COMP-MEM "the core comp-mem relates $2 to $3"
  (mc--ex '(mcg_ mcp_ mctm_)
    (mc--and '(= mcc_ (LIST mcg_ (ENC-IFF (ENC-IN mctm_ (ENC-COMP mcp_))
                                          (ENC-AND (ENC-IN mctm_ ENC-SETC) (EXPR-OPEN mcp_ 0 mctm_)))))
             '(NBG-OK mcp_)
             '(= mchs_ (LIST)))))
(mc--cr! 'CR-BIG-UNION-SETHOOD "the core big-union-sethood relates $2 to $3"
  (mc--ex '(mcg_ mca_ mcb_)
    (mc--and '(= mcc_ (LIST mcg_ (ENC-IN (ENC-BU mca_ mcb_) ENC-SETC)))
             '(NBG-OK mcb_)
             '(= mchs_ (LIST (LIST mcg_ (ENC-IN mca_ ENC-SETC))
                             (LIST mcg_ (ENC-ALL (ENC-IMP (ENC-IN (EBVAR 0) mca_) (ENC-IN mcb_ ENC-SETC)))))))))
(mc--cr! 'CR-BIG-UNION-MEM "the core big-union-mem relates $2 to $3"
  (mc--ex '(mcg_ mca_ mcb_ mcx_)
    (mc--and '(= mcc_ (LIST mcg_ (ENC-IFF (ENC-IN mcx_ (ENC-BU mca_ mcb_))
                                          (ENC-EX (ENC-AND (ENC-IN (EBVAR 0) mca_) (ENC-IN mcx_ mcb_))))))
             '(NBG-OK mcb_)
             '(= mchs_ (LIST)))))
;; iota-def: exists-unique x. p, written  EX(p AND ALL(p => BVAR 1 = BVAR 0)): under the inner
;; binder the index 0 of p is the inner variable, so p itself is p[x := y].
(mc--cr! 'CR-IOTA-DEF "the core iota-def relates $2 to $3"
  (mc--ex '(mcg_ mcf_ mcp_)
    (mc--and '(= mcc_ (LIST mcg_ mcf_))
             '(= mchs_ (LIST (LIST mcg_ (ENC-EX (ENC-AND mcp_ (ENC-ALL (ENC-IMP mcp_ (ENC-EQ (EBVAR 1) (EBVAR 0)))))))
                             (LIST (CTX-ADD mcg_ (EXPR-OPEN mcp_ 0 (ENC-IOTA mcp_))) mcf_))))))
;; iota-in-elim: the description denotes is a PREMISE sequent (the kernel reads it off two shapes
;; of context formula).
(mc--cr! 'CR-IOTA-IN-ELIM "the core iota-in-elim relates $2 to $3"
  (mc--ex '(mcg_ mcf_ mcp_)
    (mc--and '(= mcc_ (LIST mcg_ mcf_))
             '(= mchs_ (LIST (LIST mcg_ (ENC-EQ (ENC-IOTA mcp_) (ENC-IOTA mcp_)))
                             (LIST (CTX-ADD mcg_ (EXPR-OPEN mcp_ 0 (ENC-IOTA mcp_))) mcf_))))))
;; K1FIX (2026-11-19, the user's decision): the third premise [g, D = D].  FUN is strict (STRICT-HEAD 19) and
;; over an empty domain the typing premise holds for every D: FALSITY with a non-denoting D (K1FIX K1-4).
(mc--cr! 'CR-LAMBDA-TYPE "the core lambda-type relates $2 to $3"
  (mc--ex '(mcg_ mca_ mcb_ mcd_)
    (mc--and '(= mcc_ (LIST mcg_ (ENC-IN (ENC-LAM mca_ mcb_) (ENC-FUN mca_ mcd_))))
             '(NBG-OK mcb_)
             '(= mchs_ (LIST (LIST mcg_ (ENC-ALL (ENC-IMP (ENC-IN (EBVAR 0) mca_) (ENC-IN mcb_ mcd_))))
                             (LIST mcg_ (ENC-IN mca_ ENC-SETC))
                             (LIST mcg_ (ENC-EQ mcd_ mcd_)))))))
;; DEPARTS: a QUASI-equation.  The note's strict  lambda(u) = b[u]  asserts that b[u] denotes.
;; K1FIX (2026-11-19, the user's decision; K1ARG K1-3): the second premise, the value b[t] a SET, the kernel's
;; value test (lambda-beta owes (IN value SET)): a pair [x, b[x]] with b[x] a proper class does not denote.
(mc--cr! 'CR-LAMBDA-BETA-EQ "the core lambda-beta-eq relates $2 to $3"
  (mc--ex '(mcg_ mca_ mcb_ mctm_)
    (mc--and '(= mcc_ (LIST mcg_ (ENC-QEQ (ENC-APPLY (ENC-LAM mca_ mcb_) mctm_) (EXPR-OPEN mcb_ 0 mctm_))))
             '(NBG-OK mcb_)
             '(= mchs_ (LIST (LIST mcg_ (ENC-IN mctm_ mca_))
                             (LIST mcg_ (ENC-IN (EXPR-OPEN mcb_ 0 mctm_) ENC-SETC)))))))

;;; 4.7 DEFINEDNESS: THE SCHEMAS ADMITTED BY THE USER'S DECISIONS OF 2026-10-13 AND 2026-10-14.
;;; META-5 (structure-library/meta-def.scm, scratchpad/triage/META-5-REPORT.md section 2) transcribed the
;;; clauses of the kernel's certificate pi--defined? as rules DEF-X and showed that the core above derives
;;; no definedness of a compound term except through eq-subst: every route through T instantiates a
;;; universal AT the term and owes its definedness.  The rules below are therefore not derivable; they are
;;; ADMITTED, one at a time, each with the claim it makes.  Each is the relation DEF-X of meta-def.scm
;;; without the conjunct (IN c SEQ-SET), which CORE-CLOSED supplies; the bodies are written alike, so
;;; that DEF-X(T, hs, c) yields CR-DEF-X(T, hs, c) up to the names of the bound variables, and the
;;; admissibility of DEF-X is the closure law of CR-DEF-X (meta-def-laws.scm, section 4).
;;; Strictness of = is not among them: on the left it was derived by META-5 (adm-def-strict-eq-l), on the
;;; right it is derived with CR-EQ-SUBST-SYM (adm-def-strict-eq-r).
;;; ADMITTED LATER (the user's decision of 2026-10-14; agent META-7): DEF-STRICT-ARG and DEF-STRICT-DOM (an
;;; argument of a defined application of a strict constructor, the domain of a defined binder term, is
;;; defined; the second half of META-5's row 5), as (6) and (7) below, with STRICT-HEAD (moved here from
;;; meta-def.scm).
;;; ADMITTED LATER (the user's decision of 2026-10-17, "yes do the predicate case"; agent META-10):
;;; DEF-STRICT-PRED (META-5's row 6), the strictness of a predicate application, as (8) below, with the
;;; predicate codes PRED-CODE.
;;; ADMITTED LATER (the user's decision of 2026-10-15 / 10-16; agent IOTA-CR, 2026-10-20): the congruence
;;; rule for descriptions, IOTA-CR, as 4.8 below (a rule of 4.4 by subject, placed last for the order of
;;; CORE-RULE's disjuncts).
;;; ADMITTED LATER (the user's decision of 2026-10-21; agent META-FUN): the congruence rule for the term
;;; binders over a domain, TBIND-CR (SEP, BIG-UNION, VNB-LAMBDA), as 4.9 below, after 4.8; and the
;;; functoid table FUN-DEF with the rule functoid-beta-eq (the note's 4.4 row), as 4.10 below, after 4.9.
;;; EXTENDED and ADMITTED LATER (the user's decision of 2026-11-10; agent W2B): TBIND-CR extended to COMP (head
;;; 23), 4.9; and tuple eta, TUPLE-ETA, as 4.11 below, after 4.10 (the core-schema route for cartesian-decompose).

;; The TOTAL class constructors (*total-term-heads*, primitive-inferences.scm): 11 UNION, 12
;; INTERSECTION, 13 CARTESIAN, 14 TUPLES, 19 FUN, 30 succ, 31 succ_ORD.  (Moved here from meta-def.scm,
;; where META-5 defined it, so that CR-DEF-TOTAL can name it.)
;; K2R5 (2026-11-23, approved 11-23 ~04:40Z): and the twelve fixed heads 33-44 of section 1, COMPLEMENT-IN,
;; POWER (one argument), IMAGE, ORD-SEGMENT, INJECTION, BIJECTION, MATRIX, MAKE-SET, PARTIAL-FUN, DOM, RES,
;; SQN: at its axiom arity each denotes at denoting arguments, by class comprehension over a predicative
;; condition of the arguments (~/prover-w2/THREAD-REPORT.md, the reading check of the twelve heads).  The new
;; disjunct is the LAST, so that no earlier disjunct moves.
(def-predicate 'TOTAL-HEAD '(mchd_)
  '(OR (AND (<= 11 mchd_) (<= mchd_ 14)) (OR (= mchd_ 19) (OR (AND (<= 30 mchd_) (<= mchd_ 31))
                                                                 (AND (<= 33 mchd_) (<= mchd_ 44))))))
(notation! 'TOTAL-HEAD 'kind 'predicate 'arity 1 'english "the head $1 is a total class constructor")

;; THE ARITIES (K2R5, 2026-11-23; the user's approval of the arity fix).  HEAD-AR(h, n): the head h applied to
;; n arguments is an application its axioms are about.  The table of section 1: 7 IN and 8 = at 2; 11 UNION and
;; 12 INTERSECTION at n >= 2 (make-wff, wff.scm, refuses fewer); 13 CARTESIAN at n >= 1; 17 LIST at any n; 19 FUN
;; and 41 PARTIAL-FUN at 1 or 2; 15 NTH, 18 APPLY, 33 COMPLEMENT-IN, 35 IMAGE, 37 INJECTION, 38 BIJECTION, 43 RES
;; at 2; 14 TUPLES, 16 LENGTH, 30 succ, 31 succ_ORD, 34 POWER, 36 ORD-SEGMENT, 39 MATRIX, 40 MAKE-SET, 42 DOM,
;; 44 SQN at 1.  THE CLAIM: none; it is a table.  CR-DEF-TOTAL and CR-DEF-STRICT-ARG below (and DEF-TOTAL,
;; DEF-STRICT-ARG, STRICT-STEP of meta-def.scm) name it, so that no definedness schema speaks of an application
;; at an arity no axiom is about (=> succ() = succ(), => INTERSECTION() = INTERSECTION(), TUPLES(a, b) =
;; TUPLES(a, b) were instances), and the reading needs no convention for such terms.  A head that is neither
;; total nor strict (the functoid rows, 32 and 45 on) has no row.
(def-predicate 'HEAD-AR '(mchd_ mcn_)
  '(OR (AND (OR (= mchd_ 7) (= mchd_ 8)) (= mcn_ 2))
   (OR (AND (OR (= mchd_ 11) (= mchd_ 12)) (<= 2 mcn_))
   (OR (AND (= mchd_ 13) (<= 1 mcn_))
   (OR (= mchd_ 17)
   (OR (AND (OR (= mchd_ 19) (= mchd_ 41)) (OR (= mcn_ 1) (= mcn_ 2)))
   (OR (AND (OR (= mchd_ 15) (OR (= mchd_ 18) (OR (= mchd_ 33) (OR (= mchd_ 35) (OR (= mchd_ 37) (OR (= mchd_ 38) (= mchd_ 43)))))))
            (= mcn_ 2))
       (AND (OR (= mchd_ 14) (OR (= mchd_ 16) (OR (= mchd_ 30) (OR (= mchd_ 31) (OR (= mchd_ 34) (OR (= mchd_ 36)
            (OR (= mchd_ 39) (OR (= mchd_ 40) (OR (= mchd_ 42) (= mchd_ 44))))))))))
            (= mcn_ 1)))))))))
(notation! 'HEAD-AR 'kind 'predicate 'arity 2 'english "the head $1 at $2 arguments is at an arity of its axioms")

;; (1) STRICTNESS OF IN, LEFT.  THE CLAIM: a membership t in A that holds has a DENOTING left side; in
;; NBG / VNB only an object (indeed a set) is a member of anything.  The kernel's clauses
;; asm-establishes-defined? and pi--strict-hyp-certifies? (META-5 rows 3 and 5) read it.
(mc--cr! 'CR-DEF-STRICT-IN-L "the core definedness rule strict-in-left relates $2 to $3"
  (mc--ex '(mcg_ mcw_ mca_)
    (mc--and '(= mcc_ (LIST mcg_ (ENC-EQ mcw_ mcw_))) '(= mchs_ (LIST (LIST mcg_ (ENC-IN mcw_ mca_)))))))
;; (1') STRICTNESS OF IN, RIGHT.  THE CLAIM: a membership t in A that holds has a DENOTING right side, a
;; class.  The same schema read at the other argument (META-5 row 5); one decision with (1).
(mc--cr! 'CR-DEF-STRICT-IN-R "the core definedness rule strict-in-right relates $2 to $3"
  (mc--ex '(mcg_ mcw_ mca_)
    (mc--and '(= mcc_ (LIST mcg_ (ENC-EQ mca_ mca_))) '(= mchs_ (LIST (LIST mcg_ (ENC-IN mcw_ mca_)))))))
;; (2) TOTAL CONSTRUCTORS.  THE CLAIM: UNION, INTERSECTION, CARTESIAN, TUPLES, FUN, succ and succ_ORD
;; applied to denoting arguments denote: for the class constructors this is class comprehension (each is
;; the class of the sets satisfying a formula of its arguments); for succ and succ_ORD it is that the
;; operation is total, its value at a non-number an object about which the guarded axioms say nothing.
;; The kernel's *total-term-heads* clause (META-5 row 8).  The head list is TOTAL-HEAD above; the
;; translator extends it only with the codes of genuine total constructors, never a def-functoid's.
;; K2R5 (2026-11-23): AT THE ARITY OF THE AXIOMS (HEAD-AR above): the list l has a length the head's axioms are
;; about; and for the twelve fixed heads 33-44 as well (TOTAL-HEAD).  SQN (44) is the one def-functoid code here,
;; by the user's approval: its body FUN(NN, a) is total (THREAD-REPORT.md).
(mc--cr! 'CR-DEF-TOTAL "the core definedness rule total-constructor relates $2 to $3"
  (mc--ex '(mcg_ mchd_ mcl_)
    (mc--and '(= mcc_ (LIST mcg_ (ENC-EQ (EAPP mchd_ mcl_) (EAPP mchd_ mcl_)))) '(TOTAL-HEAD mchd_)
             '(HEAD-AR mchd_ (LENGTH mcl_))
             '(= (LENGTH mchs_) (LENGTH mcl_))
             '(FORALL mci_ (IMPLIES (IN mci_ NN) (IMPLIES (<= 1 mci_) (IMPLIES (<= mci_ (LENGTH mcl_))
                (= (NTH mci_ mchs_) (LIST mcg_ (ENC-EQ (NTH mci_ mcl_) (NTH mci_ mcl_)))))))))))
;; (3) BINDER TERMS OVER A DENOTING DOMAIN.  THE CLAIM: SEP x A. p, BIG-UNION x A. b and
;; VNB-LAMBDA x A. b denote when A denotes: separation (the subclass of A cut out by p), the union of the
;; values b[x] that are sets as x ranges over A, and the class of the pairs [x, b[x]] for x in A with
;; b[x] denoting -- each a class by comprehension, for a PREDICATIVE body (NBG-OK, 4.3a; until 2026-10-29
;; this read "whatever the body", the comprehension of Morse-Kelley).  The kernel's binder-domain clause
;; (META-5 row 9), which since NBGSEP certifies the binder term only when pi--binder-predicative? holds.
(mc--cr! 'CR-DEF-BINDER "the core definedness rule binder-domain relates $2 to $3"
  (mc--ex '(mcg_ mchd_ mca_ mcb_)
    (mc--and '(= mcc_ (LIST mcg_ (ENC-EQ (EBIND mchd_ 1 (LIST mca_) mcb_) (EBIND mchd_ 1 (LIST mca_) mcb_))))
             '(OR (= mchd_ 22) (OR (= mchd_ 24) (= mchd_ 26)))
             '(NBG-OK mcb_)
             '(= mchs_ (LIST (LIST mcg_ (ENC-EQ mca_ mca_)))))))
;; (4) COMPREHENSION.  THE CLAIM: COMP x. p denotes, for every PREDICATIVE formula p (NBG-OK, 4.3a): the
;; class of the sets satisfying p.  This is the class comprehension of NBG: the encoded quantifiers range
;; over classes, and the premise NBG-OK(p) confines every quantifier of p to sets.  (Until 2026-10-29 the
;; schema had no premise, and this comment read: "for a p that quantifies over classes this is the
;; impredicative comprehension of Morse-Kelley ... The kernel already accepts every COMP unconditionally
;; (META-5 row 10)".  Since 2026-10-15 (decision (i)) the kernel refuses the MEMBERSHIP rules at an
;; impredicative COMP (pi--refuse-impredicative-comp!, rcs--comp-nbg?), and the premise transcribes that
;; relation.  THE KERNEL'S CERTIFICATE DOES NOT: the clause ((eq? (car t) 'COMP) #t) of pi--defined?
;; (primitive-inferences.scm, a320cb6f) still certifies EVERY comprehension as defined, so `rfl' and an
;; unowed forall-elim accept an impredicative COMP that this schema does not.  METACORE report, finding 1.)
(mc--cr! 'CR-DEF-COMP "the core definedness rule comprehension relates $2 to $3"
  (mc--ex '(mcg_ mcp_)
    (mc--and '(= mcc_ (LIST mcg_ (ENC-EQ (ENC-COMP mcp_) (ENC-COMP mcp_)))) '(NBG-OK mcp_) '(= mchs_ (LIST)))))
;; (5) LISTS.  THE CLAIM: a literal list [e1 .. en] every entry of which is a SET denotes (the list
;; doctrine of 2026-10-01: such a list denotes iff every entry is a set; this is the "if" half, one
;; premise per entry).  The kernel's pi--sets-defined? clause (META-5 row 7).
(mc--cr! 'CR-DEF-LIST "the core definedness rule list relates $2 to $3"
  (mc--ex '(mcg_ mcl_)
    (mc--and '(= mcc_ (LIST mcg_ (ENC-EQ (ENC-LIST mcl_) (ENC-LIST mcl_))))
             '(= (LENGTH mchs_) (LENGTH mcl_))
             '(FORALL mci_ (IMPLIES (IN mci_ NN) (IMPLIES (<= 1 mci_) (IMPLIES (<= mci_ (LENGTH mcl_))
                (= (NTH mci_ mchs_) (LIST mcg_ (ENC-IN (NTH mci_ mcl_) ENC-SETC))))))))))

;; The constructor heads an application of which is STRICT in its arguments (primitive-inferences.scm,
;; pi--sob-walk, RESTRICTED to genuine constructors: the kernel walks every head but FORALL FORSOME IOTA
;; COMP IF and the binder bodies, and walks a def-functoid application through its instantiated body
;; since R4, 2026-10-13).  Encoded: the relations 7 IN and 8 = (their two arguments), the term heads 11-19
;; (UNION INTERSECTION CARTESIAN TUPLES NTH LENGTH LIST APPLY FUN), and the named constructors succ (30)
;; and succ_ORD (31); since STRICT12 (2026-11-23) the fixed heads 33-44 (below).  The translator extends the
;; list with the codes it gives the arithmetic heads; never with a def-functoid's code (SQN, 44, the one
;; exception, by the user's decision).  (Defined by META-5 in
;; meta-def.scm; moved here 2026-10-14, META-7, so that CR-DEF-STRICT-ARG can name it.)  For 7 and 8 the
;; premise of (6) is the definedness of a FORMULA, which is no sentence (WF-FML of ENC-EQ wants terms), so
;; (6) never fires at those codes; they are kept so that the relation is META-5's DEF-STRICT-ARG verbatim.
;; K2R5 (2026-11-23) left the twelve fixed heads 33-44 out of this list: the kernel's strictness walk
;; (pi--sob-walk) walks them as it walks every head but FORALL FORSOME IOTA COMP IF, but the reading
;; (docs/ch-meta-soundness.tex) read them by their catalog axioms only, which do not say that an application on a
;; non-denoting argument denotes nothing.
;; STRICT12 (2026-11-23, the user's decision D1): the twelve fixed heads 33-44 (COMPLEMENT-IN, POWER at one
;; argument, IMAGE, ORD-SEGMENT, INJECTION, BIJECTION, MATRIX, MAKE-SET, PARTIAL-FUN, DOM, RES, SQN) ARE strict, at
;; the arities of HEAD-AR (CR-DEF-STRICT-ARG and STRICT-STEP name HEAD-AR), with the sentence of the reading that an
;; application of one of them to a non-denoting argument denotes nothing.  The catalog axioms are universal and
;; every instantiation owes the definedness of the instance (DS-19), so they constrain these heads at denoting
;; arguments only, and the choice is free.  SQN (44) is the one def-functoid code here (as in TOTAL-HEAD, by the
;; user's decision): its unfold SQN(a) == FUN(NN, a) holds at every a and FUN is strict, so SQN is strict under the
;; elimination map as well; the kernel walks SQN through that body (R4-F).  The new disjunct is the LAST, so that
;; no earlier disjunct moves.
(def-predicate 'STRICT-HEAD '(mchd_)
  '(OR (AND (<= 7 mchd_) (<= mchd_ 8)) (OR (AND (<= 11 mchd_) (<= mchd_ 19)) (OR (AND (<= 30 mchd_) (<= mchd_ 31))
                                                                              (AND (<= 33 mchd_) (<= mchd_ 44))))))
(notation! 'STRICT-HEAD 'kind 'predicate 'arity 1 'english "an application of the head $1 is strict in its arguments")

;; (6) STRICTNESS OF THE CONSTRUCTORS IN THEIR ARGUMENTS (the user's decision, 2026-10-14).  THE CLAIM: an
;; application of a strict constructor that denotes has denoting arguments: UNION, INTERSECTION,
;; CARTESIAN, TUPLES, NTH, LENGTH, LIST, APPLY, FUN, succ and succ_ORD (and, STRICT12 2026-11-23, the twelve
;; fixed heads 33-44) at an argument that does not denote do not denote (the manual's "undefinedness
;; propagates through all operations", the strictness of application in the partial logic of LUTINS that VNB's certificate adopts).  For LIST it is the "only
;; if" half of the list doctrine of 2026-10-01 read for definedness (a list denotes only if its entries
;; are sets, so only if they denote); for APPLY it is strictness in the operator and the operand.  It is
;; the converse of (2) for the total heads.  The kernel's clause pi--strict-hyp-certifies? walks down
;; these heads (META-5 row 5); one premise, the definedness of the application, one conclusion per
;; argument position.  K2R5 (2026-11-23): at the arity of the axioms (HEAD-AR).
(mc--cr! 'CR-DEF-STRICT-ARG "the core definedness rule strict-argument relates $2 to $3"
  (mc--ex '(mcg_ mchd_ mcl_ mci_)
    (mc--and '(= mcc_ (LIST mcg_ (ENC-EQ (NTH mci_ mcl_) (NTH mci_ mcl_))))
             '(STRICT-HEAD mchd_) '(HEAD-AR mchd_ (LENGTH mcl_)) '(IN mci_ NN) '(<= 1 mci_) '(<= mci_ (LENGTH mcl_))
             '(= mchs_ (LIST (LIST mcg_ (ENC-EQ (EAPP mchd_ mcl_) (EAPP mchd_ mcl_))))))))
;; (7) STRICTNESS OF THE BINDER TERMS IN THEIR DOMAIN (the user's decision, 2026-10-14).  THE CLAIM: a
;; denoting SEP x A. p, BIG-UNION x A. b or VNB-LAMBDA x A. b has a denoting domain A: each is formed from
;; the class A, and a term built on a non-denoting part does not denote.  It is the converse of (3).  The
;; kernel's walk enters a binder term through its domain only (pi--sob-walk; META-5 row 5).
(mc--cr! 'CR-DEF-STRICT-DOM "the core definedness rule strict-domain relates $2 to $3"
  (mc--ex '(mcg_ mchd_ mca_ mcb_)
    (mc--and '(= mcc_ (LIST mcg_ (ENC-EQ mca_ mca_)))
             '(OR (= mchd_ 22) (OR (= mchd_ 24) (= mchd_ 26)))
             '(= mchs_ (LIST (LIST mcg_ (ENC-EQ (EBIND mchd_ 1 (LIST mca_) mcb_) (EBIND mchd_ 1 (LIST mca_) mcb_))))))))

;; THE PREDICATE CODES (agent META-10, 2026-10-17).  A predicate atom P(a1 .. an) is the head-10 node
;; [3, 10, [ECONST k, a1, .., an]] (section 1): the name first, a CONST, then the arguments.  PRED-CODE(k)
;; says that the code k names a PREDICATE CONSTANT: a primitive relation the encoding writes as a head-10
;; atom (11 <=, 13 <, 7 ORD-LT), a def-predicate name (9 LIMIT-ORD), a structure predicate IS-X.  Taken:
;; 7 ORD-LT and 9 LIMIT-ORD (meta-ind.scm), 11 <= and 13 < (meta-def.scm).  The translator of K3 extends
;; the list with the codes it gives the other def-predicate names and the structure predicates IS-X,
;; never with the code of a term constant.  IN, = and == are not predicate NAMES: they are the heads 7, 8,
;; 9 of section 1, as the connectives (heads 0-6) and the quantifiers (binder heads 20, 21) are.
(def-predicate 'PRED-CODE '(mcpk_)
  '(OR (= mcpk_ 7) (OR (= mcpk_ 9) (OR (= mcpk_ 11) (= mcpk_ 13)))))
(notation! 'PRED-CODE 'kind 'predicate 'arity 1 'english "the code $1 names a predicate constant")

;; (8) STRICTNESS OF A PREDICATE APPLICATION (the user's decision, 2026-10-17; agent META-10).  THE CLAIM:
;; an atom P(a1 .. an) that holds, P a PREDICATE CONSTANT (PRED-CODE: a primitive relation <=, <, ORD-LT,
;; a def-predicate name, a structure predicate IS-X), has DENOTING arguments a1 .. an.  VNB's atoms are
;; strict: an atom with a non-denoting argument is false, whatever the constant's definition says, because
;; def-predicate installs  forall x1 .. xn. P(x1 .. xn) iff body  quantified over OBJECTS, so the body
;; speaks only where the arguments denote.  One premise [g, P(l)], one conclusion [g, l_i = l_i] per
;; argument position i = 2 .. |l| (position 1 is the name).
;; WHAT IT DOES NOT SAY, and the relation's form excludes it: the premise is a HEAD-10 node whose first
;; entry is a CONST with a predicate code.  So NOT for == (head 9: quasi-equality is NOT strict,
;; 1/0 == 1/0 holds), NOT for a connective (heads 0-6: NOT (1/0 = 1/0) is true) or a quantifier (binder
;; heads 20, 21), and NOT for a definition's BODY read in place of the predicate: with P(x, y) iff
;; NOT x = y, NOT (1/0 = 1/0) is true and P(1/0, 1/0) is false.  (IN and = have their own strictness
;; rules, (1), (1') and the derived strictness of =.)  META controls: def-strict-pred-refuses-qeq and
;; def-strict-pred-refuses-not (theorem-library/meta-def-laws.scm, section 6).
;; PRECONDITION OF ITS SOUNDNESS.  The rule is sound only together with a kernel in which every
;; INSTANTIATION of a definition owes the definedness of the instance: forall-elim (the core's
;; CR-FORALL-ELIM carries [g, t = t] as a premise; the kernel's posts t = t, LUTINS rule of 2026-09-18)
;; and, since round 3 (docs s.14.1), the macete door, which owes t = t at an uncertified match.  An
;; unfolding that did not owe it would rewrite NOT (1/0 = 1/0) into P(1/0, 1/0), this rule would give
;; 1/0 = 1/0, and FALSITY would follow.  Suite control: "DEF-STRICT-PRED precondition".
(mc--cr! 'CR-DEF-STRICT-PRED "the core definedness rule strict-predicate relates $2 to $3"
  (mc--ex '(mcg_ mcl_ mck_ mci_)
    (mc--and '(= mcc_ (LIST mcg_ (ENC-EQ (NTH mci_ mcl_) (NTH mci_ mcl_))))
             '(= (NTH 1 mcl_) (ECONST mck_)) '(PRED-CODE mck_)
             '(IN mci_ NN) '(<= 2 mci_) '(<= mci_ (LENGTH mcl_))
             '(= mchs_ (LIST (LIST mcg_ (EAPP 10 mcl_)))))))

;;; 4.8 THE CONGRUENCE RULE FOR DESCRIPTIONS (IOTA-CR; the user's decision of 2026-10-15, option (1),
;;; confirmed 2026-10-16; docs/meta-k2-admissibility-2026-10-08.md, section 17, rule 45 of the core).
;;;   from  Gamma, y fresh |- phi(y) iff psi(y)  infer  Gamma |- (IOTA x. phi) == (IOTA x. psi).
;;; THE CLAIM: two descriptions whose conditions are equivalent at an ARBITRARY value of the bound variable
;;; are quasi-equal.  On VNB's semantics IOTA x. phi denotes the unique x satisfying phi when there is one,
;;; and nothing otherwise; conditions equivalent at every x have the same satisfiers, hence the same unique
;;; satisfier or the same absence of one.  It is not derivable over the rules above (section 17: no rule
;;; concludes a == b from the non-denotation of both sides, and none yields the uniqueness of a witness
;;; from the denotation of a description).
;;; THE ENCODING.  The bodies p, q are opened at a free name y (EXPR-OPEN, index 0), and the premise
;;; sequent has the conclusion's context: the bound variable adds no assumption.  The eigenvariable
;;; condition is that of forsome-elim: y is free neither in the context nor in the CONCLUSION, whose free
;;; names are those of p and q.
;;; WHAT IT DOES NOT SAY: the conclusion is the QUASI-equation (head 9).  The strict IOTA x. phi =
;;; IOTA x. psi would assert that the descriptions denote, and is false for two empty conditions.  META
;;; control: iota-cr-refuses-eq (theorem-library/meta-core-laws.scm).  The rule is the IOTA half of the
;;; stage-7 rewrite clause RW-DESC-BODY (structure-library/meta-cr.scm), whose law is eqv-iota-body
;;; (theorem-library/meta-cr-laws.scm, section J); the COMP half has no core rule.
;;; It is defined LAST, after (8), so that it is the last disjunct of CORE-RULE and no earlier disjunct
;;; moves.
(mc--cr! 'CR-IOTA-CR "the core congruence rule for descriptions relates $2 to $3"
  (mc--ex '(mcg_ mcp_ mcq_ mcy_)
    (mc--and '(= mcc_ (LIST mcg_ (ENC-QEQ (ENC-IOTA mcp_) (ENC-IOTA mcq_)))) '(IN mcy_ NN)
             '(NOT (IN mcy_ (UNION (CTX-FV mcg_) (EXPR-FV (ENC-QEQ (ENC-IOTA mcp_) (ENC-IOTA mcq_))))))
             '(= mchs_ (LIST (LIST mcg_ (ENC-IFF (EXPR-OPEN mcp_ 0 (EFVAR mcy_)) (EXPR-OPEN mcq_ 0 (EFVAR mcy_)))))))))

;;; 4.9 THE CONGRUENCE RULE FOR THE TERM BINDERS (TBIND-CR; the user's decision of 2026-10-21, agent META-FUN;
;;; scratchpad/META-FUN-REPORT.md, section 2, option (i); EXTENDED to COMP, head 23, by the user's decision of
;;; 2026-11-10, agent W2B, the METACORE report's finding 3).
;;;   from  Gamma, y fresh |- phi(y) iff psi(y)  infer  Gamma |- (SEP x A. phi) == (SEP x A. psi),
;;;                                                    Gamma |- (COMP x. phi) == (COMP x. psi);
;;;   from  Gamma, y fresh |- b(y) == c(y)      infer  Gamma |- (BIG-UNION x A. b) == (BIG-UNION x A. c),
;;;                                                    Gamma |- (VNB-LAMBDA x A. b) == (VNB-LAMBDA x A. c).
;;; THE CLAIM: the value of SEP x A. p, COMP x. p, BIG-UNION x A. b and VNB-LAMBDA x A. b depends on the domain
;;; A (none for COMP) and on the values of the body at OBJECTS only: SEP is the subclass of A of the members
;;; satisfying p, COMP the class of the sets satisfying p, BIG-UNION the union of the values b[x] that are sets as
;;; x ranges over A, VNB-LAMBDA the class of the pairs [x, b[x]] for x in A with b[x] denoting.  Bodies equivalent
;;; (formulas) or quasi-equal (terms) at an ARBITRARY value of the bound variable therefore give quasi-equal binder
;;; terms; when A does not denote, neither side denotes (CR-DEF-STRICT-DOM), and the conclusion holds as a
;;; quasi-equation of two non-denoting terms.  It is not derivable over the rules above (the report, section 2:
;;; over a non-denoting domain no rule concludes a quasi-equation between distinct terms, and the core has no
;;; membership schema for a lambda term).  The kernel exercises exactly this licence: its rewriters descend into
;;; the bodies of the binders (rkw--descend; the stage-6 clauses RW-SEP-BODY and RW-TBIND-BODY and the stage-7
;;; clause RW-DESC-BODY of structure-library/meta-cr.scm).
;;; THE COMP CASE (finding 3 of the METACORE report).  For PREDICATIVE bodies (NBG-OK, 4.3a) the COMP instance is
;;; DERIVED over the core from the encoded class-extensionality (der-comp-cr, meta-ind-laws.scm section M), so
;;; there it adds nothing.  For an IMPREDICATIVE body the core says nothing else about COMP x. phi: CR-DEF-COMP and
;;; CR-COMP-MEM are stated for predicative bodies only, so the term is read, in NBG, as the class whose members
;;; are exactly the sets satisfying phi, WHEN that class exists, and as non-denoting otherwise (the reading under
;;; which every core rule is valid in every model of NBG).  Two bodies equivalent at every object have the same
;;; satisfying sets; so either the one class exists and both terms denote it, or neither denotes: in both cases
;;; the QUASI-equation holds.  The rule asserts no existence of a class (a quasi-equation, never the strict
;;; equation, and no membership), so it adds no strength to the core beyond NBG; the kernel's rewriting inside a
;;; COMP body, impredicative or not, is the licence it encodes.
;;; THE ENCODING.  One relation for the four heads 22, 23, 24, 26.  The outside list ol is a witness: the
;;; conclusion is a sequent (the closure law's premise (IN c SEQ-SET)), so its terms are well formed and BIND-SIG
;;; (section 1) fixes the length of ol by the head: one domain for 22, 24, 26, none for 23.  (Before the
;;; extension the conclusion read (LIST A) literally; for the heads 22, 24, 26 the instances are the same.)  The
;;; premise formula f is named, and its shape is fixed by the head: the opened bodies' equivalence (ENC-IFF) for
;;; SEP and COMP, whose bodies are formulas, their quasi-equation (ENC-QEQ) for BIG-UNION and VNB-LAMBDA, whose
;;; bodies are terms.  As in IOTA-CR the bodies are opened at a free name y, the premise has the conclusion's
;;; context, and y is free neither in the context nor in the conclusion (whose free names are those of ol and of
;;; the two bodies).
;;; WHAT IT DOES NOT SAY: the conclusion is the QUASI-equation (head 9); the strict equation would assert that the
;;; binder terms denote, which fails over a non-denoting domain, and for an impredicative COMP.  META controls:
;;; tbind-cr-refuses-eq and tbind-cr-comp-refuses-eq (theorem-library/meta-core-laws.scm).  It says nothing of
;;; IOTA (25, rule 4.8).  It is defined after 4.8, so that no earlier disjunct of CORE-RULE moves.
(mc--cr! 'CR-TBIND-CR "the core congruence rule for the term binders relates $2 to $3"
  (mc--ex '(mcg_ mchd_ mcol_ mcp_ mcq_ mcy_ mcf_)
    (mc--and '(= mcc_ (LIST mcg_ (ENC-QEQ (EBIND mchd_ 1 mcol_ mcp_) (EBIND mchd_ 1 mcol_ mcq_))))
             '(IN mcy_ NN)
             '(NOT (IN mcy_ (UNION (CTX-FV mcg_) (EXPR-FV (ENC-QEQ (EBIND mchd_ 1 mcol_ mcp_) (EBIND mchd_ 1 mcol_ mcq_))))))
             '(OR (AND (OR (= mchd_ 22) (= mchd_ 23)) (= mcf_ (ENC-IFF (EXPR-OPEN mcp_ 0 (EFVAR mcy_)) (EXPR-OPEN mcq_ 0 (EFVAR mcy_)))))
                  (AND (OR (= mchd_ 24) (= mchd_ 26)) (= mcf_ (ENC-QEQ (EXPR-OPEN mcp_ 0 (EFVAR mcy_)) (EXPR-OPEN mcq_ 0 (EFVAR mcy_))))))
             '(= mchs_ (LIST (LIST mcg_ mcf_))))))

;;; 4.10 THE FUNCTOID TABLE AND FUNCTOID BETA (B1; the user's decision of 2026-10-21, agent META-FUN;
;;; scratchpad/META-FUN-REPORT.md, section 3, option (B1)).
;;; THE TABLE.  A functoid of the kernel -- a def-functoid of *functoid-registry*, or an anonymous lambdoid
;;; record -- is encoded as an APPLICATION of a term head h >= 32 (section 1: a head >= 11 is a term head
;;; of any arity, so the syntax is unchanged), with its definition a ROW of FUN-DEF: the code h, the arity
;;; n, and the body b, a term in which the parameters are the indices 0 .. n-1 at the top (parameter i,
;;; counted from 1, is the index i - 1, and i - 1 + d under d binders of the body).  The translator of K3
;;; fills the table from *functoid-registry* (one row per def-functoid, in the registry's order) and
;;; LAMBDA-LIFTS each anonymous record: a record lambdoid(x1 .. xn). e whose free variables are z1 .. zm
;;; becomes a fresh row of arity m + n with body e[z, x := indices], and its application
;;; (apply-functoid R v1 .. vn) the application of that row's code to [z1 .. zm, v1 .. vn].  An unapplied
;;; record is outside the translation (the kernel does not instantiate a quantifier at one, 2026-10-01).
;;; The table below holds ONE ILLUSTRATIVE ROW, for the suite: code 32, arity 2, the body SEP x A. x in B
;;; (the row a translator would write for a def-functoid INTER2(A, B) := SEP x A. x in B); the translator
;;; replaces it.
;;; THE CLAIM OF THE TABLE (the precondition of the rule's soundness, the translator's obligation, and the
;;; trust the kernel places in its registry): every row is an ABBREVIATION -- its code is used by no other
;;; row and by no fixed head, it is not a STRICT-HEAD or a TOTAL-HEAD code (meta-core-laws.scm,
;;; fun-def-heads, for the rows present), its body is a well-formed term closed at depth n, and the rows
;;; are ACYCLIC (a row's body applies only codes of earlier rows), as a def-functoid's body names only
;;; functoids already registered.
;; (FUN-DEF itself is defined in section 4.3a, before the first relation that names it: NBG-STEP.)
;; The body opened at the first n entries of a list, index i - 1 at the i-th entry, by recursion on n.
(def-by-nn-recursion 'OPENL '(mcob_ mcol_) 'mcob_ '(mcon_ mcov_) '(EXPR-OPEN mcov_ mcon_ (NTH (succ mcon_) mcol_)))
(notation! 'OPENL 'kind 'functoid 'arity 3 'english "$1 opened at the first $3 entries of $2")
;;; THE RULE (functoid-beta-eq; the K2 note's 4.4 row, the 44th relation).
;;;   F(l) == b[l]   for every row (F, |l|, b) of the table, l any list of terms; no premise.
;;; THE CLAIM: a functoid application is quasi-equal to its instantiated body at EVERY argument list,
;;; denoting or not: the kernel's functoid-beta contracts (apply-functoid R v ..) with no condition on the
;;; v (rule-checkers-logic.scm, functoid-beta), and a def-functoid's unfold macete owes nothing
;;; (rule-checkers-rewrite.scm, the macete kind functoid); the unfolding is schematic (2026-10-01).  It is
;;; not derivable from a member of T: an instance of an encoded definition ALL x. F(x) == b[x] owes the
;;; definedness of the arguments (CR-FORALL-ELIM), so it would give the rule at denoting arguments only.
;;; WHAT IT DOES NOT SAY: (1) the conclusion is the QUASI-equation; F(l) = b[l] would assert that both
;;; denote (META control functoid-beta-eq-refuses-eq, meta-core-laws.scm).  (2) Nothing is said of the
;;; BODY of a row under rewriting: there is no clause of contextual rewriting inside a row (in the kernel,
;;; inside a record's body, the parameter ranges over terms that need not denote, so a rewrite valid at
;;; every object is not valid there; META-FUN report, finding 1.1).  It is defined LAST, after 4.9.
(mc--cr! 'CR-FUNCTOID-BETA-EQ "the core functoid-beta-eq relates $2 to $3"
  (mc--ex '(mcg_ mchd_ mcl_ mcb_)
    (mc--and '(= mcc_ (LIST mcg_ (ENC-QEQ (EAPP mchd_ mcl_) (OPENL mcb_ mcl_ (LENGTH mcl_)))))
             '(FUN-DEF mchd_ (LENGTH mcl_) mcb_)
             '(= mchs_ (LIST)))))
;;; 4.11 TUPLE ETA (the user's decision of 2026-11-10, the core-schema route for row 57 of the K2 ledger,
;;; cartesian-decompose; agent W2B; the METACORE report's finding 4).
;;;   from  Gamma |- x in CARTESIAN(A_1 .. A_n)  infer  Gamma |- x = [NTH(1, x) .. NTH(n, x)]      (n >= 1).
;;; THE CLAIM: a member of an n-ary product is the list of its own n components.  It is the one fact the core
;;; lacked for cartesian-decompose (METACORE report, finding 4): CR-CARTESIAN-MEM states the membership through
;;; NTH and LENGTH, and CR-NTH-EQ reads the entries of a LITERAL list only, so no rule above concludes an
;;; equation between a non-literal x and a list.
;;; WHY IT HOLDS IN NBG, with the tree's list encoding.  A list is a member of TUPLES; the base theory pins the
;;; lists down by two PRIMITIVE generation axioms (structure-library/list-recursion.scm: tuple-length-zero, a
;;; tuple of length 0 is [], and tuple-cons-decompose, a tuple of length succ(n) is CONS(y, M) with M a tuple of
;;; length n) and by the defining equations of NTH and LENGTH on CONS.  From these the tree PROVES
;;; tuple-extensionality (theorem-library/tuple-extensionality.scm, by tuples-induction): two members of
;;; TUPLES(SET) of the same length with the same entries are equal.  A member x of CARTESIAN(A_1 .. A_n) is a
;;; tuple of sets of length n (CR-CARTESIAN-MEM); the literal [NTH(1, x) .. NTH(n, x)] is a member of TUPLES(SET)
;;; of length n (CR-TUPLES-MEM, its entries in the A_i), with the same entries (nth-reduce); hence the instance.
;;; (No separate induction is needed: a direct induction would need CONS(y, [m1 .. mk]) = [y, m1 .. mk], which
;;; list-recursion.scm does not state; W2V, 2026-11-10.)  The
;;; list on the right denotes, being equal to x (the list doctrine of 2026-10-01: its components are the sets
;;; NTH(i, x)), so the STRICT equation is the right conclusion.
;;; WHY IT ADDS NO STRENGTH BEYOND THE KERNEL.  The kernel's cartesian-decompose (primitive shelf, library.scm;
;;; checker rule-checkers-rewrite.scm) rewrites x in CARTESIAN(A_1 .. A_n) to the chain FORSOME v_1 .. v_n.
;;; v_i in A_i and x = [v_1 .. v_n]; with nth-reduce (NTH(i, [v_1 .. v_n]) = v_i) and the substitution of x for
;;; [v_1 .. v_n], the kernel derives exactly this equation, and nothing in it is stronger: the schema is the
;;; kernel rule's content with the existential witnesses named by their projections.  It is not derivable over
;;; the rules above (METACORE report, finding 4): the core has no generation principle for tuples.
;;; THE ENCODING.  The list on the right is a meta-level tuple l of terms, of the length n of the factor list a,
;;; whose i-th entry is the encoded NTH(i, x) (ENC-NTH of the numeral ENC-NUM(i)); it is fixed by its length and
;;; entries, as CR-CARTESIAN-INTRO fixes its list of premises.  The conclusion is a sequent (the closure law's
;;; premise (IN c SEQ-SET)), so ENC-LIST(l) is a well-formed term and l a tuple of expressions.  n >= 1: a kernel
;;; CARTESIAN has at least one argument (structure-library/meta-ind.scm, section 3), and CR-CARTESIAN-MEM is
;;; stated for n >= 1.  The premise is the conclusion's context with the membership as its formula.
;;; WHAT IT DOES NOT SAY: nothing of a class that is not a product, nothing of a list term that is not the list of
;;; x's own projections (META control: the suite's TUPLE-ETA checks).  It is defined LAST, after 4.10, so that no
;;; earlier disjunct of CORE-RULE moves.
(mc--cr! 'CR-TUPLE-ETA "the core tuple-eta relates $2 to $3"
  (mc--ex '(mcg_ mcx_ mca_ mcl_)
    (mc--and '(= mcc_ (LIST mcg_ (ENC-EQ mcx_ (ENC-LIST mcl_))))
             '(<= 1 (LENGTH mca_)) '(= (LENGTH mcl_) (LENGTH mca_))
             '(FORALL mci_ (IMPLIES (IN mci_ NN) (IMPLIES (<= 1 mci_) (IMPLIES (<= mci_ (LENGTH mca_))
                 (= (NTH mci_ mcl_) (ENC-NTH (ENC-NUM mci_) mcx_))))))
             '(= mchs_ (LIST (LIST mcg_ (ENC-IN mcx_ (ENC-CART mca_))))))))

;;; -----------------------------------------------------------------------
;;; 5. CORE-RULE, CORE-CLOSED, DERIVABLE.

;; VIAGAP (2026-10-29): the list of hypotheses is a SET.  Without the conjunct the variable
;; mchs_ of CORE-CLOSED ranged over classes (CR-DEF-LIST and CR-DEF-TOTAL fix it only through
;; LENGTH and NTH), and DERIVABLE's condition was impredicative once definitions are read.
(def-predicate 'HYPS-IN '(mchs_ mcs_)
  '(AND (IN mchs_ SET)
        (FORALL mci_ (IMPLIES (IN mci_ NN) (IMPLIES (<= 1 mci_) (IMPLIES (<= mci_ (LENGTH mchs_))
                                                                    (IN (NTH mci_ mchs_) mcs_)))))))
(notation! 'HYPS-IN 'kind 'predicate 'arity 2 'english "every entry of the list $1 is in $2")

(def-predicate 'CORE-RULE '(mct_ mchs_ mcc_)
  (let loop ((ns mc--core-names))
    (if (null? (cdr ns))
        `(,(car ns) mct_ mchs_ mcc_)
        `(OR (,(car ns) mct_ mchs_ mcc_) ,(loop (cdr ns))))))
(notation! 'CORE-RULE 'kind 'predicate 'arity 3 'english "some core rule over $1 relates $2 to $3")

(def-predicate 'CORE-CLOSED '(mct_ mcs_)
  '(FORALL mchs_ (FORALL mcc_ (IMPLIES (CORE-RULE mct_ mchs_ mcc_)
                               (IMPLIES (HYPS-IN mchs_ mcs_)
                                (IMPLIES (IN mcc_ SEQ-SET) (IN mcc_ mcs_)))))))
(notation! 'CORE-CLOSED 'kind 'predicate 'arity 2 'english "$2 is closed under the core rules over $1")

(def-functoid 'DERIVABLE '(mct_)
  '(SEP mcq_ SEQ-SET (FORALL mcs_ (IMPLIES (IN mcs_ (POWER SEQ-SET)) (IMPLIES (CORE-CLOSED mct_ mcs_) (IN mcq_ mcs_))))))
(notation! 'DERIVABLE 'kind 'functoid 'arity 1 'english "the sequents derivable in the core over $1")

;;; -----------------------------------------------------------------------
;;; 6. The kernel relations of phase 2, TRANSCRIBED from their checkers.  Each is to be read
;;; beside the checker; a kernel sequent is well formed by construction (make-wff), which is the
;;; conjunct (IN c SEQ-SET).  Contexts are compared as SETS (the checkers' convention 1), so the
;;; checker's "the hypothesis context is the conclusion's plus q" is an equation of sets.

;; rule-checkers-logic.scm 943-959 (detach): one hypothesis; the same goal; some (IMPLIES p q) in the
;; conclusion context with p in that context, and the hypothesis context = the conclusion's u {q}.
(def-predicate 'REL-DETACH '(mct_ mchs_ mcc_)
  (mc--and '(IN mcc_ SEQ-SET)
    (mc--ex '(mcg_ mcf_ mcp_ mcq_)
      (mc--and '(= mcc_ (LIST mcg_ mcf_)) '(IN (ENC-IMP mcp_ mcq_) mcg_) '(IN mcp_ mcg_)
               '(= mchs_ (LIST (LIST (CTX-ADD mcg_ mcq_) mcf_)))))))
(notation! 'REL-DETACH 'kind 'predicate 'arity 3 'english "the kernel's detach relates $2 to $3")

;; REL-CONTRAPOSITION, the relation of the kernel rule contraposition, was RETIRED 2026-10-29 (agent METACORE): the rule
;; was retired on 2026-10-08 (rule-checkers-logic.scm, primitive-inferences.scm 516) and nothing cited the relation or
;; its law adm-contraposition.  The text is in the base tree a320cb6f.

;; rule-checkers-logic.scm (union-intro k): the rule tag carries the index k, 1 <= k <= n;
;; the goal (IN x (UNION S1 .. Sn)); the first hypothesis, the same context, goal (IN x S_k).
;; K1FIX (2026-11-19, the user's decision): the kernel now OWES  Gamma => S_j = S_j  for the entries the
;; certificate does not accept.  The relation is the OWED form: after the membership, one definedness
;; sequent per entry, hypothesis i + 1 for the entry i.  (The kernel omits the k-th entry, whose
;; definedness its membership gives, and the entries its certificate accepts; those omissions are the
;; ledger's open certified-omission item, as for forall-elim's -K forms.)
(def-predicate 'REL-UNION-INTRO '(mct_ mchs_ mcc_)
  (mc--and '(IN mcc_ SEQ-SET)
    (mc--ex '(mcg_ mcx_ mcl_ mck_)
      (mc--and '(= mcc_ (LIST mcg_ (ENC-IN mcx_ (ENC-UNION mcl_)))) '(IN mck_ NN) '(<= 1 mck_)
               '(<= mck_ (LENGTH mcl_))
               '(= (LENGTH mchs_) (succ (LENGTH mcl_)))
               '(= (NTH 1 mchs_) (LIST mcg_ (ENC-IN mcx_ (NTH mck_ mcl_))))
               '(FORALL mci_ (IMPLIES (IN mci_ NN) (IMPLIES (<= 1 mci_) (IMPLIES (<= mci_ (LENGTH mcl_))
                  (= (NTH (succ mci_) mchs_) (LIST mcg_ (ENC-EQ (NTH mci_ mcl_) (NTH mci_ mcl_))))))))))))
(notation! 'REL-UNION-INTRO 'kind 'predicate 'arity 3 'english "the kernel's union-intro relates $2 to $3")

;;; The five kernel relations of the META-KIT pass (agent META-KIT, 2026-10-08), transcribed from the
;;; checkers of the 02:30Z tree (rule-checkers-logic.scm, md5 f60079fc...).  A rule with one
;;; hypothesis PER LIST ENTRY has |hs| = |l| and the i-th hypothesis written through NTH.  A kernel
;;; UNION or INTERSECTION has at least one argument: make-wff refuses an application with no
;;; argument (wff.scm, the `else' arm of walk-term), which is the conjunct (<= 1 (LENGTH l)) where
;;; the core needs it (intersection-mem, section 4.6); union-elim does not need it.
;;; K2R5 (2026-11-23): make-wff in fact refuses a UNION or INTERSECTION of fewer than TWO arguments (its
;;; UNION / INTERSECTION arm), and since the arity fix (HEAD-AR, 4.7) the strictness of UNION, which union-elim
;;; reads to owe its premises, is stated at n >= 2 only: REL-UNION-ELIM carries (<= 2 (LENGTH l)).

;; rule-checkers-logic.scm 1212-1229 (union-elim): some (IN x (UNION S1 .. Sn)) in the conclusion
;; context; one hypothesis per set, the same goal, the context with that membership REMOVED and
;; (IN x S_i) added (chk-ctx-+?: concl minus {f} union {added}).  K2R5: n >= 2 (make-wff).
(def-predicate 'REL-UNION-ELIM '(mct_ mchs_ mcc_)
  (mc--and '(IN mcc_ SEQ-SET)
    (mc--ex '(mcg_ mcf_ mcx_ mcl_)
      (mc--and '(= mcc_ (LIST mcg_ mcf_)) '(IN (ENC-IN mcx_ (ENC-UNION mcl_)) mcg_) '(<= 2 (LENGTH mcl_))
               '(= (LENGTH mchs_) (LENGTH mcl_))
               '(FORALL mci_ (IMPLIES (IN mci_ NN) (IMPLIES (<= 1 mci_) (IMPLIES (<= mci_ (LENGTH mcl_))
                  (= (NTH mci_ mchs_)
                     (LIST (CTX-ADD (DIFFERENCE mcg_ (PAIR (ENC-IN mcx_ (ENC-UNION mcl_)) (ENC-IN mcx_ (ENC-UNION mcl_))))
                                    (ENC-IN mcx_ (NTH mci_ mcl_)))
                           mcf_))))))))))
(notation! 'REL-UNION-ELIM 'kind 'predicate 'arity 3 'english "the kernel's union-elim relates $2 to $3")

;; rule-checkers-logic.scm 1231-1248 (intersection-intro): the goal (IN x (INTERSECTION S1 .. Sn));
;; one hypothesis per set, the same context, goal (IN x S_i).  n >= 1: make-wff (above).
(def-predicate 'REL-INTERSECTION-INTRO '(mct_ mchs_ mcc_)
  (mc--and '(IN mcc_ SEQ-SET)
    (mc--ex '(mcg_ mcx_ mcl_)
      (mc--and '(= mcc_ (LIST mcg_ (ENC-IN mcx_ (ENC-INTER mcl_)))) '(<= 1 (LENGTH mcl_))
               '(= (LENGTH mchs_) (LENGTH mcl_))
               '(FORALL mci_ (IMPLIES (IN mci_ NN) (IMPLIES (<= 1 mci_) (IMPLIES (<= mci_ (LENGTH mcl_))
                  (= (NTH mci_ mchs_) (LIST mcg_ (ENC-IN mcx_ (NTH mci_ mcl_))))))))))))
(notation! 'REL-INTERSECTION-INTRO 'kind 'predicate 'arity 3 'english "the kernel's intersection-intro relates $2 to $3")

;; rule-checkers-logic.scm 1250-1273 (intersection-elim k): some (IN x (INTERSECTION S1 .. Sn)) in the
;; conclusion context, 1 <= k <= n; one hypothesis, the same goal, the context gains (IN x S_k).
(def-predicate 'REL-INTERSECTION-ELIM '(mct_ mchs_ mcc_)
  (mc--and '(IN mcc_ SEQ-SET)
    (mc--ex '(mcg_ mcf_ mcx_ mcl_ mck_)
      (mc--and '(= mcc_ (LIST mcg_ mcf_)) '(IN (ENC-IN mcx_ (ENC-INTER mcl_)) mcg_)
               '(IN mck_ NN) '(<= 1 mck_) '(<= mck_ (LENGTH mcl_))
               '(= mchs_ (LIST (LIST (CTX-ADD mcg_ (ENC-IN mcx_ (NTH mck_ mcl_))) mcf_)))))))
(notation! 'REL-INTERSECTION-ELIM 'kind 'predicate 'arity 3 'english "the kernel's intersection-elim relates $2 to $3")

;; rule-checkers-logic.scm (tuples-intro): the goal (IN [e1 .. en] (TUPLES A)); one hypothesis per
;; component, the same context, goal (IN e_i A).  K1FIX (2026-11-19): n >= 1 here; the EMPTY tuple, where the
;; kernel now owes  Gamma => A = A, is REL-TUPLES-INTRO-0 below.
(def-predicate 'REL-TUPLES-INTRO '(mct_ mchs_ mcc_)
  (mc--and '(IN mcc_ SEQ-SET)
    (mc--ex '(mcg_ mcl_ mca_)
      (mc--and '(= mcc_ (LIST mcg_ (ENC-IN (ENC-LIST mcl_) (ENC-TUPLES mca_))))
               '(<= 1 (LENGTH mcl_))
               '(= (LENGTH mchs_) (LENGTH mcl_))
               '(FORALL mci_ (IMPLIES (IN mci_ NN) (IMPLIES (<= 1 mci_) (IMPLIES (<= mci_ (LENGTH mcl_))
                  (= (NTH mci_ mchs_) (LIST mcg_ (ENC-IN (NTH mci_ mcl_) mca_)))))))))))
(notation! 'REL-TUPLES-INTRO 'kind 'predicate 'arity 3 'english "the kernel's tuples-intro relates $2 to $3")
;; K1FIX (2026-11-19, the user's decision): tuples-intro at the EMPTY tuple (a list of length 0); one hypothesis,
;; the owed definedness sequent  Gamma => A = A.  (The kernel omits it when its certificate accepts A: the
;; certified-omission item of the ledger.)
(def-predicate 'REL-TUPLES-INTRO-0 '(mct_ mchs_ mcc_)
  (mc--and '(IN mcc_ SEQ-SET)
    (mc--ex '(mcg_ mcl_ mca_)
      (mc--and '(= mcc_ (LIST mcg_ (ENC-IN (ENC-LIST mcl_) (ENC-TUPLES mca_))))
               '(= (LENGTH mcl_) 0)
               '(= mchs_ (LIST (LIST mcg_ (ENC-EQ mca_ mca_))))))))
(notation! 'REL-TUPLES-INTRO-0 'kind 'predicate 'arity 3 'english "the kernel's tuples-intro at the empty tuple relates $2 to $3")

;; rule-checkers-logic.scm 1164-1189 (tuples-elim k): some (IN [e1 .. en] (TUPLES A)) in the conclusion
;; context, 1 <= k <= n; one hypothesis, the same goal, the context gains (IN e_k A).
(def-predicate 'REL-TUPLES-ELIM '(mct_ mchs_ mcc_)
  (mc--and '(IN mcc_ SEQ-SET)
    (mc--ex '(mcg_ mcf_ mcl_ mca_ mck_)
      (mc--and '(= mcc_ (LIST mcg_ mcf_)) '(IN (ENC-IN (ENC-LIST mcl_) (ENC-TUPLES mca_)) mcg_)
               '(IN mck_ NN) '(<= 1 mck_) '(<= mck_ (LENGTH mcl_))
               '(= mchs_ (LIST (LIST (CTX-ADD mcg_ (ENC-IN (NTH mck_ mcl_) mca_)) mcf_)))))))
(notation! 'REL-TUPLES-ELIM 'kind 'predicate 'arity 3 'english "the kernel's tuples-elim relates $2 to $3")
