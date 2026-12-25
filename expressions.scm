;;; expressions.scm -- FOL expressions over VNB-style set theory
;;;
;;; Syntax (all prefix S-expressions, except <functoid> records):
;;;
;;;   Formulas:
;;;     TRUTH, FALSITY
;;;     (NOT p)
;;;     (AND p q)
;;;     (OR p q)
;;;     (IMPLIES p q)
;;;     (IFF p q)
;;;     (FORALL x p)
;;;     (FORSOME x p)
;;;     (= a b)                            -- strict equality
;;;     (== a b)                           -- quasi-equality
;;;     (IN a b)                           -- membership
;;;     (IS-SET a)                         -- a is a set  (defined: (IN a SET))
;;;
;;;   Class terms:
;;;     symbol                             -- variable or constant
;;;     (UNION A1 A2 ... An)               -- n-ary union (n >= 2)
;;;     (INTERSECTION A1 A2 ... An)        -- n-ary intersection (n >= 2)
;;;     (COMPLEMENT-IN a b)                -- relative complement a \ b
;;;     (CARTESIAN A1 A2 ... An)           -- n-ary Cartesian product (n >= 0)
;;;     (FUN a b)                          -- function space a -> b
;;;     (SEP x a p)                        -- { x in a | p }
;;;     (BIG-UNION z A body)               -- big-union over a family of sets;
;;;                                           z bound in body, A is index class
;;;                                           = union_{z in A} body
;;;     (POWER a)                          -- power set
;;;     (LIST e1 e2 ... en)                -- ordered n-tuple (n >= 0)
;;;     (NTH k e)                          -- k-th component (1-indexed)
;;;     (MAKE-SET L)                       -- set of elements of tuple L; {a,b,c} sugar
;;;     (LENGTH L)                         -- length of tuple L (a natural number)
;;;     (CHOICE A)                         -- primitive choice: an element of A
;;;     (IOTA x p)                         -- definite description: the unique x with p(x)
;;;     <functoid> record                  -- lambdoid binder (see below)
;;;     (apply-functoid f arg ...)         -- apply a functoid to arguments

;;; -----------------------------------------------------------------------
;;; Functoid record type
;;;
;;; A FUNCTOID is a named tagged structure (not a pure S-expression).
;;; kind     : 'lambdoid — domain may be any class.  This is now the ONLY kind.
;;;
;;;            There was a second, 'lambda, documented as "domain must be a SET
;;;            (produces element of FUN)".  Nothing ever enforced that: every
;;;            reader of `functoid-kind' in the tree either PRESERVES it
;;;            (make-functoid with the same kind), COMPARES two for equality
;;;            (match-expr, alpha-equiv-under?) or PRINTS it (expr->str).  So the
;;;            two kinds behaved identically and the field's only observable
;;;            effect was the word printed.  The set-domain lambda a user
;;;            actually wants is `VNB-LAMBDA', which is a set of ordered pairs
;;;            and an element of FUN(A,B) -- a different construct entirely, with
;;;            its own typing rule (lam-t) and its own reduction (lam-b), where a
;;;            functoid reduces by functoid-beta.  The surface spelling `lambda'
;;;            was removed 2026-08-18 (parser.scm) because the unadorned word
;;;            standing for the construct no proof in the library uses, beside
;;;            `vnb-lambda' standing for the one every proof uses, is a
;;;            confusion with no upside.  `make-functoid' now REFUSES the dead
;;;            kind rather than letting it print unparseable syntax.
;;; bindings : list of (var . domain-expr) pairs, one per bound variable
;;; body     : body expression (S-expression or containing functoids)
;;;
;;; Application: (apply-functoid f arg1 arg2 ...) where f is a <functoid>
;;; or a term that evaluates to one.  For ordinary (non-functoid) function
;;; application the existing (f arg ...) form is retained.

(define-record-type <functoid>
  (%make-functoid kind bindings body)
  functoid?
  (kind     functoid-kind)      ; 'lambdoid (the only kind; see above)
  (bindings functoid-bindings)  ; ((var . dom) ...)
  (body     functoid-body))

(define (make-functoid kind bindings body)
  ;; Refuse the retired kind LOUDLY.  A 'lambda record is unreachable from any
  ;; surface input since parser.scm dropped the spelling, but a hand-written
  ;; call could still make one, and `expr->str' prints the kind symbol
  ;; verbatim -- so such a record would print as `lambda([...], ...)', which no
  ;; longer parses.  A round-trip that silently stops round-tripping is worse
  ;; than an error naming the two things the caller might have meant.
  (if (eq? kind 'lambda)
      (error (string-append
              "make-functoid: the 'lambda functoid kind was retired 2026-08-18.  "
              "Use 'lambdoid for a functoid (domain may be a proper class, "
              "reduced by functoid-beta), or build a VNB-LAMBDA for a "
              "set-function (an element of FUN(A,B), typed by lam-t and "
              "reduced by lam-b).")))
  (refuse-repeated-name! (map car bindings))
  (%make-functoid kind bindings body))

(define (apply-functoid-expr? e)
  (and (pair? e) (eq? (car e) 'apply-functoid)))

;;; -----------------------------------------------------------------------
;;; Recognizers

(define (formula? e)
  (or (eq? e 'TRUTH)
      (eq? e 'FALSITY)
      (and (pair? e)
           (case (car e)
             ((NOT)         (and (= (length e) 2) (formula? (cadr e))))
             ((AND OR IMPLIES IFF)
              (and (= (length e) 3) (formula? (cadr e)) (formula? (caddr e))))
             ((FORALL FORSOME)
              (and (= (length e) 3) (symbol? (cadr e)) (formula? (caddr e))))
             ((= == IN)    #t)
             (else #f)))))

(define (term? e)
  (or (symbol? e)
      (number? e)
      (functoid? e)
      (and (pair? e)
           (memq (car e) '(UNION INTERSECTION COMPLEMENT-IN CARTESIAN
                           FUN SEP COMP BIG-UNION POWER
                           LIST NTH MAKE-SET LENGTH CHOICE IOTA IF TUPLES
                           apply-functoid)))))

;;; -----------------------------------------------------------------------
;;; Constructors

(define (make-not p)          `(NOT ,p))
(define (make-and p q)        `(AND ,p ,q))
(define (make-or p q)         `(OR ,p ,q))
(define (make-implies p q)    `(IMPLIES ,p ,q))
(define (make-iff p q)        `(IFF ,p ,q))
(define (make-forall x p)     `(FORALL ,x ,p))
(define (make-forsome x p)    `(FORSOME ,x ,p))
(define (make-= a b)          `(= ,a ,b))
(define (make-in a b)         `(IN ,a ,b))
(define (make-is-set a)       (make-in a 'SET))  ; formula: a ∈ SET
(define (make-set L)          `(MAKE-SET ,L))     ; term: set of elements of tuple L
(define (make-union a b)      `(UNION ,a ,b))
(define (make-intersection a b) `(INTERSECTION ,a ,b))
(define (make-complement-in a b) `(COMPLEMENT-IN ,a ,b))
(define (make-fun a b)        `(FUN ,a ,b))
(define (make-sep x a p)      `(SEP ,x ,a ,p))
(define (make-big-union z a body) `(BIG-UNION ,z ,a ,body))
(define (make-power a)        `(POWER ,a))

;;; N-ary constructors
(define (make-cartesian . sets)  (cons 'CARTESIAN sets))
(define (make-list . elems)      (cons 'LIST elems))
(define (make-nth k e)           `(NTH ,k ,e))

;;; CHOICE / IOTA / IF constructors
(define (make-choice a)  `(CHOICE ,a))
(define (make-iota x p)  `(IOTA ,x ,p))
;;; (IF p a b) — term: a when wff p holds, b otherwise.  Non-binding.
(define (make-if p a b)  `(IF ,p ,a ,b))

;;; Functoid application constructor
(define (make-apply-functoid f . args)
  (cons 'apply-functoid (cons f args)))

;;; TUPLES constructor: finite sequences of elements from a class
(define (make-tuples a)   `(TUPLES ,a))
(define (tuples-arg e)    (cadr e))    ; (TUPLES A) -> A

;;; MAKE-SET constructor: set of elements of a tuple
(define (make-set-arg e)  (cadr e))    ; (MAKE-SET L) -> L

;;; LENGTH constructor: number of elements in a tuple
(define (make-length a)   `(LENGTH ,a))
(define (length-arg e)    (cadr e))    ; (LENGTH L) -> L

;;; Accessors
(define (connective e)       (car e))
(define (not-body e)         (cadr e))
(define (binary-left e)      (cadr e))
(define (binary-right e)     (caddr e))
(define (quantifier-var e)   (cadr e))
(define (quantifier-body e)  (caddr e))

;;; Application terms  (f a1 ... an): operator head + 1-indexed arguments.
;;; opr / arg replace ad-hoc (car ...) / (cadr ...) pawing when tearing apart a
;;; function application -- e.g. for ((act s) z x):  (opr e) = (act s),
;;; (arg e) = z (the first argument), (arg-ref e 2) = x, (args e) = (z x).
(define (opr e)         (car e))         ; operator / head
(define (args e)        (cdr e))         ; argument list
(define (arg-ref e k)   (list-ref e k))  ; k-th argument, 1-indexed (pos 0 = opr)
(define (arg e)         (arg-ref e 1))   ; first argument

;;; For LIST and CARTESIAN: the arguments are (cdr expr)
(define (list-elems e)        (cdr e))   ; (LIST a b c) -> (a b c)
(define (cartesian-sets e)    (cdr e))   ; (CARTESIAN A B C) -> (CARR B C)
(define (nth-index e)         (cadr e))  ; (NTH k x) -> k
(define (nth-expr e)          (caddr e)) ; (NTH k x) -> x

;;; -----------------------------------------------------------------------
;;; VNB-LAMBDA binding spec
;;;
;;; The symbolic form (VNB-LAMBDA <bind-spec> body) admits two shapes:
;;;   <bind-spec> = symbol            -- single binder
;;;               | (LIST x y z ...)  -- multi-var binder
;;; Used in raw S-expression axioms (algebraic.scm RING-PROD body, complex.scm
;;; CC-NORMED-FIELD/CC-MS, sequences.scm sum-left-scalar) where the parser is not run.
;;; The parsed user-string form `lambda([x in nn], body)` becomes a <functoid>
;;; record instead and is handled separately above.

;;; A NAME ONCE (2026-12-16).  (LIST p p) over (CARTESIAN A B) would say p in A and p in B of one
;;; bound variable.  Every walk over a formula reads the binder here (the free variables, the binder
;;; gate of each inference, formation), so a formula with such a binder is refused wherever it appears.
(define (repeated-name vs)                ; -> the first name that occurs twice, or #f
  (and (pair? vs)
       (if (memq (car vs) (cdr vs)) (car vs) (repeated-name (cdr vs)))))

(define (refuse-repeated-name! vs)
  (let ((r (repeated-name vs)))
    (if r
        (error (string-append "A binder names the variable `" (write-to-string r)
                              "' twice.  Give each place a name of its own.")
               vs))))

(define (vnb-lambda-bvars bind-spec)
  (cond ((symbol? bind-spec) (list bind-spec))
        ((and (pair? bind-spec) (eq? (car bind-spec) 'LIST))
         (refuse-repeated-name! (cdr bind-spec))
         (cdr bind-spec))
        (else
         (error "vnb-lambda-bvars: malformed binding spec" bind-spec))))

;;; -----------------------------------------------------------------------
;;; The walkers that keep their own list of binder heads -- and the gate on them
;;;
;;; `*binder-shapes*' (below) is the ONE declaration of which heads bind and
;;; where; a dozen traversals in the tree ACT on it.  Four of them -- free-vars,
;;; subst-free, alpha-equiv-under?, formula-hash -- are tested BEHAVIOURALLY by
;;; `binder-walker-audit' (audit.scm), which is the strongest check available
;;; and is available only to them.  The rest cannot be tested that way: a
;;; rewriter, a validator, a rule checker, a beta reducer.  Until 2026-09-20
;;; nothing watched those at all, and it cost two holes in one morning --
;;; `rewrite-subexpressions' (macetes.scm) had a hand-written `case' with no
;;; BIG-UNION in it, so a conditional macete fired under that binder with its
;;; condition discharged by an OUTER variable of the same name; and
;;; `reduce-lambda-in-expr/scope' (primitive-inferences.scm) carried the
;;; licensing memberships through every binder it did not know, which made
;;; FALSITY derivable.  A hand-written list goes stale the day a binder is
;;; added, silently, in whichever walker nobody remembered.
;;;
;;; So a walker that spells the heads out DECLARES them, beside its case, and
;;; `binder-walker-audit' FAILS when *binder-shapes* holds a head a declaration
;;; lacks.  The declaration is a claim about the code beside it; what it buys is
;;; that a new binder cannot be added quietly -- every walker that has not been
;;; told says so, by name, at the next load.
;;;
;;; A walker that reads `binder-shape' instead of spelling the heads out
;;; declares `from-binder-shapes': it keeps no second list, so there is nothing
;;; to go stale.  That is the better answer wherever the shapes are all the
;;; walker needs (`reduce-lambda-in-expr/scope' was rewritten that way).
;;;
;;; EXTRA heads are not an error: a walker may know binders this layer has no
;;; shape for (a functoid record, LAMBDOID).
(define *binder-walkers* '())

(define (declare-binder-walker! name heads)
  (set! *binder-walkers*
        (cons (cons name heads) (del-assq name *binder-walkers*)))
  name)

;;; -----------------------------------------------------------------------
;;; Free variables

(define (free-vars expr)
  (cond
    ;; TRUTH and FALSITY are no variables (2026-12-19: the clauses below the symbol case were dead)
    ((eq? expr 'TRUTH)   '())
    ((eq? expr 'FALSITY) '())
    ((symbol? expr) (list expr))
    ((number? expr) '())
    ((functoid? expr)
     ;; Free in domains (outer scope) + free in body minus bound vars
     (let* ((bindings (functoid-bindings expr))
            (bvars    (map car bindings))
            (dom-fvs  (fold-vars (map (lambda (b) (free-vars (cdr b))) bindings)))
            (body-fvs (fold-left (lambda (vs bv) (remove bv vs))
                                  (free-vars (functoid-body expr))
                                  bvars)))
       (union-vars dom-fvs body-fvs)))
    ((pair? expr)
     (case (car expr)
       ((NOT CHOICE TUPLES MAKE-SET LENGTH)
        (free-vars (cadr expr)))
       ((POWER)
        ;; arity 2: power set; arity 3: exponentiation
        (fold-vars (map free-vars (cdr expr))))
       ((IF)
        ;; (IF p a b) — p a wff, a/b terms; non-binding, recurse into all three
        (fold-vars (map free-vars (cdr expr))))
       ((AND OR IMPLIES IFF = == IN COMPLEMENT-IN)
        (union-vars (free-vars (cadr expr)) (free-vars (caddr expr))))
       ((FUN)
        ;; arity 2: (FUN A) — unary domain-only;
        ;; arity 3: (FUN A B) — binary domain+codomain.
        (fold-vars (map free-vars (cdr expr))))
       ;; COMP joined this label on 2026-08-15, and it had been missing from
       ;; EVERY walker in the tree: the string `COMP' did not occur in this file
       ;; at all.  `{x | p}' (COMP x p) binds x in p and has precisely the
       ;; FORALL/FORSOME/IOTA shape, but fell through to the general compound
       ;; branch, so
       ;;
       ;;   free-vars  {r | r in a}          reported r FREE  (should be just a)
       ;;   subst-free r:=zz in {r | r in a} gave {zz | zz in a}  -- it rewrote
       ;;                                    the BOUND variable
       ;;   subst-free a:=f(r) in the same   captured: {r | r in f(r)}, no rename
       ;;   alpha-equiv? {r|r in a} {s|s in a}  was #f
       ;;
       ;; Latent, not live: no installed formula in the library contains a COMP
       ;; (measured -- 0 of the theorem table), so nothing in the tree was ever
       ;; walked wrong.  It bit only a user who TYPED `{x | p}', which the parser
       ;; has always accepted and the manual documents.  `validate-wff!' knew
       ;; COMP was a binder all along (wff.scm, "COMP bound var not symbol"),
       ;; which is what made the omission invisible: the form graded clean.
       ;;
       ;; The same one-symbol repair is at the corresponding label in
       ;; subst-free and alpha-equiv-under? below, in match-expr and
       ;; rewrite-expr (macetes.scm), and in replace-term
       ;; (primitive-inferences.scm) -- six sites, all of shape (HEAD var body).
       ((FORALL FORSOME IOTA COMP)
        (remove (cadr expr) (free-vars (caddr expr))))
       ;; (SPLICE binop elt-var rest-var template), the macete engine's variadic template (macetes.scm):
       ;; ELT-VAR is bound in TEMPLATE, REST-VAR is free, BINOP is a connective (2026-12-19).
       ((SPLICE)
        (if (and (list? expr) (= (length expr) 5) (symbol? (caddr expr)))
            (union-vars (free-vars (cadddr expr))
                        (remove (caddr expr) (free-vars (list-ref expr 4))))
            (fold-vars (map free-vars (cdr expr)))))
       ((SEP)
        (union-vars (free-vars (caddr expr))
                    (remove (cadr expr) (free-vars (cadddr expr)))))
       ((BIG-UNION)
        ;; (BIG-UNION z A body) — z bound in body, free in A
        (union-vars (free-vars (caddr expr))
                    (remove (cadr expr) (free-vars (cadddr expr)))))
       ((VNB-LAMBDA)
        ;; (VNB-LAMBDA bind-spec A body) — bind-spec hides its names in body,
        ;; but NOT in the domain A, which lies outside the binder's scope.
        ;; Exactly SEP's and BIG-UNION's shape, and for the same reason: the
        ;; term must DETERMINE its domain.  See docs/lambda-domain.md.
        (let ((bvars (vnb-lambda-bvars (cadr expr))))
          (union-vars (free-vars (caddr expr))
                      (fold-left (lambda (vs bv) (remove bv vs))
                                 (free-vars (cadddr expr))
                                 bvars))))
       ;; N-ary: CARTESIAN, LIST, UNION, INTERSECTION — union over all arguments
       ((CARTESIAN LIST UNION INTERSECTION)
        (fold-vars (map free-vars (cdr expr))))
       ;; NTH has NO special case, and the one it used to have was a kernel
       ;; defect.  It read "k is a number (no vars), recurse into e" and so
       ;; never visited the index -- but ENTRY(M,i,j) is literally
       ;; (NTH j (NTH i M)) with VARIABLE indices, and the primitive axiom
       ;; nth-in-range quantifies over the index it then places there.  The
       ;; index is an ordinary term position; NTH is a registered operator
       ;; head, so the general branch below does exactly the right thing.
       ;; Same repair in subst-free, alpha-equiv-under?, match-expr,
       ;; rewrite-subexpressions and replace-term.  (2026-08-04)
       (else
        ;; General compound (h arg ...).  A compound head is collected.
        ;; A symbol head is free iff it is NOT a registered constant: an
        ;; applied function variable (f x) has f free; an operator/accessor
        ;; application (MUL m), (succ n) does not.  The constant-head
        ;; registry breaks the case-fold tie between accessor `A` and a
        ;; bound variable `a`.
        (let ((h (car expr)))
          (fold-vars (cons (cond ((pair? h) (free-vars h))
                                 ((and (symbol? h) (not (constant-head? h)))
                                  (list h))
                                 (else '()))
                           (map free-vars (cdr expr))))))))
    (else '())))

;; free-vars, subst-free and alpha-equiv-under? are also tested BEHAVIOURALLY by
;; binder-walker-audit, head by head; the declaration is here so that a new head
;; is reported against them by name too.
(declare-binder-walker! 'free-vars '(FORALL FORSOME IOTA COMP SEP BIG-UNION VNB-LAMBDA))

(define (fold-vars var-lists)
  (if (null? var-lists)
      '()
      (union-vars (car var-lists) (fold-vars (cdr var-lists)))))

(define (union-vars xs ys)
  (cond ((null? xs) ys)
        ((member (car xs) ys) (union-vars (cdr xs) ys))
        (else (cons (car xs) (union-vars (cdr xs) ys)))))

(define (remove x lst)
  (filter (lambda (y) (not (eq? y x))) lst))

;;; -----------------------------------------------------------------------
;;; Constant-head registry
;;;
;;; A symbol at the head of a compound term (h arg ...) is either a
;;; CONSTANT -- a kernel operator, a structure accessor, a defined
;;; function/constant, a functoid, or a predicate -- or a VARIABLE: a
;;; function-valued bound variable applied to arguments.  subst-free and
;;; free-vars must tell them apart: a constant head is never a free
;;; variable and is never substituted; a variable head is both.
;;;
;;; Every constant head is registered here with a kind tag; any unregistered
;;; symbol is treated as a variable.  Populated at load time by: wff.scm
;;; (kernel operators), def-structure (accessors), add-definition!
;;; (defined functions), def-functoid (functoids), def-predicate.
;;;
;;; Because the reader case-folds symbols, a bound variable whose name
;;; coincides with a registered constant cannot be applied as a function
;;; (the head reads as the constant).  warn-binder-shadowing warns on that.
;;;
;;; kind in {operator accessor defined-fn functoid predicate}

(define *constant-registry* (make-equal-hash-table))
(define *theorem-table* (make-equal-hash-table))      ; name -> statement; filled by install-theorem! (macetes.scm)

;;; Every name BOUND by some already-installed formula, mapped to the first
;;; result that bound it.  Filled at install time (`note-installed-binders!',
;;; called from macetes.scm's install--grade!) and read by register-constant!
;;; immediately below.
(define *installed-binder-names* (make-equal-hash-table))

(define (note-installed-binders! thm-name e)
  (for-each (lambda (p)
              (unless (hash-table-ref/default *installed-binder-names* (car p) #f)
                (table-set! *installed-binder-names* (car p) thm-name)))
            (formula-binder-names e)))

;;; -----------------------------------------------------------------------
;;; WHAT A CONSTANT IS  (KREPAIR, 2026-12-15)
;;;
;;; An eigenvariable must be a VARIABLE.  Until this date the checkers of
;;; forall-intro, forsome-elim and big-union-mem-elim asked only that it be free
;;; nowhere in the context; a structure class name such as GROUP passed, so
;;;   |- s in group iff IS-GROUP(s)   gave   |- forall group. forall s. ...
;;; and FALSITY followed.  `constant-symbol?' is the one test, used by every
;;; checker, by the builders and by the binder gate.  S is a constant when
;;;   * it is reserved (a connective, a quantifier, TRUTH, FALSITY), or
;;;   * it is a registered head (*constant-registry*), or
;;;   * it is one of the class names the kernel rules themselves mention, or
;;;   * it occurs FREE in an installed statement, or in a functoid's body outside
;;;     its parameters (*installed-free-symbols*, filled by install-theorem! and
;;;     def-functoid, the only writers of the two tables).
;;; The last clause is the one that matters: outside the rules, the only facts
;;; about a name come from installed statements and functoid bodies, so a name
;;; that fails the test is one nothing has been assumed about.
;;;
;;; In other words: the defined constants, with their definitions, are IMPLICIT
;;; ASSUMPTIONS OF EVERY SEQUENT.  So a constant counts as free in the context of every
;;; sequent, and the eigenvariable condition (the variable is not free in the context)
;;; excludes it.  The builders of the direct inferences rename such a bound name, silently.
;;; The table only grows; a retraction leaves it alone (a name stays a constant).
(define *class-name-constants*
  '(NN ZZ QQ RR CC ORD SET EMPTY-SET POS-INF NEG-INF RR-STAR RR-POS-STAR))

;;; THE ARITHMETIC HEADS AND THEIR NUMBERS OF ARGUMENTS (2026-12-16).  An axiom or a notation line
;;; says what each means at these and at no others; `make-wff' refuses the rest, and the
;;; checkers do not compute with them:  (binplus 1 2 3)  was 6 to `ineq', by no axiom.
(define *arith-head-arities*
  '((+ 2 3 4 5) (* 2 3 4 5) (- 1 2) (binplus 2) (bintimes 2) (binneg 1)
    (abs 1) (min 2) (max 2) (succ 1) (succ_ORD 1)))
(define (arith-shape-ok? t)                 ; #t for every term with another head
  (let ((a (and (pair? t) (symbol? (car t)) (assq (car t) *arith-head-arities*))))
    (or (not a) (and (list? t) (memv (length (cdr t)) (cdr a)) #t))))

;;; The sum or product of two or more terms, in nodes of at most five, grouped from the left as
;;; the parser groups it:  (+ (+ a b c d e) f).  A difference of several: (- (- a b) c).
(define (arith-nary op xs)
  (let ((room (if (eq? op '-) 2 5)))
    (let loop ((xs xs))
      (if (<= (length xs) room)
          (cons op xs)
          (loop (cons (cons op (list-head xs room)) (list-tail xs room)))))))

(define *reserved-symbols*
  '(TRUTH FALSITY NOT AND OR IMPLIES IFF FORALL FORSOME))

(define *installed-free-symbols* (make-strong-eqv-hash-table))   ; symbol -> first owner

;;; Counts the events by which a symbol becomes a constant.  A deduction graph
;;; holds the value it was last checked at (deduction-graphs.scm).
(define *constant-generation* 0)

;;; The names those events made constant, newest first: (generation . name).  A proof that was
;;; begun before one of them may have used the name as a variable (deduction-graphs.scm).
(define *constant-log* '())

(define (note-new-constant! s)
  (set! *constant-generation* (+ *constant-generation* 1))
  (set! *constant-log* (cons (cons *constant-generation* s) *constant-log*)))

(define (constants-made-since generation)
  (let loop ((l *constant-log*) (acc '()))
    (if (or (null? l) (<= (car (car l)) generation))
        acc
        (loop (cdr l) (cons (cdr (car l)) acc)))))

;;; ALL OR NOTHING (2026-12-16).  A command that defines or installs writes many tables.  When it is
;;; refused, at whatever point, every table and list is put back as it was: a refused command leaves
;;; no licence, no statement, no view and no constant behind.  The commands are wrapped by `atomic' at
;;; the end of their files; the procedures below them write with table-set! and table-delete!.
;;; Inside such a command an error is raised, not printed and forgotten, so no step runs after it.
(define *undo-log* #f)                    ; inside a command: a list (how to undo) . (what to do at the end)
(define *undoable-variables* '())         ; ((get . set) ..), lists that are replaced, never changed in place
(define *after-undo* '())                 ; what is remembered about definitions is forgotten
(define (after-undo! thunk) (set! *after-undo* (cons thunk *after-undo*)))
(define *image-refused* #f)               ; set when an extension of the image stopped half-way (extend-band.scm)
(define (undoable-variable! get set)
  (set! *undoable-variables* (cons (cons get set) *undoable-variables*)))
;;; *constant-generation* only grows (2026-12-17).  Put back, it gave the next constant the number at
;;; which a proof begun inside the refused command was last tested, and that proof was not tested again.
(undoable-variable! (lambda () *constant-log*) (lambda (v) (set! *constant-log* v)))

(define (log-undo! thunk) (if *undo-log* (set-car! *undo-log* (cons thunk (car *undo-log*)))))
(define (log-table-entry! table key)
  (if *undo-log*
      (log-undo! (if (hash-table-contains? table key)
                     (let ((old (hash-table-ref/default table key #f))) (lambda () (hash-table-set! table key old)))
                     (lambda () (hash-table-delete! table key))))))
(define (table-set! table key value) (log-table-entry! table key) (hash-table-set! table key value))
(define (table-delete! table key) (log-table-entry! table key) (hash-table-delete! table key))

(define (after-command! thunk)            ; now, or when the command has succeeded
  (if *undo-log* (set-cdr! *undo-log* (cons thunk (cdr *undo-log*))) (thunk)))

;;; A command inside a command is put back by itself when it is refused (2026-12-17): the command around
;;; it may go on after the error, and at a breakpoint inside a command every command is an inner one.
(define (all-or-nothing thunk)
  (let* ((outer *undo-log*) (log (or outer (list '()))) (mark (car log)) (after (cdr log)) (open? #t)
         (guard *vnb-guard-active*)
         (saved (map (lambda (v) (cons (cdr v) ((car v)))) *undoable-variables*)))
    (define (close!)
      (set! open? #f)
      (set! *undo-log* outer)
      (if (not outer) (set! *vnb-guard-active* guard)))
    (define (undo!)
      (if (and open? (eq? *undo-log* log))
          (begin (set! *undo-log* #f)               ; what puts back is not recorded
                 (let loop ((l (car log)))
                   (if (not (eq? l mark)) (begin ((car l)) (loop (cdr l)))))
                 (set-car! log mark)
                 (set-cdr! log after)
                 (for-each (lambda (v) ((car v) (cdr v))) saved)
                 (for-each (lambda (t) (t)) *after-undo*)
                 (close!))))
    (if *image-refused*
        (error "This image is what a refused extension left (prover --extend-band); nothing can be installed in it.  Start again."))
    (set! *undo-log* log)
    (set! *vnb-guard-active* #t)
    (let ((result
           (dynamic-wind
            (lambda () #f)
            (lambda ()
              (let ((r (with-exception-handler
                        (lambda (e)
                          (if (and (condition? e) (not (condition/error? e)))
                              (raise-continuable e)
                              (begin (undo!) (raise e))))
                        thunk)))
                (close!)
                r))
            undo!)))                  ; left without an error and without an end
      (if (not outer) (for-each (lambda (t) (t)) (reverse (cdr log))))
      result)))

;;; WHAT IS CHECKED IS WHAT IS STORED (2026-12-17).  A caller keeps the list that it gave to a command,
;;; and `set-car!' on it would change an installed definition after its check.  So a command works on a
;;; copy from its first step on, and stores that copy.
(define (own-copy x)
  (cond ((pair? x) (cons (own-copy (car x)) (own-copy (cdr x))))
        ((functoid? x) (%make-functoid (functoid-kind x) (own-copy (functoid-bindings x)) (own-copy (functoid-body x))))
        (else x)))

;;; NOTHING IS INSTALLED IN A TRIAL (2026-12-17).  what-now, the preamble and others try a step on a scratch
;;; proof that begins at the focus, with its context.  An installing command in there changed the library for
;;; good, and a `qed' installed the scratch goal (attack 5, agent BB).  Every installing command is `atomic',
;;; so the test stands here.  *in-trial?* is set in interactive.scm, where *ps* is made.
(define *in-trial?* (lambda () #f))
(define (refuse-in-trial!)
  (if (*in-trial?*)
      (error (string-append "Not possible during a trial.  The current proof is a scratch copy made to try a step, and a trial"
                            " installs nothing, begins no proof and takes back no step.  If an error left you inside the"
                            " trial, go back to the top level first: type (restart 1) or Control-C Control-G."))))

(define (atomic command)
  (lambda args
    (refuse-in-trial!)
    (let ((own (map own-copy args)))
      (all-or-nothing (lambda () (apply command own))))))

;;; A MODE THAT LOOSENS A TEST ENDS WITH THE ERROR (2026-12-16).  After an error Scheme goes on at the
;;; prompt "2 error>", inside every fluid-let that was entered: the mode would hold for what the user
;;; types next.  So where a test is loosened for the time of a call, the old value is put back before
;;; the error is passed on.  A mode that a procedure needs is an argument of it where that is possible.
(define (with-mode get set! value thunk)
  (let ((old (get)))
    (dynamic-wind
     (lambda () (set! value))
     (lambda ()
       (with-exception-handler
        (lambda (e) (if (and (condition? e) (not (condition/error? e)))
                        (raise-continuable e)
                        (begin (set! old) (raise e))))
        thunk))
     (lambda () (set! old)))))

;;; The kind of S when it is a constant, else #f.
(define (constant-symbol? s)
  (and (symbol? s)
       (or (hash-table-ref/default *constant-registry* s #f)
           (and (memq s *class-name-constants*) 'class-name)
           (and (hash-table-ref/default *installed-free-symbols* s #f) 'installed-constant)
           (and (memq s *reserved-symbols*) 'reserved))))

;;; ONE NAME, ONE THING (2026-12-17).  A theorem named like a functoid or a structure hid the definition from
;;; every record, for the hash of a name was then that of the theorem (agent X).  So a theorem may not have
;;; the name of a constant, of any kind, and a name that names a theorem does not become a constant.
;;; The one exception is the statement that defines the name and is installed under it ( is-ring :
;;; forall s. IS-RING(s) iff ... ).  It is compared with the definition that was checked, not known by
;;; its mark.  The answer is a message, or #f.
(define (theorem-name-fault name formula)
  (and (symbol? name)
       (constant-symbol? name)
       (let* ((d (hash-table-ref/default *checked-definitions* name #f)) (own (and d (assq name d))))
         (not (and own (alpha-equiv? (cdr own) formula))))
       (string-append "`" (write-to-string name) "' is the name of a constant (" (write-to-string (constant-symbol? name))
                      "), and a theorem cannot have the same name.  Choose another name for the theorem.")))

(define (refuse-theorem-name! s)           ; S is about to become a constant
  (let ((f (and (symbol? s) (installed-statement s))))
    (if (and f (let* ((d (hash-table-ref/default *checked-definitions* s #f)) (own (and d (assq s d))))
                 (not (and own (alpha-equiv? (cdr own) f)))))
        (error (string-append "`" (write-to-string s) "' is the name of an installed theorem and cannot become a constant."
                              "  Choose another name for the constant.")))))

;;; THE CLOSURE RULE (the user, 2026-12-17; 2026-12-19: at the installing doors only).  The symbols free
;;; in FORMULA that are no constant: a constant is TRUTH, FALSITY, a name with a checked definition, or
;;; a constant of a kind other than `installed-constant' (registered, class name, reserved).  A symbol
;;; that is a constant only because an earlier installed statement had it free counts as free.
(define (closure-constant? s)
  (or (memq s '(TRUTH FALSITY))
      (and (hash-table-ref/default *checked-definitions* s #f) #t)
      (let ((k (constant-symbol? s))) (and k (not (eq? k 'installed-constant))))))
(define (closure-free-symbols formula)
  (filter (lambda (s) (not (closure-constant? s))) (free-vars formula)))

;;; FORMULA is being installed as OWNER: its free symbols are constants from now on.
(define (note-installed-free-symbols! owner formula)
  (for-each
   (lambda (s)
     (if (not (hash-table-ref/default *installed-free-symbols* s #f))
         (begin
           (refuse-theorem-name! s)
           (if (not (constant-symbol? s))         ; that S is bound nowhere: bound-name-fault
               (note-new-constant! s))
           (table-set! *installed-free-symbols* s owner))))
   (free-vars formula)))

;;; THE CHECK OF A DEFINITION (2026-12-15).  Asked by every defining command before it writes
;;; anything.  FORMULAS is the list of (theorem-name . formula) the command would install,
;;; NAMES the names it gives a meaning to, NEW-KNOWN further names it introduces itself (the
;;; slots of a structure).  Refused:
;;;   a name that already means something: defined, or mentioned by an installed statement or a
;;;     functoid body, or a class constant (a head registered beforehand, by a table, is free to
;;;     be defined once); or a theorem name that already states something else;
;;;   a symbol free in a formula that is neither a constant nor introduced here -- a free
;;;     variable: `k3p(x) iff y = 0' gives a predicate that depends on y;
;;;   unless RECURSIVE?, one of NAMES in the defining side of an equation or equivalence:
;;;     `k3r(x) iff not k3r(x)' is FALSITY;
;;;   a parameter named twice.
;;; RECURSIVE? is #f ; #t for the recursion commands, which check their base themselves ;
;;; 'class-axiom when the second formula is the class axiom of a structure ; 'checked when the caller has asked.
;;; The same definition given twice (a reloaded file) is accepted: nothing changes.
;;; What a characterization says beyond that -- existence, uniqueness -- is the user's
;;; responsibility, as def-constant says.
(define (definition-fault! who name reason)
  (error (string-append who ": `" (write-to-string name) "' " reason)))

(define (installed-statement name) (hash-table-ref/default *theorem-table* name #f))

(define (formula-mentions? s e)
  (cond ((symbol? e) (eq? s e))
        ((functoid? e)
         (or (formula-mentions? s (functoid-body e))
             (any (lambda (b) (formula-mentions? s (cdr b))) (functoid-bindings e))))
        ((pair? e) (or (formula-mentions? s (car e)) (formula-mentions? s (cdr e))))
        (else #f)))

;;; The defining side of  forall.. H => .. (lhs = rhs), == or iff ; #f for any other formula.
(define (definition-body f)
  (cond ((and (pair? f) (memq (car f) '(FORALL IMPLIES)) (= (length f) 3)) (definition-body (caddr f)))
        ((and (pair? f) (memq (car f) '(= == IFF)) (= (length f) 3)) (caddr f))
        (else #f)))

;;; Every symbol an installed statement or functoid body mentions -> the first that does.
(define *mentioned-symbols* (make-strong-eqv-hash-table))

(define (note-mentioned-symbols! owner e)
  (cond ((symbol? e)
         (if (not (hash-table-ref/default *mentioned-symbols* e #f))
             (table-set! *mentioned-symbols* e owner)))
        ((functoid? e) (note-mentioned-symbols! owner (functoid-body e))
                       (note-mentioned-symbols! owner (functoid-bindings e)))
        ((pair? e) (note-mentioned-symbols! owner (car e)) (note-mentioned-symbols! owner (cdr e)))))

;;; THE DEFINITIONS THE CHECKERS COMPUTE WITH (2026-12-16).  Some heads that a checker reads by name are
;;; defined in files of the library: INTERVAL is taken for a set, POS-RR t for "t is real",
;;; IS-COMMUTATIVE-RING R opens the ring calculator.  The checker is right about the definition it was
;;; written for and no other.  So such a head can be given that definition only: (NAME HASH), HASH of
;;; its axioms.  With them every defined head that those definitions mention.  The list is computed
;;; from the checkers' source by `interpreted-definitions-now' (rule-checkers-oracle.scm); the load
;;; stops when it differs from this one.
(define *interpreted-definitions*
  '((/ "3615562e5a796ff5c2e5faf620be13ed")
    (< "b2383640259e5c5e4b00c824f7a9d641")
    (bijection "c7081743cdd21d631c25986cf6fde3c5")
    (binneg "de0f36dd0a2dcb5ce7c49e6f807082b2")
    (binplus "83e024bdadb2eded47938dda60dd65ba")
    (bintimes "5ac670f74b570058c9d87f6a8081f705")
    (commutative-ring "717c09cfa6d9931eb75c1015c4ff365c")
    (difference "daf68fbae7ec7f860ac94e617cf48f0b")
    (has-inverses "94cb67db2fdb19de2f8f45aaca50de54")
    (imag-part "095df02ef4bd24d705bab72564299503")
    (image "ec55879cb51058f0f95640c03d99000c")
    (injection "5e28e14bd01277789240609b596acf52")
    (interval "6893d764f3ec333e2518f40d895a263c")
    (is-associative "b1c229ca1f87f0a3023bc8c43cc3d73b")
    (is-commutative "77f05d3e1b3575d6e07ee90314a41cac")
    (is-commutative-ring "717c09cfa6d9931eb75c1015c4ff365c")
    (is-distributive "b493b06c5128cacf11b9722ed33ce3b3")
    (is-identity "355def59d83360a28f24689eeec8b443")
    (is-ring "9130f8252cba38cc04c1bd148e206cdb")
    (magnitude "d8c3dcfa8c477400690a2790f921a2ae")
    (matrix "d646cdfccae6d1f3cf1b711f27000a73")
    (pos-rr "7c9776cc3ce48d137a0c2e8277d418e5")
    (pred "1d6d42c208a9b08911b06d25417fc452")
    (real-part "4457826a8bd9d4d2f4fc3f24be7fa71b")
    (ring "9130f8252cba38cc04c1bd148e206cdb")
    (rr-pos-star "d13a73e7aa5dff13d6cc0fb590b9a4c2")
    (rr-star "f1d622b849f2727114580246b9de87fc")
    (singleton "918ef2265941f7d3c9e08ecf771885bd")
    (sqn "50d8cd02bed62e23d2cf58ad9df0f606")
    (sqrt "73088bef54b19ed82abf33e7158e7be5")))
(define (check-interpreted-definition! who names formulas)
  (for-each
   (lambda (n)
     (let ((e (assq n *interpreted-definitions*)))
       (if (and e (not (equal? (cadr e) (definition-text-hash formulas))))
           (definition-fault! who n
             (string-append "is a name that a checker of the kernel reads, by its definition in the library; it can have no other."
                            "  Choose another name.  (When the library's definition itself is to change, the checkers that read"
                            " the name are to be read again first, and then the list *interpreted-definitions* is renewed.)")))))
   names))

;;; Heads that a calculator or the syntax gives a meaning and that no statement of the library
;;; mentions: to define one would be a second meaning.
(define *language-heads* '(> >= sin cos exp ^ COMP apply-functoid))

(define (symbol-in-use n)                 ; -> what uses it, or #f
  (cond ((hash-table-ref/default *mentioned-symbols* n #f))
        ((or (memq n *class-name-constants*) (memq n *reserved-symbols*) (memq n *language-heads*))
         'the-language)
        ((hash-table-ref/default *functoid-registry* n #f) n)
        ((installed-statement n) n)
        ((assq n (library-definitions *library*)) n)
        (else #f)))

;;; A definition that passes gets the licence to be called one (library.scm, mark-licensed?).
(define (check-definition! who names formulas new-known recursive?)
  (check-definition--ask! who names formulas new-known recursive?)
  (grant-definition! names formulas))

;;; WHAT WAS DEFINED, name -> ((AXIOM . FORMULA) ..): all the axioms of its definition (2026-12-16).
;;; Written when every check has passed.  "The same definition given twice" is judged by it: an
;;; asserted statement of the same text is not a definition, and one axiom of a recursion is not the
;;; recursion.  And a definition whose statement is gone or overwritten is LOST: its constant is then
;;; taken as impredicative (pi--via-head-offender, rcs--offender).
(define *checked-definitions* (make-equal-hash-table))
(define *functoid-registry* (make-equal-hash-table))      ; filled by def-functoid (structures.scm); the notations of the base ask it

(define (grant-definition! names formulas)
  (check-interpreted-definition! "definition" names formulas)
  (for-each (lambda (ax) (license-mark! (car ax) 'definitional (cdr ax))) formulas)
  (for-each (lambda (n) (table-set! *checked-definitions* n formulas)) names))

(define (definition-axiom-stands? ax)
  (let ((f (installed-statement (car ax))))
    (and f (alpha-equiv? f (cdr ax)) (eq? (provenance-of (car ax)) 'definitional))))

(define (same-definition? names formulas)
  (and (pair? formulas)
       (every (lambda (n)
                (let ((old (hash-table-ref/default *checked-definitions* n #f)))
                  (and old (= (length old) (length formulas))
                       (every (lambda (ax) (let ((o (assq (car ax) old))) (and o (alpha-equiv? (cdr o) (cdr ax)))))
                              formulas))))
              names)
       (every definition-axiom-stands? formulas)))

;;; THE SAME TEXT GIVEN AGAIN after its statement was retracted (2026-12-16): every statement of the
;;; definition that was checked under these names, up to bound names, and no other statement has taken
;;; their place.  The constant keeps its meaning, so what was proved of it stays true.  All the checks
;;; of a new definition are made again except "the name is in use".
(define (returning-definition? names formulas)
  (and (pair? formulas)
       (every (lambda (n)
                (let ((old (hash-table-ref/default *checked-definitions* n #f)))
                  (and old (= (length old) (length formulas))
                       (every (lambda (ax) (let ((o (assq (car ax) old))) (and o (alpha-equiv? (cdr o) (cdr ax)))))
                              formulas))))
              names)
       (every (lambda (ax) (or (not (installed-statement (car ax))) (definition-axiom-stands? ax))) formulas)))

;;; Set by extend-band.scm while it loads a file again: a procedure that frees a name whose definition
;;; has changed, when nothing mentions the name any more.  Whatever it does, the test "is in use"
;;; below is made after it.
(define *definition-release-hook* #f)

(define (lost-definition? h)
  (let ((old (hash-table-ref/default *checked-definitions* h #f)))
    (and old (not (hash-table-ref/default *functoid-registry* h #f))
         (not (every definition-axiom-stands? old)))))

(define (check-definition--ask! who names formulas new-known recursive?)
  (define (installed ax) (installed-statement (car ax)))
  (if (not (or (eq? recursive? 'checked)
               (same-definition? names formulas)))
      (begin
        (if (and *definition-release-hook* (not (returning-definition? names formulas)))
            (for-each (lambda (n) (if (symbol-in-use n) (*definition-release-hook* n))) names))
        (for-each (lambda (ax)           ; a string or a bare symbol is no formula (macetes.scm)
                    (let ((why (and (or (not (string=? who "def-functoid"))   ; its body may be a formula
                                        (statement-fault (equation->iff (cdr ax)) names))
                                    (statement-fault (cdr ax) names))))
                      (if why (error (string-append who ": " (statement-fault-message (car ax) why))))
                      (let ((b (and (not (string=? who "def-functoid"))     ; it asks for itself
                                    (bound-name-fault (cdr ax) (append names new-known)))))
                        (if b (error (string-append who ": `" (write-to-string (car ax)) "' is refused.  " b))))))
                  formulas)
        (for-each (lambda (n)
                    (let ((used (and (not (returning-definition? names formulas)) (symbol-in-use n))))
                      (if used
                          (definition-fault! who n
                            (string-append "is already in use, by `" (write-to-string used)
                                           "'; a definition needs a new name")))))
                  names)
        (for-each
         (lambda (ax)
           (let loop ((f (cdr ax)) (seen '()))
             (if (and (pair? f) (eq? (car f) 'FORALL) (= (length f) 3))
                 (if (memq (cadr f) seen)
                     (definition-fault! who (car names)
                       (string-append "has the parameter `" (write-to-string (cadr f)) "' twice"))
                     (loop (caddr f) (cons (cadr f) seen)))))
           (if (and (installed ax) (not (memq (car ax) names)))
               (definition-fault! who (car ax) "already names another installed statement"))
           (for-each (lambda (v)
                       (if (not (or (memq v names) (memq v new-known) (constant-symbol? v)))
                           (definition-fault! who (car names)
                             (string-append "is defined with the free variable `" (write-to-string v) "'"))))
                     (free-vars (cdr ax)))
           (let ((body (definition-body (cdr ax))))
             (if (and body
                      (or (not recursive?)
                          (and (eq? recursive? 'class-axiom) (eq? ax (car formulas)))))
                 (for-each (lambda (n)
                             (if (formula-mentions? n body)
                                 (definition-fault! who n "occurs in its own definition")))
                           names))))
         formulas))))

;;; Does E apply the symbol S, free, at the head of a compound term?
(define (applied-free? s e)
  (let walk ((e e))
    (cond
      ((functoid? e)
       (or (any (lambda (b) (walk (cdr b))) (functoid-bindings e))
           (and (not (assq s (functoid-bindings e))) (walk (functoid-body e)))))
      ((not (pair? e)) #f)
      (else
       (case (and (symbol? (car e)) (binder-shape (car e)))
         ((simple) (and (not (eq? s (cadr e))) (walk (caddr e))))
         ((domain) (or (walk (caddr e)) (and (not (eq? s (cadr e))) (walk (cadddr e)))))
         ((lambda) (or (walk (caddr e))
                       (and (not (memq s (vnb-lambda-bvars (cadr e)))) (walk (cadddr e)))))
         (else (or (eq? s (car e)) (any walk e))))))))

;;; Registering a head that some INSTALLED formula already uses as a bound
;;; variable is the case-fold collision seen from the other side, and it is the
;;; side no gate reported in time.
;;;
;;; `constant-binder-audit' (macetes.scm) sweeps the whole theorem table and is
;;; FATAL -- but it runs at the END of the load, so when `DEG' was registered on
;;; 2026-08-21 by structure-library/poly-degree.scm (load.scm:1023), the `deg'
;;; bound in is-euclidean-ring-def (installed 600 files earlier) began reading as
;;; that constant, and what showed up FIRST was an unrelated proof in
;;; euclidean-ideal-generator-proof.scm failing with "antecedent-inference:
;;; cannot decompose", aborting the load and taking the rest of the library with
;;; it -- 691 lines of log instead of 1187, with the actual cause never printed.
;;; The head registry is scope-blind by design (`free-vars' and `subst-free'
;;; consult it, they do not consult a scope), so the collision is real; only the
;;; REPORTING was late.
;;;
;;; REFUSED since 2026-12-15 (the user's decision; warn-only before): the end-of-load
;;; sweep never ran on a definition typed in a session, and the collision is unsound.
;;; The definitional commands ask `refuse-bound-name!' before they write anything, so a
;;; refusal leaves every table as it was.
(define (refuse-bound-name! sym)
  (let ((m (open-proof-fault sym))) (if m (error m)))
  (if (and (symbol? sym) (not (hash-table-ref/default *constant-registry* sym #f)))
      (let ((owner (hash-table-ref/default *installed-binder-names* sym #f)))
        (if owner
            (definition-fault! "register-constant!" sym (string-append
                    "is the name of a bound variable in the installed `" (write-to-string owner) "'.  "
                    *bound-name-reason* ".  Where the statement applies that variable, as in "
                    (string-upcase (symbol->string sym)) "(x), the program would read the new constant.  Choose another name"
                    " for the constant, or rename the bound variable in `" (write-to-string owner) "'."))))))

;;; What a person reads whose formula E binds the constant V.  The name proposed is free,
;;; occurs nowhere in E and passes the gate itself.
(define (bound-constant-message v e)
  (define (occurs? s e)
    (cond ((symbol? e) (eq? s e))
          ((functoid? e) (or (any (lambda (b) (or (eq? s (car b)) (occurs? s (cdr b)))) (functoid-bindings e))
                             (occurs? s (functoid-body e))))
          ((pair? e) (or (occurs? s (car e)) (occurs? s (cdr e))))
          (else #f)))
  (define (applied? e)                    ; V at the head of an application, bound or not
    (cond ((functoid? e) (or (any (lambda (b) (applied? (cdr b))) (functoid-bindings e)) (applied? (functoid-body e))))
          ((pair? e) (or (eq? (car e) v) (any applied? e)))
          (else #f)))
  (let loop ((n 1))
    (let ((c (symbol-append v '_ (string->symbol (number->string n)))))
      (if (or (constant-symbol? c) (occurs? c e))
          (loop (+ n 1))
          (string-append
           "The bound variable " (string-upcase (symbol->string v)) " has the name of a constant.  "
           *bound-name-reason*
           (if (applied? e)
               (string-append ": the formula may not say what you meant, and the program would read "
                              (string-upcase (symbol->string v)) "(x) as the constant")
               ", and the formula may not say what you meant")
           ".  Choose another name, for example "
           (symbol->string c) ".")))))

(define *bound-name-reason*
  (string-append "This is not a logical error: a bound variable may have any name.  It is refused to prevent "
                 "confusion, since upper and lower case are the same here"))

;;; WHERE A FORMULA ENTERS (2026-12-15).  The readers of a head (`free-vars', `subst-free',
;;; `alpha-equiv?', `formula-hash', `formula-canon') take a registered constant for that
;;; constant, whatever binds its name.  They are right because no formula that binds a
;;; constant gets in.  This is the test at the entries: a message, or #f.  Besides a binder
;;; named like a constant it finds the REVERSE order: a formula that would make a constant of
;;; a name bound in it or in an installed statement, as a name it defines (NAMES) or as a free
;;; name, which no `register-constant!' sees.
(define (bound-name-fault formula names)
  (let ((hits (wff-constant-binders formula))
        (own (map car (formula-binder-names formula))))
    (define (why-free s where)
      (string-append "The name " (string-upcase (symbol->string s)) " is free in the formula, so it would become a constant, and "
                     where ".  " *bound-name-reason* ".  Choose another name for one of them."))
    (define (first-of f xs)                  ; the first message; `any' here returns #t, not the value
      (cond ((null? xs) #f) ((f (car xs)) => (lambda (m) m)) (else (first-of f (cdr xs)))))
    (or (and (pair? hits) (bound-constant-message (cadr (car hits)) formula))
        (first-of (lambda (s) (and (memq s own) (why-free s "the same formula binds a variable of that name"))) names)
        (first-of (lambda (s)
               (and (not (constant-symbol? s)) (not (memq s names))
                    (if (memq s own)
                        (why-free s "the same formula binds a variable of that name")
                        (let ((b (hash-table-ref/default *installed-binder-names* s #f)))
                          (and b (why-free s (string-append "the installed `" (write-to-string b)
                                                            "' binds a variable of that name")))))))
             (free-vars formula))
        (first-of (lambda (s) (and (not (memq s names)) (open-proof-fault s))) (free-vars formula)))))

;;; THE OPEN PROOF (2026-12-16).  A name that is free in any sequent of the current proof, or is one
;;; of its eigenvariables, or is bound in its statement, may not become a constant of any kind before
;;; that proof is installed or dropped.
;;; interactive.scm, which holds the current proof, sets the procedure: a name -> the statement
;;; being proved, as a string, or #f.  Soundness does not rest on it: every proof, the current one
;;; or one set aside, is stopped by dg-recheck-eigenvariables! at its next inference and at its qed.
(define *open-proof-statement-using* (lambda (sym) #f))

(define (open-proof-fault sym)            ; -> a message, or #f
  (let ((goal (and (symbol? sym) (not (constant-symbol? sym)) (*open-proof-statement-using* sym))))
    (and goal
         (string-append "`" (symbol->string sym) "' cannot become a constant now: it is a variable of the proof that is open, of  "
                        goal "  A definition is an implicit assumption of every sequent, so the variable would become free in the"
                        " context.  Choose another name for the constant, or drop the proof with (drop-proof)."))))

;;; THE KIND OF A CONSTANT (2026-12-16).  The kernel reads one thing off the kind: a term headed by
;;; an `accessor' is NTH of its argument, hence a set or nothing.  So an accessor stays one, nothing
;;; else becomes one, and the same for a functoid.  Between the other kinds (a predicate is registered
;;; as operator and as defined symbol) the first stays; none of them claims anything.
;;; The reader and the operator table fold case: names that differ only in case are one name, so
;;; a constant is registered in lower case, or not at all.
;;; The base names SIZE, MATMUL, .. as operators before def-functoid defines them.  Nothing was
;;; proved of such a name while no statement mentions it; an open proof that does is stopped by its
;;; own recheck, for the name then counts as a new constant.
(define (unused-operator? sym old kind)
  (and (memq old '(operator primitive)) (eq? kind 'functoid)       ; `primitive': notation! came first
       (not (hash-table-ref/default *mentioned-symbols* sym #f))))

(define (refuse-constant-kind! sym kind)
  (if (symbol? sym)
      (let ((old (hash-table-ref/default *constant-registry* sym #f))
            (low (string->symbol (string-downcase (symbol->string sym)))))
        (if (not (eq? sym low))
            (error (string-append "The constant `" (write-to-string sym) "' is not written in lower case.  The prover reads"
                                  " names without regard to case, so it would be confused with `"
                                  (symbol->string low) "'.  Choose a name in lower case.")))
        (if (and old (not (eq? old kind))
                 (or (memq old '(accessor functoid)) (memq kind '(accessor functoid)))
                 (not (unused-operator? sym old kind)))
            (error (string-append "`" (symbol->string sym) "' is already a constant of the kind `" (symbol->string old)
                                  "' and cannot become one of the kind `" (write-to-string kind)
                                  "': what was proved of it was proved of that kind.  Choose another name."))))))

(define (register-constant! sym kind)
  (refuse-bound-name! sym)
  (refuse-constant-kind! sym kind)
  (refuse-theorem-name! sym)
  (when (symbol? sym)
    (if (not (hash-table-ref/default *constant-registry* sym #f))
        (note-new-constant! sym))
    (if (and (eq? kind 'functoid) (memq (hash-table-ref/default *constant-registry* sym #f) '(operator primitive)))
        (begin (note-new-constant! sym) (table-set! *constant-registry* sym 'functoid)))
    (if (not (hash-table-ref/default *constant-registry* sym #f))     ; the first kind stays
        (table-set! *constant-registry* sym kind)))
  sym)
(set! register-constant! (atomic register-constant!))

;;; Returns the kind of sym if it is a registered constant head, else #f.
(define (constant-head? sym)
  (and (symbol? sym)
       (hash-table-ref/default *constant-registry* sym #f)))

;;; -----------------------------------------------------------------------
;;; Substitution
;;;
;;; TWO PRIMITIVES, AND THE SECOND IS NOT THE FIRST ITERATED.
;;;
;;;   subst-free  x t e          -- one variable
;;;   subst-free* ((x . t) ...) e -- MANY variables, SIMULTANEOUSLY
;;;
;;; Applying a binding list with a fold of subst-free is WRONG, and wrong
;;; silently: each substitution exposes whatever it just substituted IN to every
;;; later binding.  Unfolding SPANS -- whose definition has parameters
;;; (md n u sm) -- at
;;;     SPANS(md, k, w, INTERSECTION(sm, SPAN(md, n, BLOCK(u, n, 1))))
;;; binds sm to a term that mentions the CALLER's own `n' and `u'; the pending
;;; n := k and u := w bindings then rewrote them, turning the assumption into one
;;; about SPAN(md, k, BLOCK(w, k, 1)).  No error, no warning: just a different
;;; theorem.  It is latent until an argument term mentions a variable named like
;;; a parameter of the definition being unfolded -- which is exactly what a
;;; recursive construction (a span of a truncation of u) does.
;;;
;;; Every multi-binding substitution in the tree goes through `subst-free*':
;;; macetes.scm (apply-subst -- the macete rewriter), interactive.scm
;;; (bc*--apply-subst -- the bc* closer), suggest.scm (wbc--subst-all).
;;; Iterating subst-free is legitimate ONLY when peeling nested quantifiers one
;;; at a time (proof-commands.scm's cmd-fact, minimize.scm's mz--type-at!),
;;; where each substitution happens under the binders that remain -- there the
;;; later variables are still BOUND, not free, so there is nothing to capture.

(define (subst-free* bindings expr)
  (if (null? bindings)
      expr
      ;; Stage through fresh symbols: nothing a binding substitutes in can be
      ;; seen by another binding, so the result does not depend on the order.
      (let ((tmps (map (lambda (b) (generate-uninterned-symbol 'subst-arg)) bindings)))
        (let stage ((bs bindings) (ts tmps) (e expr))          ; var -> fresh
          (if (null? bs)
              (let fill ((bs bindings) (ts tmps) (e e))        ; fresh -> term
                (if (null? bs)
                    e
                    (fill (cdr bs) (cdr ts) (subst-free (car ts) (cdar bs) e))))
              (stage (cdr bs) (cdr ts) (subst-free (caar bs) (car ts) e)))))))

(define (subst-free x replacement expr)
  (cond
    ((symbol? expr)
     (if (eq? expr x) replacement expr))
    ((number? expr) expr)
    ((eq? expr 'TRUTH)   'TRUTH)
    ((eq? expr 'FALSITY) 'FALSITY)
    ((functoid? expr)
     (let* ((bindings (functoid-bindings expr))
            (bvars    (map car bindings))
            ;; Always substitute x in domain expressions (outer scope)
            (new-doms (map (lambda (b)
                             (cons (car b) (subst-free x replacement (cdr b))))
                           bindings)))
       (if (member x bvars)
           ;; x is bound: leave body alone
           (make-functoid (functoid-kind expr) new-doms (functoid-body expr))
           ;; x is free in body: rename any bvar that occurs free in replacement
           (let* ((repl-fvs  (free-vars replacement))
                  (fresh-map (filter (lambda (x) x)
                               (map (lambda (bv)
                                      (and (member bv repl-fvs)
                                           (cons bv (fresh-var bv (functoid-body expr) replacement (cons 'LIST bvars)))))
                                    bvars)))
                  ;; Rename captures in body
                  (body* (fold-left (lambda (b pair)
                                      (subst-free (car pair) (cdr pair) b))
                                    (functoid-body expr)
                                    fresh-map))
                  ;; Update bvars to their possibly-renamed versions
                  (new-bvars (map (lambda (bv)
                                    (let ((r (assq bv fresh-map)))
                                      (if r (cdr r) bv)))
                                  bvars))
                  (new-body  (subst-free x replacement body*)))
             (make-functoid (functoid-kind expr)
                            (map cons new-bvars (map cdr new-doms))
                            new-body)))))
    ((pair? expr)
     (case (car expr)
       ((NOT CHOICE TUPLES MAKE-SET LENGTH)
        (list (car expr) (subst-free x replacement (cadr expr))))
       ((POWER)
        ;; arity 2 = power set, arity 3 = exponentiation; recurse into all args
        (cons (car expr)
              (map (lambda (a) (subst-free x replacement a)) (cdr expr))))
       ((IF)
        ;; (IF p a b) — non-binding; recurse into condition and both branches
        (cons 'IF (map (lambda (a) (subst-free x replacement a)) (cdr expr))))
       ((AND OR IMPLIES IFF = == IN COMPLEMENT-IN)
        (list (car expr)
              (subst-free x replacement (cadr expr))
              (subst-free x replacement (caddr expr))))
       ((FUN)
        ;; arity 2: (FUN A); arity 3: (FUN A B); recurse into all args
        (cons (car expr)
              (map (lambda (a) (subst-free x replacement a)) (cdr expr))))
       ((FORALL FORSOME IOTA COMP)
        (let ((bv   (cadr expr))
              (body (caddr expr)))
          (cond
            ((eq? bv x) expr)
            ((member bv (free-vars replacement))
             (let ((fresh (fresh-var bv body replacement)))
               (list (car expr) fresh
                     (subst-free x replacement (subst-free bv fresh body)))))
            (else
             (list (car expr) bv (subst-free x replacement body))))))
       ((SEP)
        (let ((bv (cadr expr)) (a (caddr expr)) (p (cadddr expr)))
          (cond
            ((eq? bv x)
             `(SEP ,bv ,(subst-free x replacement a) ,p))
            ((member bv (free-vars replacement))
             (let ((fresh (fresh-var bv p replacement)))
               `(SEP ,fresh
                     ,(subst-free x replacement a)
                     ,(subst-free x replacement (subst-free bv fresh p)))))
            (else
             `(SEP ,bv
                   ,(subst-free x replacement a)
                   ,(subst-free x replacement p))))))
       ((BIG-UNION)
        ;; (BIG-UNION z A body) — z bound in body, free in A.  Mirrors SEP.
        (let ((bv (cadr expr)) (a (caddr expr)) (body (cadddr expr)))
          (cond
            ((eq? bv x)
             `(BIG-UNION ,bv ,(subst-free x replacement a) ,body))
            ((member bv (free-vars replacement))
             (let ((fresh (fresh-var bv body replacement)))
               `(BIG-UNION ,fresh
                           ,(subst-free x replacement a)
                           ,(subst-free x replacement (subst-free bv fresh body)))))
            (else
             `(BIG-UNION ,bv
                         ,(subst-free x replacement a)
                         ,(subst-free x replacement body))))))
       ((VNB-LAMBDA)
        ;; (VNB-LAMBDA bind-spec A body); rename clashing bvars to avoid
        ;; capture in the BODY.  The domain A is outside the binder's scope, so
        ;; x is substituted there unconditionally -- including when x is one of
        ;; the bound variables, exactly as SEP and BIG-UNION do for their A.
        (let* ((bind-spec (cadr expr))
               (dom       (caddr expr))
               (body      (cadddr expr))
               (bvars     (vnb-lambda-bvars bind-spec)))
          (cond
            ((member x bvars)                  ; bound in body, still free in A
             (list 'VNB-LAMBDA bind-spec (subst-free x replacement dom) body))
            (else
             (let* ((repl-fvs  (free-vars replacement))
                    (clashing  (filter (lambda (bv) (member bv repl-fvs)) bvars))
                    ;; ... and differ from the other names of the binder (2026-12-16)
                    (rename    (map (lambda (bv) (cons bv (fresh-var bv body replacement (cons 'LIST bvars))))
                                    clashing))
                    (body*     (fold-left (lambda (b pair)
                                            (subst-free (car pair) (cdr pair) b))
                                          body rename))
                    (new-bvars (map (lambda (bv)
                                      (let ((r (assq bv rename)))
                                        (if r (cdr r) bv)))
                                    bvars))
                    (new-bind  (if (symbol? bind-spec)
                                   (car new-bvars)
                                   (cons 'LIST new-bvars))))
               (list 'VNB-LAMBDA new-bind
                     (subst-free x replacement dom)
                     (subst-free x replacement body*)))))))
       ;; N-ary: recurse into every argument
       ((CARTESIAN LIST UNION INTERSECTION)
        (cons (car expr)
              (map (lambda (arg) (subst-free x replacement arg)) (cdr expr))))
       ;; NTH: no special case -- the index is substituted into like any other
       ;; argument.  See the comment at free-vars.
       (else
        ;; General compound (h arg ...).  A compound head is substituted
        ;; into so ((MUL m) a b) instantiates `m`.  A symbol head is
        ;; substituted iff it is the variable x AND not a registered
        ;; constant: an applied function variable (x arg) becomes
        ;; (replacement arg); an operator/accessor head (MUL m), (CARR m) is
        ;; passed through.  The registry breaks the accessor/variable
        ;; case-fold tie.
        (let ((h (car expr)))
          (cons (cond ((pair? h) (subst-free x replacement h))
                      ((and (symbol? h) (eq? h x) (not (constant-head? h)))
                       replacement)
                      (else h))
                (map (lambda (arg) (subst-free x replacement arg))
                     (cdr expr)))))))
    (else expr)))

;;; (REVIEW.md G-8) MONOTONICITY INVARIANT for *fresh-counter*:
;;; The counter is incremented on every call and is NEVER reset.  This
;;; monotonicity is the implicit safety net behind S-6/S-14: even if a
;;; caller forgets to pass an avoid-expr, the counter alone makes
;;; cross-call name reuse vanishingly unlikely.  Snapshot/restore
;;; testing fixtures, REPL state resets, or any code that rolls the
;;; counter backwards would break this guarantee silently.  Do NOT
;;; reset it under any circumstance.
(define *fresh-counter* 0)

;;; THE MINT LOG -- every name `fresh-var' actually hands out, newest first.
;;;
;;; It exists so an emitted proof page can name an eigenvariable by its
;;; PROVENANCE ("the variable step 47 minted") instead of by the literal
;;; `n_1788'.  A literal is meaningless on a page: the counter above is a
;;; monotone global that must never be reset, so the same proof in another
;;; session mints `n_2431' and every reference to `n_1788' dangles.  That single
;;; defect is 304 of the 315 proofs whose page did not re-run (page-audit.scm).
;;;
;;; Deliberately the NAMES and not the counter interval.  The interval [lo,hi)
;;; does identify the minting step by arithmetic -- the counter only rises --
;;; but it cannot recover the names, because the hint is the caller's and is
;;; nowhere in the counter.  One cons per mint buys both.
;;;
;;; Append-only, and never reset here: a caller takes a MARK (a pointer into the
;;; list) and reads the delta, which cannot disturb the monotonicity invariant.
(define *fresh-log* '())

;;; The names minted since MARK, in mint order (oldest first).
(define (fresh-log-since mark)
  (let loop ((l *fresh-log*) (acc '()))
    (if (or (null? l) (eq? l mark)) acc (loop (cdr l) (cons (car l) acc)))))

;;; (fresh-var hint . avoid-exprs)
;;;   Returns a fresh symbol whose name is `<hint>_<n>` where n is taken from
;;;   the global counter (which always advances).  The candidate is rejected
;;;   if it appears in (free-vars e) for ANY expression e in avoid-exprs.
;;;   Pass every expression that the fresh name must not collide with —
;;;   typically the body, plus the substitution's replacement (subst-free) or
;;;   the surrounding sequent's assumptions and goal (eigenvariable rules).
;;;
;;;   The global counter is monotonic and is the *only* defense against
;;;   accidental name re-use across calls; do NOT reset it.

;;; A fresh variable that keeps the HINT ITSELF when nothing forbids it.
;;;
;;; `fresh-var' always appends `_N', which is right for a variable nobody will
;;; ever type -- and wrong for one a reader has to look at all day.  A
;;; destructuring binder over METRIC-SPACE produced `t_1368', and the user's
;;; objection was exactly that: "there should be a way of manually changing them
;;; to some non-conflicting and more mellifluous name."
;;;
;;; So: try the bare hint first.  It is refused if it is free in anything we
;;; were told to avoid, or if it is a CONSTANT (`constant-symbol?') -- a binder named like
;;; an accessor reads as the constant in head position, scope-blind, which is
;;; what `constant-binder-audit' exists to make a hard load failure.  Falling
;;; back to `fresh-var' then gives the old numbered form, so this can only
;;; improve a name, never break one.
(define (fresh-var/bare hint . avoid-exprs)
  (let ((forbidden (apply append (map free-vars avoid-exprs))))
    (if (and (symbol? hint)
             (not (member hint forbidden))
             (not (constant-symbol? hint)))
        hint
        (apply fresh-var hint avoid-exprs))))

(define (fresh-var hint . avoid-exprs)
  (let ((forbidden (apply append (map free-vars avoid-exprs))))
    (let loop ((n *fresh-counter*))
      (set! *fresh-counter* (+ *fresh-counter* 1))
      (let ((candidate (string->symbol
                        (string-append (symbol->string hint) "_"
                                       (number->string n)))))
        (if (or (member candidate forbidden) (constant-symbol? candidate))
            (loop (+ n 1))
            (begin (set! *fresh-log* (cons candidate *fresh-log*))
                   candidate))))))

(declare-binder-walker! 'subst-free '(FORALL FORSOME IOTA COMP SEP BIG-UNION VNB-LAMBDA))

;;; -----------------------------------------------------------------------
;;; Alpha-equivalence

;;; alpha-equiv? compares RAW S-EXPRESSIONS.  A <wff> is a record wrapping one
;;; (wff.scm), and a record reaches no branch of alpha-equiv-under? -- so
;;; before 2026-08-09 two wffs built from the same text compared #f, silently:
;;;
;;;   (alpha-equiv? (make-wff "forall([x in rr], x = x)")
;;;                 (make-wff "forall([x in rr], x = x)"))   =>  #f
;;;
;;; which is the wrong answer, not a refusal.  Nothing in the library was
;;; affected -- every call site unwraps first (wff-formula, dk-goal-of,
;;; mz--asms, calc--in-ctx?, macetes' local-ctx) -- but a driver author who
;;; passes the wff, and a REPL user checking a hunch, both get a false negative
;;; with no complaint.  So: reject it, and name the procedure that does want
;;; wffs.  Cost is one predicate call per top-level comparison; the recursion
;;; below is untouched.
;;;
;;; `wff?' lives in wff.scm, which loads AFTER this file.  That is fine: the
;;; reference is inside a procedure body and so resolves at call time, and no
;;; alpha-equiv? call can happen before wff.scm is loaded.
(define (alpha-equiv? e1 e2)
  (if (or (wff? e1) (wff? e2))
      (error "alpha-equiv?: expects raw formulas, not <wff> records -- use wff-equiv?, or unwrap with wff-formula"
             e1 e2)
      (alpha-equiv-under? e1 e2 '())))

;;; THE HEAD OF AN APPLICATION (2026-12-15, the user's decision).  A symbol head is a fixed
;;; operator when it is a registered constant or reserved, whatever binds its name; then the
;;; two heads must be the same symbol.  Any other symbol head is an occurrence of a variable
;;; and is compared like one, through ENV.  Until this date two heads of one spelling were
;;; taken to agree without looking at ENV, so  forsome g. g(0) = 1  and  forsome h. g(0) = 1
;;; were the same formula, and FALSITY followed.
;;; `free-vars', `subst-free', `formula-hash' and `formula-canon' draw the same line:
;;; alpha-equivalent formulas have the same free variables and the same hash.
(define (fixed-head? h)
  (and (or (constant-head? h) (memq h *reserved-symbols*)) #t))

(define (alpha-equiv-heads? h1 h2 env)
  (if (and (symbol? h1) (symbol? h2) (or (fixed-head? h1) (fixed-head? h2)))
      (eq? h1 h2)
      (alpha-equiv-under? h1 h2 env)))

(define (alpha-equiv-under? e1 e2 env)
  (cond
    ;; Functoid records
    ((and (functoid? e1) (functoid? e2))
     (let ((b1 (functoid-bindings e1)) (b2 (functoid-bindings e2)))
       (and (eq? (functoid-kind e1) (functoid-kind e2))
            (= (length b1) (length b2))
            ;; Domain expressions (outer scope, no new bindings)
            (let loop-doms ((bl1 b1) (bl2 b2))
              (or (null? bl1)
                  (and (alpha-equiv-under? (cdar bl1) (cdar bl2) env)
                       (loop-doms (cdr bl1) (cdr bl2)))))
            ;; Body with binding vars renamed
            (let* ((vars1 (map car b1))
                   (vars2 (map car b2))
                   (env*  (append (map cons vars1 vars2) env)))
              (alpha-equiv-under? (functoid-body e1) (functoid-body e2) env*)))))
    ((or (functoid? e1) (functoid? e2)) #f)
    ((symbol? e1)
     ;; ENV maps left-hand binders to right-hand binders.  It must be read as a
     ;; BIJECTION, not as a function: with the one-directional reading
     ;;
     ;;   (FORALL x (FORALL y (P x y)))  vs  (FORALL a (FORALL a (P a a)))
     ;;
     ;; env is ((y . a) (x . a)), both x and y map to a, and the two formulas
     ;; compared alpha-EQUAL -- while the same call with the arguments swapped
     ;; answered #f, because a shadowing binder on the RIGHT collapses two
     ;; distinct left variables onto one name and a shadowing binder on the LEFT
     ;; does not.  A relation that is not symmetric is not an equivalence, and
     ;; `ass' closes on this one, `dg-post!' hash-conses on it.  (Found
     ;; 2026-08-21.)  `rassq' finds the FIRST pair whose cdr is e2; for a
     ;; bijection at this depth that pair must be the very pair `assq' found.
     (let ((mapped (assq e1 env)))
       (if mapped
           (and (symbol? e2)
                (eq? (cdr mapped) e2)
                (eq? mapped (rassq e2 env)))
           ;; e1 is free.  It matches an identically-spelled e2 only if that e2
           ;; is itself free -- an e2 that some binder on the right captured is
           ;; a different variable that happens to share the spelling.
           (and (symbol? e2) (eq? e1 e2) (not (rassq e2 env))))))
    ((number? e1)
     (and (number? e2) (= e1 e2)))
    ((and (eq? e1 'TRUTH)   (eq? e2 'TRUTH))   #t)
    ((and (eq? e1 'FALSITY) (eq? e2 'FALSITY)) #t)
    ((and (pair? e1) (pair? e2) (eq? (car e1) (car e2)))
     (case (car e1)
       ((NOT CHOICE TUPLES MAKE-SET LENGTH)
        (alpha-equiv-under? (cadr e1) (cadr e2) env))
       ((POWER)
        (and (= (length e1) (length e2))
             (let loop ((a1 (cdr e1)) (a2 (cdr e2)))
               (or (null? a1)
                   (and (alpha-equiv-under? (car a1) (car a2) env)
                        (loop (cdr a1) (cdr a2)))))))
       ((IF)
        ;; (IF p a b) — non-binding; componentwise
        (and (alpha-equiv-under? (cadr e1)   (cadr e2)   env)
             (alpha-equiv-under? (caddr e1)  (caddr e2)  env)
             (alpha-equiv-under? (cadddr e1) (cadddr e2) env)))
       ((AND OR IMPLIES IFF = == IN COMPLEMENT-IN)
        (and (alpha-equiv-under? (cadr e1)  (cadr e2)  env)
             (alpha-equiv-under? (caddr e1) (caddr e2) env)))
       ((FUN)
        ;; arity 2 or 3 — same length and pairwise alpha-equiv
        (and (= (length e1) (length e2))
             (let loop ((a1 (cdr e1)) (a2 (cdr e2)))
               (or (null? a1)
                   (and (alpha-equiv-under? (car a1) (car a2) env)
                        (loop (cdr a1) (cdr a2)))))))
       ((FORALL FORSOME IOTA COMP)
        (alpha-equiv-under? (caddr e1) (caddr e2)
                            (cons (cons (cadr e1) (cadr e2)) env)))
       ((SEP)
        (and (alpha-equiv-under? (caddr e1) (caddr e2) env)
             (alpha-equiv-under? (cadddr e1) (cadddr e2)
                                 (cons (cons (cadr e1) (cadr e2)) env))))
       ((BIG-UNION)
        (and (alpha-equiv-under? (caddr e1) (caddr e2) env)
             (alpha-equiv-under? (cadddr e1) (cadddr e2)
                                 (cons (cons (cadr e1) (cadr e2)) env))))
       ((VNB-LAMBDA)
        ;; Multi-var binder.  The DOMAIN is compared outside the binder (like
        ;; SEP's and BIG-UNION's A).  This is what makes two lambdas with the same
        ;; body and different domains DISTINCT terms -- the whole point of
        ;; carrying the domain.  THE BINDER SHAPES ARE COMPARED FIRST (2026-10-15,
        ;; the user's decision, option (3)): a one-entry (LIST p) binder
        ;; destructures a 1-tuple and is NOT the plain binder p, so the two
        ;; shapes are never alpha-equivalent.  (Until 2026-10-15 a cross-shape
        ;; comparison identified them; with lam-t's componentwise reading of
        ;; (LIST p) that gave FALSITY, scratchpad/triage/META-9-REPORT.md.)
        (let ((bv1 (vnb-lambda-bvars (cadr e1)))
              (bv2 (vnb-lambda-bvars (cadr e2))))
          (and (eq? (symbol? (cadr e1)) (symbol? (cadr e2)))
               (= (length bv1) (length bv2))
               (alpha-equiv-under? (caddr e1) (caddr e2) env)
               (alpha-equiv-under? (cadddr e1) (cadddr e2)
                                   (append (map cons bv1 bv2) env)))))
       ;; N-ary: componentwise, same length required
       ((CARTESIAN LIST UNION INTERSECTION)
        (and (= (length e1) (length e2))
             (let loop ((a1 (cdr e1)) (a2 (cdr e2)))
               (or (null? a1)
                   (and (alpha-equiv-under? (car a1) (car a2) env)
                        (loop (cdr a1) (cdr a2)))))))
       ;; NTH: no special case.  The old one compared indices with equal?,
       ;; which made (FORALL i ... (NTH i L)) and (FORALL k ... (NTH i L))
       ;; alpha-EQUAL -- a false positive, and `ass' closes on alpha-equality.
       ;; See the comment at free-vars.
       (else
        ;; apply-functoid and general compound: pairwise alpha-equiv args
        ;; For apply-functoid, cadr is a <functoid>; handled by functoid? branch above
        ;; a symbol that no binder binds is the same; a compound head, even one list object on
        ;; both sides, may hold a variable that is bound on one side only
        (and (or (and (symbol? (car e1)) (not (assq (car e1) env)) (not (rassq (car e1) env)))
                 (alpha-equiv-heads? (car e1) (car e2) env))
             (= (length e1) (length e2))
             (let loop ((a1 (cdr e1)) (a2 (cdr e2)))
               (or (null? a1)
                   (and (alpha-equiv-under? (car a1) (car a2) env)
                        (loop (cdr a1) (cdr a2))))))))  )
    ;; Compound (non-symbol) head: e.g. ((MUL m) x y) — eq? on (car) fails
    ;; for separately-allocated pairs, so handle recursively here.
    ((and (pair? e1) (pair? e2))
     (and (alpha-equiv-heads? (car e1) (car e2) env)
          (= (length e1) (length e2))
          (let loop ((a1 (cdr e1)) (a2 (cdr e2)))
            (or (null? a1)
                (and (alpha-equiv-under? (car a1) (car a2) env)
                     (loop (cdr a1) (cdr a2)))))))
    (else #f)))

(declare-binder-walker! 'alpha-equiv-under?
                        '(FORALL FORSOME IOTA COMP SEP BIG-UNION VNB-LAMBDA))

;;; rassq: the first pair of ALIST whose CDR is eq? to V (the reverse of assq).
(define (rassq v alist)
  (cond ((null? alist) #f)
        ((eq? (cdar alist) v) (car alist))
        (else (rassq v (cdr alist)))))

;;; -----------------------------------------------------------------------
;;; Binder shapes -- the ONE declaration of which heads bind, and where
;;;
;;; Every walker over expressions has to know this, and until 2026-08-15 each
;;; knew it separately: `COMP' was spelled out at five case labels and missing
;;; from all of them, so `free-vars' called its bound variable free and
;;; `subst-free' captured into it, for as long as the head had existed.  The
;;; repair was one symbol at six places -- which is the same defect waiting to
;;; happen again at the seventh.
;;;
;;; This table is that knowledge, written once.  `formula-hash' and
;;; `formula-canon' below read it, and `binder-walker-audit' (audit.scm) checks
;;; at every load that free-vars, subst-free, alpha-equiv? and formula-hash all
;;; agree with it, head by head.  A new binder that is added here and nowhere
;;; else is reported by name at load time instead of being found weeks later.
;;;
;;; The three shapes:
;;;   simple   (H v body)          v scopes over body
;;;   domain   (H v A body)        A is OUTSIDE the binder, body inside
;;;   lambda   (H bspec A body)    bspec is a symbol or (LIST v ...); A outside
(define *binder-shapes*
  '((FORALL . simple) (FORSOME . simple) (IOTA . simple) (COMP . simple)
    (SEP . domain)    (BIG-UNION . domain)
    (VNB-LAMBDA . lambda)))

(define (binder-shape head)
  (and (symbol? head)
       (let ((p (assq head *binder-shapes*)))
         (and p (cdr p)))))

;;; The walkers that spell these heads out for themselves are declared through
;;; `declare-binder-walker!' (above, before free-vars), and the same audit fails
;;; when one of them lacks a head this table declares.

;;; -----------------------------------------------------------------------
;;; formula-hash -- an alpha-INVARIANT fixnum digest of a formula
;;;
;;; The contract, and the only thing anything may rely on:
;;;
;;;   (alpha-equiv? e1 e2)  =>  (= (formula-hash e1) (formula-hash e2))
;;;
;;; The converse does NOT hold: equal hashes mean "compare them properly", not
;;; "equal".  Every caller verifies with alpha-equiv? afterwards, so a collision
;;; costs time and never an answer.
;;;
;;; Bound variables are hashed by de Bruijn INDEX -- the number of binders
;;; between the occurrence and the one that binds it -- so the spelling of a
;;; bound name contributes nothing, while its binding STRUCTURE contributes
;;; everything.  That is what makes the digest alpha-invariant, and it is also
;;; why the shadowing pair above hashes apart: `(P x y)' under two binders gives
;;; indices (1 0) and `(P a a)' under two binders gives (0 0).
;;;
;;; One caveat, stated because the contract above is an implication and this is
;;; where it could fail: two of alpha-equiv-under?'s case labels compare fixed
;;; argument positions WITHOUT checking that the two forms have the same length
;;; ((NOT CHOICE TUPLES MAKE-SET LENGTH) and the binary-connective label), so on
;;; a MALFORMED expression -- (NOT a b) against (NOT a) -- it can answer #t
;;; where the digest, which folds in the length, answers different.  No such
;;; expression survives validate-wff!, and every installed formula in the tree
;;; is graded by it, so this is unreachable from the library; a hand-built
;;; S-expression could reach it.
(define %fh-modulus 1073741789)         ; prime just under 2^30

;;; h < 2^30 and 31*h + x < 2^35, so every intermediate is a fixnum on this
;;; word size and the fix: operators apply.  With the generic ones the digest
;;; walk cost 10 us per library formula against 3 us for a full alpha-equiv?
;;; traversal of the same tree -- the hash of a formula must not cost more than
;;; comparing two of them, or the index gives back what it saves.
(define-integrable (%fh-mix h x)
  (fix:remainder (fix:+ (fix:* h 31) x) %fh-modulus))

;;; MIT's symbol-hash hashes the symbol's NAME STRING on every call, which the
;;; walk does once per symbol OCCURRENCE.  Symbols are interned, the value is
;;; stable, so it is computed once each.  (An address-based eq-hash would be
;;; cheaper still and is not usable: it changes across a GC, and these digests
;;; are cached on <wff> records that outlive one.)
(define %fh-symtab (make-strong-eqv-hash-table))

(define (%fh-sym s)
  (or (hash-table-ref/default %fh-symtab s #f)
      (let ((h (fix:remainder (symbol-hash s) %fh-modulus)))
        (hash-table-set! %fh-symtab s h)
        h)))

;;; Position of V in ENV (innermost binder first), or #f when V is free.
(define (%fh-index v env)
  (let loop ((l env) (i 0))
    (cond ((null? l) #f)
          ((eq? (car l) v) i)
          (else (loop (cdr l) (+ i 1))))))

;;; Is the head of E a fixed operator that some binder of ENV spells?
(define (%fixed-bound-head? e env)
  (and (pair? env) (symbol? (car e)) (memq (car e) env) (fixed-head? (car e))))

(define (%fh e env)
  (cond
    ((symbol? e)
     (let ((i (%fh-index e env)))
       (if i
           (%fh-mix 7919 i)                            ; bound: index only
           (%fh-mix 104729 (%fh-sym e)))))
    ((number? e)
     (%fh-mix 15485863 (fix:remainder (string-hash (number->string e)) %fh-modulus)))
    ((functoid? e)
     (let* ((bs   (functoid-bindings e))
            (vars (map car bs))
            (h    (let loop ((l bs) (h (%fh-mix 31337 (%fh-sym (functoid-kind e)))))
                    (if (null? l) h
                        (loop (cdr l) (%fh-mix h (%fh (cdar l) env)))))))
       (%fh-mix (%fh-mix h (length bs))
                (%fh (functoid-body e) (append vars env)))))
    ((pair? e)
     (case (binder-shape (car e))
       ((simple)                                    ; (H v body)
        (%fh-mix (%fh-mix 1000003 (%fh-sym (car e)))
                 (%fh (caddr e) (cons (cadr e) env))))
       ((domain)                                    ; (H v A body)
        (%fh-mix (%fh-mix (%fh-mix 1000033 (%fh-sym (car e)))
                          (%fh (caddr e) env))
                 (%fh (cadddr e) (cons (cadr e) env))))
       ((lambda)                                    ; (H bspec A body)
        (let ((bv (vnb-lambda-bvars (cadr e))))
          ;; The ARITY of the spec is hashed, and the one-entry (LIST v) shape is
          ;; told apart from the bare symbol v (2026-10-15, option (3): they are
          ;; different binders, and alpha-equiv-under? no longer identifies them).
          ;; 999983 is an arity code no real binder list has; every other spec
          ;; hashes as before.
          (%fh-mix (%fh-mix (%fh-mix (%fh-mix 1000037 (%fh-sym (car e)))
                                     (if (and (pair? (cadr e)) (= (length bv) 1))
                                         999983
                                         (length bv)))
                            (%fh (caddr e) env))
                   (%fh (cadddr e) (append bv env)))))
       (else
        ;; General compound.  A FIXED head is hashed by name even under a binder that
        ;; spells it (2026-12-15, with alpha-equiv-heads?); any other head is walked
        ;; like any other position, which
        ;; is what makes ((MUL m) x y) and a bound function variable -- (FORALL f
        ;; (f x)) against (FORALL g (g x)) -- come out right; alpha-equiv-under?
        ;; reaches the same answer by its compound-head branch.
        (let loop ((l (if (%fixed-bound-head? e env) (cdr e) e))
                   (h (if (%fixed-bound-head? e env)
                          (%fh-mix 1000039 (%fh (car e) '()))
                          1000039))
                   (n (if (%fixed-bound-head? e env) 1 0)))
          (if (pair? l)
              (loop (cdr l) (%fh-mix h (%fh (car l) env)) (+ n 1))
              (%fh-mix h n))))))
    ((null? e) 12345)
    ((string? e) (%fh-mix 99991 (fix:remainder (string-hash e) %fh-modulus)))
    ((boolean? e) (if e 314159 271828))
    (else (%fh-mix 54321 0))))

(define (formula-hash e)
  (%fh e '()))

;;; Every variable BOUND anywhere in E, as (var . binding-head) pairs, driven by
;;; *binder-shapes* so that a head declared there is known here with no second
;;; edit.  Used by `note-installed-binders!' (above) for the register-constant!
;;; collision warning.
;;;
;;; `wff-constant-binders' (macetes.scm) walks the same binders for the fatal
;;; end-of-load sweep and spells the set out again in its own case labels; it is
;;; a fourth copy and a candidate to fold onto this one.  Left alone here
;;; because it backs a FATAL gate and this change is warn-only.
(define (formula-binder-names e0)
  (let ((e (if (wff? e0) (wff-formula e0) e0))
        (out '()))
    (define (note v h) (if (symbol? v) (set! out (cons (cons v h) out))))
    (let walk ((e e))
      (cond
        ((functoid? e)
         (for-each (lambda (b) (note (car b) 'FUNCTOID) (walk (cdr b)))
                   (functoid-bindings e))
         (walk (functoid-body e)))
        ((pair? e)
         (case (binder-shape (car e))
           ((simple) (note (cadr e) (car e)) (walk (caddr e)))
           ((domain) (walk (caddr e)) (note (cadr e) (car e)) (walk (cadddr e)))
           ((lambda) (walk (caddr e))
                     (for-each (lambda (v) (note v (car e))) (vnb-lambda-bvars (cadr e)))
                     (walk (cadddr e)))
           (else (for-each walk e))))
        (else #t)))
    (reverse out)))

;;; formula-canon -- the same walk, allocating.  Two formulas are alpha-equivalent
;;; exactly when their canonical forms are `equal?', so this is the thing to print
;;; when a digest collision or a suspected mismatch has to be looked at by eye.
;;; Nothing in the prover's inner loop calls it; formula-hash is the fused,
;;; non-allocating version of the same traversal.
(define %canon-bound  (string->uninterned-symbol "bvar"))
(define %canon-binder (string->uninterned-symbol "binder"))

(define (%canon e env)
  (cond
    ((symbol? e)
     (let ((i (%fh-index e env)))
       (if i (list %canon-bound i) e)))
    ((functoid? e)
     (let ((vars (map car (functoid-bindings e))))
       (list %canon-binder 'FUNCTOID (functoid-kind e)
             (map (lambda (b) (%canon (cdr b) env)) (functoid-bindings e))
             (%canon (functoid-body e) (append vars env)))))
    ((pair? e)
     (case (binder-shape (car e))
       ((simple)
        (list (car e) %canon-binder (%canon (caddr e) (cons (cadr e) env))))
       ((domain)
        (list (car e) %canon-binder
              (%canon (caddr e) env)
              (%canon (cadddr e) (cons (cadr e) env))))
       ((lambda)
        (let ((bv (vnb-lambda-bvars (cadr e))))
          (list (car e) (if (and (pair? (cadr e)) (= (length bv) 1))
                            (list %canon-binder 'LIST 1)  ; a 1-tuple binder (2026-10-15)
                            (list %canon-binder (length bv)))
                (%canon (caddr e) env)
                (%canon (cadddr e) (append bv env)))))
       (else (if (%fixed-bound-head? e env)
                 (cons (car e) (map (lambda (x) (%canon x env)) (cdr e)))
                 (map (lambda (x) (%canon x env)) e)))))
    (else e)))

(define (formula-canon e)
  (%canon e '()))

;; These three read `binder-shape' and keep no list of their own.
(declare-binder-walker! 'formula-hash         'from-binder-shapes)
(declare-binder-walker! 'formula-binder-names 'from-binder-shapes)
(declare-binder-walker! 'formula-canon        'from-binder-shapes)
