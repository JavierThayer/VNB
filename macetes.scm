;;; macetes.scm -- macete mechanism
;;;
;;; A MACETE is a named, composable rewrite strategy.
;;; When a theorem T is installed, an elementary macete is automatically
;;; built from it by extracting a source pattern and replacement pattern
;;; from its logical form (see the table in the IMPS manual, ch. 12).
;;;
;;; Elementary macetes carry LOCAL CONTEXT as they descend into
;;; subexpressions (following Monk 1988).  When entering the consequent
;;; of (IMPLIES A B) the antecedent A is added to the local context; when
;;; entering the right disjunct of (OR A B) the assumption (NOT A) is
;;; added; and so on.  A macete condition that matches a formula already
;;; present in the local context is considered discharged automatically.
;;;
;;; COMPOUND MACETES (constructors):
;;;   - (series m1 m2 ... mn) : apply in sequence
;;;   - (repeat m)            : apply m until no change
;;;   - (try m)               : apply m, but succeed even if m fails
;;;   - (choice m1 m2 ...)    : try each in order, use first that succeeds

;;; -----------------------------------------------------------------------
;;; Macete registry

(define *macete-table* (make-equal-hash-table))

(define (install-macete! name macete)
  (table-set! *macete-table* name macete)
  name)

(define (lookup-macete name)
  (or (hash-table-ref/default *macete-table* name #f)
      (error (string-append "lookup-macete: unknown macete" (replaced-hint name)) name)))

;;; -----------------------------------------------------------------------
;;; Macete representation
;;;
;;; A macete is a procedure: (macete sqn) -> #t (success) | #f (failure)

(define (macete? x) (procedure? x))

;;; -----------------------------------------------------------------------
;;; Variadic patterns: RESTVAR and the restbound record
;;;
;;; A source pattern may end with (RESTVAR <sym>) in the argument list of a
;;; variadic head (UNION, INTERSECTION, CARTESIAN, LIST, FUN, POWER, or any
;;; general compound).  When the matcher reaches that final position it binds
;;; <sym> to the tail of the expression's argument list -- AS A LIST OF
;;; EXPRESSIONS -- wrapped in a <restbound> record.
;;;
;;; Replacement templates may then use
;;;   (SPLICE <binop> <elt-var> <rest-var> <template>)
;;; to right-fold <binop> over template[elt-var := a_i] for a_i in the list.
;;; See apply-subst / expand-splices below.

(define-record-type <restbound>
  (make-restbound exprs)
  restbound?
  (exprs restbound-exprs))

(define (restvar-pattern? p schema-vars)
  (and (pair? p) (eq? (car p) 'RESTVAR)
       (pair? (cdr p)) (null? (cddr p))
       (symbol? (cadr p))
       (member (cadr p) schema-vars)))

(define (restvar-name p) (cadr p))

;;; Match a parallel pattern/expr argument list.  If the final pattern is
;;; (RESTVAR <sym>) with <sym> a schema-var, bind <sym> to the rest of es as
;;; a <restbound>.  Otherwise lengths must match exactly.
(define (match-list-with-rest ps es schema-vars)
  (let loop ((ps ps) (es es) (acc '()))
    (cond
      ((and (pair? ps)
            (null? (cdr ps))
            (restvar-pattern? (car ps) schema-vars))
       (merge-subst acc
         (list (cons (restvar-name (car ps)) (make-restbound es)))))
      ((and (null? ps) (null? es)) acc)
      ((or  (null? ps) (null? es)) #f)
      (else
       (let ((m (match-expr (car ps) (car es) schema-vars)))
         (and m
              (let ((merged (merge-subst acc m)))
                (and merged (loop (cdr ps) (cdr es) merged)))))))))

;;; -----------------------------------------------------------------------
;;; Pattern matching for elementary macetes

;;; When *match-var-head* is true, a pattern whose head is itself a schema
;;; variable --- (f a ...) --- matches any same-arity application: f is bound
;;; to the expression's head.  bc* sets this (via fluid-let) so it can apply
;;; theorems whose conclusion applies a quantified function, e.g.
;;; fun-apply-type's conclusion (IN (f x) B).  The macete engine never sets
;;; it, so elementary-macete matching is byte-for-byte unchanged.
(define *match-var-head* #f)

(define (match-expr pattern expr schema-vars)
  (cond
    ((and (symbol? pattern) (member pattern schema-vars))
     (list (cons pattern expr)))
    ((symbol? pattern)
     (and (equal? pattern expr) '()))
    ((or (eq? pattern 'TRUTH) (eq? pattern 'FALSITY))
     (and (equal? pattern expr) '()))
    ((number? pattern)
     (and (equal? pattern expr) '()))
    ;; Numeral <-> successor bridge: a pattern (succ P) matches a positive
    ;; integer literal m by treating m as (succ (m-1)) and matching P against
    ;; m-1.  So (succ n)-headed recursion axioms (nth-deriv-succ, mpow-succ,
    ;; power-succ, ...) fire on numerals 1,2,3,... directly, not only on
    ;; syntactic succ-towers -- the numeral<->succ normalizer that makes
    ;; concrete-order recursion dumb-assemblable (scout/mac use this matcher).
    ;; Purely additive: only ADDS valid matches (m really does equal succ(m-1)).
    ((and (pair? pattern) (eq? (car pattern) 'succ)
          (pair? (cdr pattern)) (null? (cddr pattern))
          (integer? expr) (positive? expr))
     (match-expr (cadr pattern) (- expr 1) schema-vars))
    ;; Functoid records: match structurally (same kind, same arity, domains match, body matches)
    ((and (functoid? pattern) (functoid? expr))
     (let ((bp (functoid-bindings pattern)) (be (functoid-bindings expr)))
       (and (eq? (functoid-kind pattern) (functoid-kind expr))
            (= (length bp) (length be))
            (let loop ((bps bp) (bes be) (acc '()))
              (if (null? bps)
                  (let ((bm (match-expr (functoid-body pattern)
                                        (functoid-body expr) schema-vars)))
                    (and bm (merge-subst acc bm)))
                  (let ((dm (match-expr (cdar bps) (cdar bes) schema-vars)))
                    (and dm (eq? (caar bps) (caar bes))
                         (let ((merged (merge-subst acc dm)))
                           (and merged (loop (cdr bps) (cdr bes) merged))))))))))
    ((or (functoid? pattern) (functoid? expr)) #f)
    ;; Variable-headed application (bc* only; see *match-var-head*):
    ;; pattern (f a ...) with f a schema var matches any same-arity
    ;; application, binding f to the expression's head.
    ((and *match-var-head*
          (pair? pattern) (pair? expr)
          (symbol? (car pattern))
          (member (car pattern) schema-vars)
          (= (length pattern) (length expr)))
     (let ((am (match-list-with-rest (cdr pattern) (cdr expr) schema-vars)))
       (and am (merge-subst (list (cons (car pattern) (car expr))) am))))
    ;; a SYMBOL head: a compound head, even one list object on both sides, is matched below, since
    ;; it may hold a schema variable (2026-12-16, as in alpha-equiv-under?)
    ((and (pair? pattern) (pair? expr) (symbol? (car pattern)) (eq? (car pattern) (car expr)))
     (case (car pattern)
       ((NOT CHOICE MAKE-SET LENGTH)
        (match-expr (cadr pattern) (cadr expr) schema-vars))
       ((POWER)
        (match-list-with-rest (cdr pattern) (cdr expr) schema-vars))
       ((AND OR IMPLIES IFF = == IN COMPLEMENT-IN)
        (let ((left  (match-expr (cadr pattern)  (cadr expr)  schema-vars))
              (right (match-expr (caddr pattern) (caddr expr) schema-vars)))
          (and left right (merge-subst left right))))
       ((FUN)
        ;; arity 2: (FUN A); arity 3: (FUN A B); also supports RESTVAR
        (match-list-with-rest (cdr pattern) (cdr expr) schema-vars))
       ((CARTESIAN LIST UNION INTERSECTION)
        (match-list-with-rest (cdr pattern) (cdr expr) schema-vars))
       ;; NTH: no special case.  The old one demanded the two indices be
       ;; equal?, so a schema variable in index position could never bind and
       ;; no macete about a general index could ever fire.  See free-vars
       ;; (expressions.scm) for the whole defect.  (2026-08-04)
       ;; The DOMAIN-carrying binders -- (H v A body) with A outside the binder
       ;; and, for VNB-LAMBDA, a bind-spec that may be (LIST x y).  The binder
       ;; position is matched by EQUALITY, never by the matcher: a schema
       ;; variable there would bind to the expression's BOUND variable, and the
       ;; replacement would then carry it out of its scope.  BIG-UNION and
       ;; VNB-LAMBDA joined this label on 2026-09-20 (batch 11-C); until then
       ;; they fell to the general branch below, which matches every position
       ;; POSITIONALLY -- including the binder.  No library pattern has a schema
       ;; variable in binder position (130 binder-headed patterns scanned,
       ;; scratchpad/binder-gate/scan-binder-patterns.scm), so on the library
       ;; this label matches exactly what the general branch matched; what it
       ;; adds is that the unsound case cannot be written.
       ((SEP BIG-UNION VNB-LAMBDA)
        (and (= (length pattern) 4) (= (length expr) 4)
             (equal? (cadr pattern) (cadr expr))
             (let ((ma (match-expr (caddr pattern)  (caddr expr)  schema-vars))
                   (mp (match-expr (cadddr pattern) (cadddr expr) schema-vars)))
               (and ma mp (merge-subst ma mp)))))
       ((FORALL FORSOME IOTA COMP)
        ;; Alpha-aware: the bound variables need not be the SAME name, only
        ;; alpha-equivalent.  When they differ, rename BOTH to a fresh var
        ;; (avoiding capture of any schema var or free var) and match the
        ;; renamed bodies.  This lets bc*/mac backchain a lemma whose
        ;; conclusion is FORSOME-/FORALL-headed against a goal with a
        ;; differently-named bound variable (e.g. an existence lemma
        ;; (... => FORSOME N. P(N)) closing a goal FORSOME F. P(F)).
        (let ((pv (cadr pattern)) (ev (cadr expr)))
          (cond
            ((eq? pv ev)
             (match-expr (caddr pattern) (caddr expr) schema-vars))
            ;; A schema-var hole in the BINDER position stays unsupported (we
            ;; must not rename a schema var away) -- keep the old non-match.
            ((member pv schema-vars) #f)
            (else
             (let ((z (fresh-var pv (caddr pattern) (caddr expr))))
               (match-expr (subst-free pv z (caddr pattern))
                           (subst-free ev z (caddr expr))
                           schema-vars))))))
       (else
        (match-list-with-rest (cdr pattern) (cdr expr) schema-vars))))
    ;; Compound-operator application: pattern ((DIST s) x y) vs expr
    ;; ((DIST Se) ae be) -- the operator is itself an application (a structure
    ;; accessor applied to its instance: (DIST s), (mul r), ...).  The
    ;; schema-var-head arm needs a SYMBOL head and the constant-head arm needs
    ;; eq? heads, so neither fires -- yet this is ordinary first-order
    ;; matching.  Recurse into the operator, then the operands.  This lets bc*
    ;; backchain facts whose conclusion mentions a structure-op application
    ;; ((d s)(x,y), (mul r)(a,b), ...).  Fires ONLY when both heads are pairs,
    ;; so symbol-headed forms and the *match-var-head* gate are untouched.
    ((and (pair? pattern) (pair? expr)
          (pair? (car pattern)) (pair? (car expr))
          (= (length pattern) (length expr)))
     (let ((head-m (match-expr (car pattern) (car expr) schema-vars)))
       (and head-m
            (let ((rest-m (match-list-with-rest (cdr pattern) (cdr expr) schema-vars)))
              (and rest-m (merge-subst head-m rest-m))))))
    (else #f)))

;; The matcher's own binder vocabulary (expressions.scm: declare-binder-walker!).
(declare-binder-walker! 'match-expr
                        '(FORALL FORSOME IOTA COMP SEP BIG-UNION VNB-LAMBDA))

(define (binding-values-equal? v1 v2)
  (cond
    ((and (restbound? v1) (restbound? v2))
     (let ((xs (restbound-exprs v1)) (ys (restbound-exprs v2)))
       (and (= (length xs) (length ys))
            (every (lambda (p) p)
                   (map alpha-equiv? xs ys)))))
    ((or (restbound? v1) (restbound? v2)) #f)
    (else (alpha-equiv? v1 v2))))

(define (merge-subst s1 s2)
  (let loop ((s2 s2) (acc s1))
    (if (null? s2)
        acc
        (let* ((binding (car s2))
               (var (car binding))
               (val (cdr binding))
               (existing (assoc var acc)))
          (cond
            ((not existing) (loop (cdr s2) (cons binding acc)))
            ((binding-values-equal? (cdr existing) val) (loop (cdr s2) acc))
            (else #f))))))

;;; apply-subst now handles two kinds of bindings:
;;;   ordinary  (var . expr)         -- ordinary subst-free
;;;   rest     (var . <restbound>)   -- used by SPLICE expansion below
;;; Ordinary substitutions run first.  Then any SPLICE forms in the result
;;; are expanded using the rest bindings.
;;;
;;; THE ORDINARY BINDINGS ARE APPLIED SIMULTANEOUSLY -- `subst-free*'
;;; (expressions.scm), never a fold of subst-free.  See the comment there: a
;;; sequential fold silently rewrote the caller's `n' and `u' INSIDE the term it
;;; had just matched to SPANS' `sm' parameter.
(define (apply-subst subst expr)
  (let loop ((bs subst) (ord '()) (rest '()))
    (cond
      ((null? bs)
       (let ((after-ord (subst-free* (reverse ord) expr)))
         (if (null? rest)
             after-ord
             (expand-splices after-ord rest))))
      ((restbound? (cdar bs))
       (loop (cdr bs) ord (cons (car bs) rest)))
      (else
       (loop (cdr bs) (cons (car bs) ord) rest)))))

;;; Walk expr, replacing each
;;;   (SPLICE <binop> <elt-var> <rest-var> <template>)
;;; with the right-fold of <binop> over template[elt-var := a_i] for the
;;; expressions a_1 ... a_n bound to <rest-var>.  Requires n >= 1.
;;; Recurses into pairs and into functoid records.
(define (expand-splices expr rest-bindings)
  (cond
    ((functoid? expr)
     (let ((bindings (functoid-bindings expr))
           (body     (functoid-body expr)))
       (make-functoid
         (functoid-kind expr)
         (map (lambda (b)
                (cons (car b) (expand-splices (cdr b) rest-bindings)))
              bindings)
         (expand-splices body rest-bindings))))
    ((not (pair? expr)) expr)
    ((eq? (car expr) 'SPLICE)
     (let ((binop    (cadr expr))
           (elt-var  (caddr expr))
           (rest-var (cadddr expr))
           (template (car (cddddr expr))))
       (let ((b (assq rest-var rest-bindings)))
         (cond
           ((not b)
            (error "expand-splices: rest-var not bound" rest-var))
           (else
            (let ((items (restbound-exprs (cdr b))))
              (cond
                ((null? items)
                 (error "expand-splices: empty rest binding for" rest-var))
                (else
                 (let inner ((xs items))
                   (let ((head (expand-splices
                                 (subst-free elt-var (car xs) template)
                                 rest-bindings)))
                     (if (null? (cdr xs))
                         head
                         (list binop head (inner (cdr xs))))))))))))))
    (else
     (map (lambda (e) (expand-splices e rest-bindings)) expr))))

;;; -----------------------------------------------------------------------
;;; Local-context incrementers (Monk 1988)
;;;
;;; (lc-extend parent-expr child-idx local-ctx) returns a new local-ctx
;;; enriched with assumptions appropriate for descending into the
;;; child-idx-th argument (0-based) of parent-expr.
;;;
;;;   IMPLIES: entering consequent (idx 1) adds the antecedent (flattened)
;;;   AND:     entering right conjunct (idx 1) adds the left conjunct (flattened)
;;;   OR:      entering right disjunct (idx 1) adds (NOT left-disjunct)
;;;   all others: unchanged
;;;
;;; AND formulas in the antecedent are flattened into individual conjuncts
;;; so that each condition can be found by alpha-equivalence matching.

(define (flatten-conjuncts f)
  (if (and (pair? f) (eq? (car f) 'AND))
      (append (flatten-conjuncts (cadr f))
              (flatten-conjuncts (caddr f)))
      (list f)))

(define (lc-extend parent-expr child-idx local-ctx)
  (if (not (pair? parent-expr))
      local-ctx
      (case (car parent-expr)
        ((IMPLIES AND)
         (if (= child-idx 1)
             (append (flatten-conjuncts (cadr parent-expr)) local-ctx)
             local-ctx))
        ((OR)
         ;; (REVIEW.md G-1) Symmetric OR: descending into the LEFT disjunct
         ;; can assume (NOT right), descending into the RIGHT disjunct can
         ;; assume (NOT left).  Previously only the right side received its
         ;; assumption (a completeness gap, not a soundness one).
         ;; 2026-10-09: rewrite-subexpressions no longer takes the RIGHT child's
         ;; increment from here -- it builds it from the REWRITTEN left disjunct
         ;; (with both taken from the original, one step was unsound).
         (cond
           ((= child-idx 0)
            (cons `(NOT ,(caddr parent-expr)) local-ctx))
           ((= child-idx 1)
            (cons `(NOT ,(cadr parent-expr)) local-ctx))
           (else local-ctx)))
        (else local-ctx))))

;;; When the rewriter descends under a binder that introduces fresh names,
;;; any assumption in local-ctx that mentions one of those names FREE refers
;;; to the OUTER scope's variable; under the binder it would be reinterpreted
;;; as the new bound one, which is unsound.  Drop such assumptions before
;;; descending.  (Alternative: alpha-rename the binder; dropping is simpler
;;; and conservative — at worst a sound rewrite is missed.)
(define (lc-drop-shadowed bvars local-ctx)
  (filter (lambda (a)
            (let ((fvs (free-vars a)))
              (let loop ((bs bvars))
                (cond ((null? bs) #t)
                      ((member (car bs) fvs) #f)
                      (else (loop (cdr bs)))))))
          local-ctx))

;;; -----------------------------------------------------------------------
;;; Condition satisfaction check
;;;
;;; A condition is "held" in a local context if it is TRUTH, is
;;; alpha-equivalent to some formula already in the context, or is a true
;;; closed arithmetic sentence.  Numerals and succ-towers are compared in one
;;; canonical form.
;;;
;;; The last two clauses exist because the numeral<->succ bridge in match-expr
;;; is ONE-DIRECTIONAL.  It lets a pattern (DET R (succ n) A) match the goal
;;; DET(r,1,a) with n:=0 -- and then the instantiated conditions come back as
;;; (IN 0 NN), which no one put in the context, and
;;; (IN A (MAT (succ 0) (succ 0) (CARR R))), while the context holds
;;; (IN a (MAT 1 1 (CARR r))).  Alpha-equivalence alone says no to both, so a
;;; definitional recursion axiom keyed on (succ n) was unusable at EVERY
;;; literal size: `mac det-cofactor' on DET(r,1,a) reported "not applicable"
;;; even with both typing hypotheses in context (probed 2026-07-24).
;;;
;;; Neither clause widens what may be believed.  numeral-collapse rewrites
;;; (succ k) to k+1 for a literal k, which is sound for the same reason the
;;; match-expr bridge is -- succ(k) IS k+1 on a numeral -- and succ_ORD
;;; collapses with it, exactly as arith-eval-term already treats the two as one
;;; on ground naturals.  The arithmetic clause defers to arith-eval-formula,
;;; the decision procedure the trusted `arith' rule itself runs, and accepts
;;; only a verdict of #t (never 'UNDEF).

;;; Fold (succ k) / (succ_ORD k) over a literal k to k+1, bottom up.
;;; Non-pairs -- symbols, numbers, functoid records -- are returned as they are.
(define (numeral-collapse e)
  (if (not (pair? e))
      e
      (let ((parts (map numeral-collapse e)))
        (if (and (memq (car parts) '(succ succ_ORD))
                 (pair? (cdr parts))
                 (null? (cddr parts))
                 (exact-nonnegative-integer? (cadr parts)))
            (+ (cadr parts) 1)
            parts))))

(define (condition-holds? formula local-ctx)
  (or (equal? formula 'TRUTH)
      (let loop ((ctx local-ctx))
        (cond ((null? ctx) #f)
              ((alpha-equiv? formula (car ctx)) #t)
              (else (loop (cdr ctx)))))
      ;; Slow path: same search, both sides in numeral-collapsed form.
      (let ((f (numeral-collapse formula)))
        (let loop ((ctx local-ctx))
          (cond ((null? ctx) #f)
                ((alpha-equiv? f (numeral-collapse (car ctx))) #t)
                (else (loop (cdr ctx))))))
      ;; Ground arithmetic: (IN 0 NN), (<= 1 2), ... need no hypothesis.
      (eq? #t (rco--true (numeral-collapse formula) '()))))  ; as the checker reads it (2026-12-16)

(define (all-conditions-hold? cond-instances local-ctx)
  (let loop ((cs cond-instances))
    (or (null? cs)
        (and (condition-holds? (car cs) local-ctx)
             (loop (cdr cs))))))

;;; -----------------------------------------------------------------------
;;; Rewriting with local context
;;;
;;; (rewrite-expr pattern replacement schema-vars conditions expr local-ctx)
;;;   -> (new-expr . minor-premises)
;;;
;;; Tries to rewrite expr at the top level: succeeds only if the pattern
;;; matches AND all condition instances are held by local-ctx.  On failure
;;; at the top level, recurses into subexpressions, threading an enriched
;;; local context into each child according to lc-increment.
;;;
;;; minor-premises is currently always '() — conditions not locally
;;; dischargeable cause the rewrite to be skipped at that position.

;;; When *macete-spawn-conditions?* is #t, a top-level match fires EVEN IF its
;;; conditions are not all discharged from local-ctx: the unmet (instantiated)
;;; conditions ride out as minor premises instead of blocking the rewrite.
;;; Default #f preserves the strict all-or-nothing behaviour every goal-side
;;; macete relies on (see the note above: minors are '() under the default).
;;; mac-h (apply-macete-to-assumption!) fluid-lets it #t so a conditional
;;; equivalence can rewrite a hypothesis and SPAWN its side-conditions as
;;; subgoals -- the IMPS macete behaviour.  Sound because the gated macete is a
;;; genuine equivalence (source <=> replacement under the conditions), so
;;; Leibniz congruence applies once the conditions are discharged.
(define *macete-spawn-conditions?* #f)

;;; THE BOUND VARIABLES CROSSED ON THE PATH (2026-10-09, the META session's finding 0b; the
;;; user's decision "Yes to all 3").  A minor premise is posted in the CONCLUSION's context, where a
;;; variable bound by a binder the descent crossed is free and denotes whatever the context says of
;;; an outer variable of that name: `mac-h' of  y = 0 => (y = y iff y = 0)  under  forall a. a = a
;;; posted  a = 0, closed it from an outer  a = 0, and proved FALSITY.  So nothing that mentions a
;;; crossed bound variable is ever posted: the position is left unrewritten.  Each binder descent
;;; of rewrite-subexpressions extends this list for the rewrite of the binder's BODY.
(define *rewrite-path-bvars* '())

(define (rw--under-binder bvars thunk)
  (fluid-let ((*rewrite-path-bvars* (append bvars *rewrite-path-bvars*)))
    (thunk)))

(define (rw--mentions-path-bvar? f)
  (and (pair? *rewrite-path-bvars*)
       (let loop ((vs (free-vars f)))
         (and (pair? vs)
              (or (and (memq (car vs) *rewrite-path-bvars*) #t)
                  (loop (cdr vs)))))))

;;; DEFINEDNESS OF THE MATCH (2026-10-09, finding 0c; the user's decision).  A match  x := t  is an
;;; instantiation of the macete's universal at t, and `forall-elim' at t owes  Gamma |- t = t  unless
;;; the certificate pi--defined? accepts t.  The macete door owed nothing: `mac' of
;;; forall x. (x = x iff 0 = 0)  proved  u = u  for a non-denoting IOTA u.  Each schema value the
;;; certificate does not accept IN THE LOCAL CONTEXT of the position is now posted as the minor
;;; premise  t = t  (the conclusion's context is a subset of the local one, so the posted premise is
;;; the stronger claim).  A variadic binding certifies element by element.
;;; ONLY A THEOREM'S macete instantiates a universal.  A functoid's unfolding, an accessor's read-off
;;; and a functor projection are SCHEMATIC: functoid beta holds at every argument, denoting or not (the
;;; 2026-10-01 doctrine, functoids outside quantification; the META-3 report s.4), so they owe nothing.
;;; The two inference makers bind this to #t for a macete whose name is an installed theorem -- the
;;; reading the checker's rkw--macete-definition gives the name first.
(define *rewrite-owe-definedness?* #f)

(define (rw--theorem-macete? name)
  (and (symbol? name)
       (hash-table-ref/default *theorem-table* name #f)
       #t))

;;; The owed  t = t  minor premises join forall-elim's owed side sequents (*pi-owed-nodes*,
;;; primitive-inferences.scm), so the surface's owed-leaf hook (dk-discharge-owed!) closes those
;;; whose typing is one citation away (2026-10-09, the user's decision "(b) and (c) together").
;;; Untrusted: the hook only proposes steps, each checked.  NODES is dg-apply-rule!'s list of
;;; hypothesis nodes, the main premise first; returned unchanged.
(define (rw--note-owed-minors! nodes)
  (if (pair? nodes)
      (for-each (lambda (n)
                  (let ((g (wff-formula (sequent-node-assertion n))))
                    (if (and (pair? g) (eq? (car g) '=) (= (length g) 3)
                             (equal? (cadr g) (caddr g)))
                        (set! *pi-owed-nodes*
                              (let ((l (cons n *pi-owed-nodes*)))
                                (if (> (length l) 400) (list-head l 400) l))))))
                (cdr nodes)))
  nodes)

(define (rw--ctx-as-wffs local-ctx)
  (map (lambda (f) (%%make-concrete-wff f #f #f)) local-ctx))

(define (rw--owed-definedness sub local-ctx)
  (let ((wffs #f))
    (define (certified? t)
      (or (not (pair? t))
          (begin (if (not wffs) (set! wffs (rw--ctx-as-wffs local-ctx)))
                 (pi--defined? wffs t 0))))
    (let loop ((bs sub) (acc '()))
      (if (null? bs)
          (reverse acc)
          (let* ((v  (cdar bs))
                 (ts (if (restbound? v) (restbound-exprs v) (list v)))
                 (new (filter (lambda (t)
                                (and (not (certified? t))
                                     (not (member (list '= t t) acc))))
                              ts)))
            (loop (cdr bs)
                  (append (reverse (map (lambda (t) (list '= t t)) new)) acc)))))))

;;; THE DEFINEDNESS A MACETE OWES BY CONSTRUCTION (2026-10-23, repair FPROJ).  A functor projection
;;; NAME@ACC (install-functor-projections!, structures.scm) rewrites  ACC(NAME(t)) -> c_k(t), and
;;; ACC(NAME(t)) is NTH(k, [c_1(t) .. c_n(t)]): it denotes only when the whole LIST does, i.e. when
;;; every component is a SET (the list doctrine, 2026-10-01).  The rewrite is a quasi-equality only
;;; there: with T09F(r) = [PTS(r), IOTA z. FALSITY] it took PTS(T09F(r)) = PTS(T09F(r)) to
;;; PTS(r) = PTS(r), and the strict walk through T09F's body then certified the description: FALSITY
;;; modulo 0.  Such a macete is built with the list of TERMS (patterns in its schema variables) whose
;;; definedness each firing owes; make-elementary-macete binds them here, and each instance the
;;; certificate pi--defined? does not accept in the LOCAL context of the position is posted as the
;;; minor premise  t = t,  as a theorem macete posts its matched values.  A premise that would mention
;;; a crossed bound variable is never posted: the position is left unrewritten (rewrite-expr below).
(define *rewrite-owed-terms* '())

(define (rw--owed-terms sub local-ctx)
  (if (null? *rewrite-owed-terms*)
      '()
      (let ((wffs (rw--ctx-as-wffs local-ctx)))
        (let loop ((ps *rewrite-owed-terms*) (acc '()))
          (if (null? ps)
              (reverse acc)
              (let ((t (apply-subst sub (car ps))))
                (loop (cdr ps)
                      (if (or (not (pair? t))
                              (pi--defined? wffs t 0)
                              (member (list '= t t) acc))
                          acc
                          (cons (list '= t t) acc)))))))))

;;; A THEOREM's macete instantiates its universals at the matched values, so each value must be
;;; an OBJECT term, as forall-elim demands (FREF, 2026-10-29; primitive-inferences.scm,
;;; pi--object-term?).  A match that binds a schema variable to a head-only symbol or a record
;;; standing outside head position is not fired: the position is left unrewritten.  A functoid
;;; unfolding, an accessor read-off and a functor projection are schematic and are not tested.
(define (rw--match-non-object? sub)
  (and *rewrite-owe-definedness?*
       (any (lambda (b)
              (let ((v (cdr b)))
                (any (lambda (t) (not (pi--object-term? t)))
                     (if (restbound? v) (restbound-exprs v) (list v)))))
            sub)))

(define (rewrite-expr pattern replacement schema-vars conditions expr local-ctx)
  (let ((top-match (let ((m (match-expr pattern expr schema-vars)))
                     (and m (not (rw--match-non-object? m)) m))))
    (if top-match
        (let* ((unmet (filter (lambda (c) (not (condition-holds? c local-ctx)))
                              (map (lambda (c) (apply-subst top-match c)) conditions)))
               (owed  (if (or (null? unmet) *macete-spawn-conditions?*)
                          (append
                           (if *rewrite-owe-definedness?*
                               (rw--owed-definedness top-match local-ctx)
                               '())
                           (rw--owed-terms top-match local-ctx))
                          '()))
               (posted (append unmet owed)))
          (if (and (or (null? unmet) *macete-spawn-conditions?*)
                   (not (any rw--mentions-path-bvar? posted)))
              ;; Fire; unmet conditions (only when spawning) and the owed definedness of the
              ;; match become minor premises
              (cons (apply-subst top-match replacement) posted)
              ;; Conditions unmet and not spawning, or a premise that would mention a crossed
              ;; bound variable: recurse into children
              (rewrite-subexpressions pattern replacement schema-vars conditions
                                      expr local-ctx)))
        ;; No top-level match: recurse into children
        (rewrite-subexpressions pattern replacement schema-vars conditions
                                expr local-ctx))))

(define (rewrite-subexpressions pattern replacement schema-vars conditions
                                expr local-ctx)
  (cond
    ;; Atoms and non-pair non-functoid: no children to rewrite
    ((and (not (pair? expr)) (not (functoid? expr)))
     (cons expr '()))
    ;; Functoid record: rewrite domain expressions and body (avoid schema-var capture)
    ((functoid? expr)
     (let* ((bindings (functoid-bindings expr))
            (bvars    (map car bindings))
            ;; Rewrite each domain (outer scope, no new lc)
            (rdoms    (map (lambda (b)
                             (rewrite-expr pattern replacement schema-vars conditions
                                           (cdr b) local-ctx))
                           bindings))
            ;; Rewrite body; skip if any bvar is a schema-var (avoid unsound capture).
            ;; Drop ctx assumptions shadowed by the lambda's bvars before descending.
            (rbody    (if (let lp ((bvs bvars))
                            (and (not (null? bvs))
                                 (or (member (car bvs) schema-vars)
                                     (lp (cdr bvs)))))
                          (cons (functoid-body expr) '())
                          (rw--under-binder bvars
                            (lambda ()
                              (rewrite-expr pattern replacement schema-vars conditions
                                            (functoid-body expr)
                                            (lc-drop-shadowed bvars local-ctx))))))
            (new-bindings (map cons bvars (map car rdoms)))
            (minors   (append (apply append (map cdr rdoms)) (cdr rbody))))
       (cons (make-functoid (functoid-kind expr) new-bindings (car rbody))
             minors)))
    ;; Pair expressions
    (else
     (let ((head (car expr)))
       ;; Helper: rewrite child at index i with the appropriate local context.
       (define (rw-child i child)
         (rewrite-expr pattern replacement schema-vars conditions
                       child
                       (lc-extend expr i local-ctx)))
       (case head
         ((NOT CHOICE MAKE-SET LENGTH)
          (let ((r (rw-child 0 (cadr expr))))
            (cons (list head (car r)) (cdr r))))

         ;; Binary connectives with lc-increment on right child.  The LEFT child is rewritten
         ;; FIRST, and an OR's right disjunct is rewritten under NOT of the REWRITTEN left
         ;; (2026-10-09, the META session's finding 0; the user's decision): with both disjuncts
         ;; rewritten under the negation of the other's ORIGINAL form, one step took
         ;; NOT(0 = 0 or 0 = 0) to NOT(FALSITY or FALSITY).  Threaded, the step factors as two
         ;; single-position rewrites, A or B <-> A' or B (under NOT B) <-> A' or B' (under NOT A').
         ;; IMPLIES and AND give the left child no increment, so for them the order is immaterial.
         ((IMPLIES AND OR)
          (let* ((rl (rw-child 0 (cadr expr)))
                 (rr (if (eq? head 'OR)
                         (rewrite-expr pattern replacement schema-vars conditions
                                       (caddr expr)
                                       (cons `(NOT ,(car rl)) local-ctx))
                         (rw-child 1 (caddr expr)))))
            (cons (list head (car rl) (car rr))
                  (append (cdr rl) (cdr rr)))))

         ;; Binary predicates/connectives with no lc-increment
         ((IFF = == IN COMPLEMENT-IN)
          (let ((rl (rw-child 0 (cadr expr)))
                (rr (rw-child 1 (caddr expr))))
            (cons (list head (car rl) (car rr))
                  (append (cdr rl) (cdr rr)))))

         ;; FUN: arity 2 (domain only) or arity 3 (domain + codomain)
         ((FUN)
          (let loop ((args (cdr expr)) (new '()) (minors '()))
            (if (null? args)
                (cons (cons head (reverse new)) minors)
                (let ((r (rewrite-expr pattern replacement schema-vars conditions
                                       (car args) local-ctx)))
                  (loop (cdr args)
                        (cons (car r) new)
                        (append minors (cdr r)))))))

         ((POWER)
          (let loop ((args (cdr expr)) (new '()) (minors '()))
            (if (null? args)
                (cons (cons head (reverse new)) minors)
                (let ((r (rewrite-expr pattern replacement schema-vars conditions
                                       (car args) local-ctx)))
                  (loop (cdr args)
                        (cons (car r) new)
                        (append minors (cdr r)))))))

         ((LIST CARTESIAN UNION INTERSECTION)
          (let loop ((args (cdr expr)) (new '()) (minors '()))
            (if (null? args)
                (cons (cons head (reverse new)) minors)
                (let ((r (rewrite-expr pattern replacement schema-vars conditions
                                       (car args) local-ctx)))
                  (loop (cdr args)
                        (cons (car r) new)
                        (append minors (cdr r)))))))

         ;; NTH: no special case -- an occurrence inside the INDEX is rewritten
         ;; like any other argument, by the general compound branch below.
         ;; See free-vars (expressions.scm).  (2026-08-04)

         ((SEP BIG-UNION)
          ;; (SEP x A p) — A is outer scope; p has x bound.  Drop ctx
          ;; assumptions shadowed by x for the body recursion.
          ;; (BIG-UNION z A body) has the SAME shape and joined this case on 2026-09-20.
          ;; Until then it fell to the general-compound branch below, which rewrote the
          ;; body under the AMBIENT local context: a conditional macete could fire on the
          ;; bound z with its condition discharged by an OUTER z (`z in NN implies ...
          ;; BIG-UNION(z, S, z + 0) ...' rewrote the body to z), and the binder position
          ;; itself was open to rewriting.  Found by the independent macete checker
          ;; (batch 10-C); no library proof exercised it.
          (let* ((bv (cadr expr))
                 (ra (rewrite-expr pattern replacement schema-vars conditions
                                   (caddr expr) local-ctx))
                 (rp (if (member bv schema-vars)
                         (cons (cadddr expr) '())
                         (rw--under-binder (list bv)
                           (lambda ()
                             (rewrite-expr pattern replacement schema-vars conditions
                                           (cadddr expr)
                                           (lc-drop-shadowed (list bv) local-ctx)))))))
            (cons `(,head ,bv ,(car ra) ,(car rp))
                  (append (cdr ra) (cdr rp)))))

         ((FORALL FORSOME IOTA COMP)
          ;; Drop ctx assumptions shadowed by bv before descending into body.
          (let ((bv   (cadr expr))
                (body (caddr expr)))
            (if (member bv schema-vars)
                (cons expr '())
                (let ((r (rw--under-binder (list bv)
                           (lambda ()
                             (rewrite-expr pattern replacement schema-vars conditions
                                           body
                                           (lc-drop-shadowed (list bv) local-ctx))))))
                  (cons (list head bv (car r)) (cdr r))))))

         ((VNB-LAMBDA)
          ;; Symbolic lambda binder: refuse to rewrite under it if any bound
          ;; var coincides with a schema-var (would capture); otherwise recurse
          ;; into the body, dropping ctx assumptions shadowed by the bvars.
          (let* ((bind-spec (cadr expr))
                 (dom       (caddr expr))
                 (body      (cadddr expr))
                 (bvars     (vnb-lambda-bvars bind-spec)))
            (if (let loop ((bs bvars))
                  (cond ((null? bs) #f)
                        ((member (car bs) schema-vars) #t)
                        (else (loop (cdr bs)))))
                (cons expr '())
                ;; The DOMAIN is outside the binder, so it is rewritten in the
                ;; ambient local-ctx, like SEP's and BIG-UNION's A.
                (let* ((rd (rewrite-expr pattern replacement schema-vars conditions
                                         dom local-ctx))
                       (r  (rw--under-binder bvars
                             (lambda ()
                               (rewrite-expr pattern replacement schema-vars conditions
                                             body
                                             (lc-drop-shadowed bvars local-ctx))))))
                  (cons (list 'VNB-LAMBDA bind-spec (car rd) (car r))
                        (append (cdr rd) (cdr r)))))))

         (else
          ;; General compound.  Head may itself be a pair (e.g. ((MUL m) a b))
          ;; — rewrite into it too; symbol heads pass through unchanged.
          (let* ((rh        (if (pair? head)
                                (rewrite-expr pattern replacement schema-vars
                                              conditions head local-ctx)
                                (cons head '())))
                 (new-head  (car rh))
                 (head-mins (cdr rh)))
            (let loop ((args (cdr expr)) (new '()) (minors head-mins))
              (if (null? args)
                  (cons (cons new-head (reverse new)) minors)
                  (let ((r (rewrite-expr pattern replacement schema-vars conditions
                                         (car args) local-ctx)))
                    (loop (cdr args)
                          (cons (car r) new)
                          (append minors (cdr r)))))))))))))

;; The rewriter's binder vocabulary.  BIG-UNION was missing from it until
;; 2026-09-20 and the body was rewritten under the AMBIENT local context; the
;; gate that now watches this list is binder-walker-audit (audit.scm).
(declare-binder-walker! 'rewrite-subexpressions
                        '(FORALL FORSOME IOTA COMP SEP BIG-UNION VNB-LAMBDA))

;;; -----------------------------------------------------------------------
;;; Elementary macete: built from a theorem

;;; SOUNDNESS check (REVIEW.md S-10): a schema-var that appears in conditions
;;; or replacement but NOT in the source pattern would be left unbound by the
;;; matcher; condition-holds? would then match against any local-ctx
;;; assumption that coincidentally used the same symbol name.  Returns the
;;; list of rogue vars (empty list = clean).
(define (theorem-rogue-schema-vars schema-vars conditions source replacement)
  (let ((src-fvs   (free-vars source))
        (extra-fvs (apply append
                          (cons (free-vars replacement)
                                (map free-vars conditions)))))
    (filter (lambda (v)
              (and (member v schema-vars)
                   (not (member v src-fvs))))
            extra-fvs)))

;;; Inert macete: never fires.  Returned for theorems whose macete form is
;;; unsound (see S-10) so the THEOREM stays registered in *theorem-table*
;;; and is usable via theorem-assumption + manual instantiation, while the
;;; broken rewrite is silently skipped.
(define (inert-macete) (lambda (sqn) #f))

;;; Log of theorems whose macete form was unsound (S-10) and was therefore
;;; replaced with `inert-macete`.  The theorem itself is still registered in
;;; *theorem-table* and usable via (ta 'name) / backchain / instantiation;
;;; only the rewrite-rule installation is skipped.  Call (display-inert-macetes)
;;; to enumerate.
(define *inert-macetes* '())

;;; DELIBERATELY named-only.  A different failure from S-10, and the difference
;;; matters: S-10 catches a rewrite that would be UNSOUND, this catches one that
;;; is perfectly sound and ruinous to fire AUTOMATICALLY.
;;;
;;; The motivating case is `app-graph' (library.scm), which defines application as
;;; the description over the graph.  Its left-hand side is a bare application
;;; `(f x)' with both f and x schema variables, so as a live macete it matches
;;; EVERY application in EVERY goal and rewrites each into an IOTA -- every
;;; `mac' anywhere would detonate.  The theorem is wanted; the automatic rewrite
;;; is not.
;;;
;;; Declare BEFORE the theorem is installed.  A named-only theorem stays fully
;;; usable by name: `ta', `fact', backchain, manual instantiation.
(define *named-only-macetes* '())

;;; A declaration made AFTER the theorem is installed is a NO-OP, and silently
;;; so: `install-theorem!' consults *named-only-macetes* while it builds the
;;; rewrite, so by the time a later `declare-named-only!' runs the live macete
;;; is already in *macete-table* and the `-rev' companion already minted.
;;; Three declarations sat dead exactly that way (sqn-membership,
;;; binary-minus-def, binary-divide-def, found 2026-09-20 by reading the order
;;; of the forms).  The predicate below is the test; the list records every
;;; late call, and load.scm/the suite keep it at zero.
(define *named-only-late-declarations* '())

(define (named-only-declared-too-late? name)
  (and (symbol? name)
       (or (and (hash-table-ref/default *macete-table* name #f) #t)
           (and (hash-table-ref/default *theorem-table* name #f) #t))))

(define (declare-named-only! name reason)
  ;; WARN, loudly, when the horse has already bolted (see above).
  (when (named-only-declared-too-late? name)
    (set! *named-only-late-declarations*
          (cons name *named-only-late-declarations*))
    (display ";VNB warning: declare-named-only!: ")
    (display name)
    (display " is already installed -- its macete is LIVE and this declaration\n")
    (display ";              has no effect.  Declare it BEFORE the install.\n"))
  (set! *named-only-macetes* (cons (cons name reason) *named-only-macetes*))
  ;; the -rev companion (install-theorem! mints one for a symmetric core) must
  ;; be suppressed too, or the reverse direction fires on every IOTA instead.
  (let ((rev (string->symbol (string-append (symbol->string name) "-rev"))))
    (set! *named-only-macetes* (cons (cons rev reason) *named-only-macetes*)))
  name)

(define (named-only-macete? name)
  (and (symbol? name) (assq name *named-only-macetes*)))

(define (display-named-only-macetes)
  (if (null? *named-only-macetes*)
      (display "No named-only macetes.\n")
      (for-each (lambda (e)
                  (display "  ") (display (car e))
                  (display " -- ") (display (cdr e)) (newline))
                (reverse *named-only-macetes*))))

;;; Prenex normalization for macete generation.
;;;
;;; strip-foralls peels only LEADING quantifiers.  A theorem whose
;;; rewrite-bearing IFF/= is buried under an IMPLIES or AND --- e.g.
;;;   (FORALL a b (IMPLIES (AND ...) (FORALL x (IFF ...))))
;;; --- hides its FORALL x, so extract-rewrite-patterns never sees the IFF
;;; and falls through to the degenerate (replacement = TRUTH) macete.
;;;
;;; prenex-positive pulls FORALLs occurring in POSITIVE position to the
;;; front.  The transforms are logical equivalences:
;;;   (IMPLIES H (FORALL x P))  ==  (FORALL x (IMPLIES H P))   [x not free in H]
;;;   (AND A (FORALL x P))      ==  (FORALL x (AND A P))       [x not free in A]
;;; A clashing x is alpha-renamed first.  We descend ONLY through positive
;;; positions: the consequent of IMPLIES and both sides of AND.  We do NOT
;;; pull through an IMPLIES antecedent, OR, NOT, or IFF --- a FORALL there is
;;; not in positive position and the pull would be unsound.  Macete-yielding
;;; theorems are universally-quantified implications/iffs, so every buried
;;; FORALL we care about is positive.
(define (prenex-positive f)
  (cond
    ((not (pair? f)) f)
    ((eq? (car f) 'FORALL)
     `(FORALL ,(cadr f) ,(prenex-positive (caddr f))))
    ((eq? (car f) 'IMPLIES)
     (let ((h (cadr f))
           (c (prenex-positive (caddr f))))
       (if (and (pair? c) (eq? (car c) 'FORALL))
           (let* ((x      (cadr c))
                  (body   (caddr c))
                  (clash  (member x (free-vars h)))
                  (x*     (if clash (generate-uninterned-symbol x) x))
                  (body*  (if clash (subst-free x x* body) body)))
             `(FORALL ,x* ,(prenex-positive `(IMPLIES ,h ,body*))))
           `(IMPLIES ,h ,c))))
    ((eq? (car f) 'AND)
     (let ((a (prenex-positive (cadr f)))
           (b (prenex-positive (caddr f))))
       (cond
         ((and (pair? a) (eq? (car a) 'FORALL))
          (let* ((x     (cadr a))
                 (body  (caddr a))
                 (clash (member x (free-vars b)))
                 (x*    (if clash (generate-uninterned-symbol x) x))
                 (body* (if clash (subst-free x x* body) body)))
            `(FORALL ,x* ,(prenex-positive `(AND ,body* ,b)))))
         ((and (pair? b) (eq? (car b) 'FORALL))
          (let* ((x     (cadr b))
                 (body  (caddr b))
                 (clash (member x (free-vars a)))
                 (x*    (if clash (generate-uninterned-symbol x) x))
                 (body* (if clash (subst-free x x* body) body)))
            `(FORALL ,x* ,(prenex-positive `(AND ,a ,body*)))))
         (else `(AND ,a ,b)))))
    (else f)))

(define (theorem->elementary-macete theorem-formula #!optional name)
  (let-values (((schema-vars core)
                (strip-foralls (prenex-positive theorem-formula))))
    (let-values (((conditions source replacement)
                  (extract-rewrite-patterns core)))
      (let ((rogue (theorem-rogue-schema-vars schema-vars conditions
                                              source replacement)))
        (cond
          ((and (not (default-object? name)) (named-only-macete? name))
           (inert-macete))               ; sound, but must not fire on its own
          ((not (null? rogue))
           ;; rogue-var check runs on the original names for a readable report
           (set! *inert-macetes*
             (cons (cons (if (default-object? name) '<anonymous> name) rogue)
                   *inert-macetes*))
           (inert-macete))
          (else
           ;; Gensym the schema variables so they cannot collide with object
           ;; variables in a goal.  The rewriter's binder guards
           ;; (member bv schema-vars) at FORALL/FORSOME/IOTA/SEP/lambda then
           ;; never spuriously refuse to descend just because a goal's bound
           ;; variable happens to share a name with a schema variable.
           (let* ((renaming (map (lambda (v)
                                   (cons v (generate-uninterned-symbol v)))
                                 schema-vars))
                  (rename   (lambda (e)
                              (let loop ((rs renaming) (e e))
                                (if (null? rs)
                                    e
                                    (loop (cdr rs)
                                          (subst-free (caar rs) (cdar rs) e)))))))
             (make-elementary-macete
              (map cdr renaming)
              (map rename conditions)
              (rename source)
              (rename replacement)
              (if (default-object? name) '<anonymous> name)))))))))

(define (display-inert-macetes)
  (cond
    ((null? *inert-macetes*)
     (display "No inert macetes.\n"))
    (else
     (display ";; ")
     (display (length *inert-macetes*))
     (display " theorem(s) registered as named-only (macete form unsound, S-10):\n")
     (for-each
       (lambda (entry)
         (display ";;   ")
         (display (car entry))
         (display " -- rogue schema vars: ")
         (write (cdr entry))
         (newline))
       (reverse *inert-macetes*)))))

(define (strip-foralls formula)
  (let loop ((f formula) (vars '()))
    (if (and (pair? f) (eq? (car f) 'FORALL))
        (loop (caddr f) (cons (cadr f) vars))
        (values (reverse vars) f))))

;; Peel ALL leading IMPLIES antecedents into the condition list, then read the
;; equation.  Handles both the flat shape (IMPLIES (AND c1 c2 ...) (= L R)) and
;; the CURRIED/nested shape (IMPLIES c1 (IMPLIES c2 (IMPLIES c3 (= L R)))) that
;; the `tf' helper produces -- the shape almost every conditional support (all
;; the finsum rearrangement lemmas) is written in.  The old version peeled only
;; ONE IMPLIES, so a curried lemma left source = the inner nested-IMPLIES and
;; replacement = TRUTH: a dead macete that never matched its own LHS, silently
;; forcing those lemmas to be usable only through forward `fact'.  Each peeled
;; antecedent is flatten-and'd so a mixed (IMPLIES (AND a b) (IMPLIES c ...))
;; still splits cleanly.  The extracted conditions become minor premises.
(define (extract-rewrite-patterns core)
  (let loop ((core core) (conditions '()))
    (cond
      ((and (pair? core) (eq? (car core) 'IMPLIES))
       (loop (binary-right core)
             (append conditions (flatten-and (binary-left core)))))
      (else
       (let-values (((s r) (extract-equation core)))
         (values conditions s r))))))

(define (flatten-and f)
  (if (and (pair? f) (eq? (car f) 'AND))
      (append (flatten-and (binary-left f))
              (flatten-and (binary-right f)))
      (list f)))

(define (extract-equation f)
  (cond
    ((and (pair? f) (eq? (car f) '=))
     (values (binary-left f) (binary-right f)))
    ;; quasi-equality rewrites just like = : quasi-equal terms are
    ;; interchangeable (same definedness, same value), so a `==' macete is a
    ;; sound rewrite rule.  Needed since the partial-op DEFINING equations
    ;; (binplus-apply, nary-*, ...) are stated with == (true off-domain too).
    ((and (pair? f) (eq? (car f) '==))
     (values (binary-left f) (binary-right f)))
    ((and (pair? f) (eq? (car f) 'IFF))
     (values (binary-left f) (binary-right f)))
    (else
     (values f 'TRUTH))))

;;; THE RULE TAG CARRIES THE NAME (2026-09-20, batch 10-C).
;;;
;;; The tag used to be `(macete SOURCE REPLACEMENT)'.  It said WHAT was rewritten
;;; and said nothing about WHY: no reader of the graph could tell which installed
;;; theorem (or definition) licensed the step, so no checker could confirm that
;;; L -> R is an instance of anything the library holds.  The tag is now
;;;
;;;     (macete NAME SOURCE REPLACEMENT)
;;;
;;; where NAME is the name the macete is registered under in *macete-table* --
;;; the theorem's name for a theorem-derived macete, the accessor / functoid /
;;; functor-projection name for the three definitional macetes structures.scm
;;; builds directly.  `rule-tag-head' still returns `macete', so *rules-applied*,
;;; kernel-rules-audit, the kernel map and tactics-help are unaffected; the one
;;; reader that took the tag apart positionally (proof-rules, suggest.scm) was
;;; moved on by one.  `<anonymous>' is the name of a macete built outside
;;; install-macete! (only the S-10 fixture in test-suite.scm does that).
(define (make-elementary-macete schema-vars conditions source replacement
                                #!optional name owed-terms)
  (let ((mac-name (if (default-object? name) '<anonymous> name))
        ;; the terms whose definedness every firing owes (FPROJ, 2026-10-23; *rewrite-owed-terms*)
        (owed     (if (default-object? owed-terms) '() owed-terms)))
   (lambda (sqn)
    (let* ((asms      (sequent-node-assumptions sqn))
           (goal      (sequent-node-assertion   sqn))
           (g         (wff-formula goal))
           (dg        (sqn-dg sqn))
           ;; Seed the local context with the sequent's current assumptions.
           (local-ctx (map wff-formula asms))
           (result    (fluid-let ((*rewrite-owe-definedness?* (rw--theorem-macete? mac-name))
                                      (*rewrite-owed-terms* owed))
                        (rewrite-expr source replacement schema-vars
                                      conditions g local-ctx))))
      (let ((new-g       (car result))
            (minor-prems (cdr result)))
        (if (alpha-equiv? new-g g)
            #f
            (let ((new-subgoals
                   (cons (make-sequent asms (wff-child goal new-g))
                         (map (lambda (mp)
                                (make-sequent asms (wff-child goal mp)))
                              minor-prems))))
              (rw--note-owed-minors!
               (dg-apply-rule! dg `(macete ,mac-name ,source ,replacement)
                               new-subgoals sqn)))))))))

;;; -----------------------------------------------------------------------
;;; Compound macete constructors

(define (macete-series . macetes)
  (lambda (sqn)
    (let loop ((ms macetes))
      (cond
        ((null? ms) #t)
        (else
         (let ((result ((car ms) sqn)))
           (if result
               (loop (cdr ms))
               #f)))))))

(define (macete-repeat macete)
  (lambda (sqn)
    (let loop ((changed #f))
      (let ((result (macete sqn)))
        (if result
            (loop #t)
            changed)))))

(define (macete-try macete)
  (lambda (sqn)
    (macete sqn)
    #t))

(define (macete-choice . macetes)
  (lambda (sqn)
    (let loop ((ms macetes))
      (if (null? ms)
          #f
          (let ((r ((car ms) sqn)))
            (if r r (loop (cdr ms))))))))

;;; -----------------------------------------------------------------------
;;; Install-theorem: registers a theorem and its macete

(if (not (hash-table? *theorem-table*)) (error "no theorem table"))      ; made in expressions.scm

;;; name -> the source pathname where it was installed (current-load-pathname at
;;; install time).  Used by the browser topic pages to link each entry to the
;;; .scm file that states/proves it.  #f-valued (REPL installs) entries skipped.
(define *theorem-source* (make-equal-hash-table))

;;; Memo of each lemma's conclusion-fingerprint at the default depth (the key
;;; the backchain-candidate scan recomputes per call).  A lemma's conclusion
;;; never changes once installed, so this turns the hot retrieval loop (scout /
;;; auto-prove sweep, suggest-backchain-candidates) from O(corpus) fingerprint
;;; recomputes per node into O(corpus) hash lookups.  Filled lazily by
;;; `lemma-fingerprint' (interactive.scm); invalidated here on (re)install.
(define *lemma-fingerprint-memo* (make-equal-hash-table))   ; name -> fp

;;; Names of results established by proof (prove-and-install! / cmd-qed),
;;; as opposed to axioms.  Used by (catalog) to split the registry.
(define *proven-theorem-names* '())

(define (register-proven-theorem! name)
  (unless (memq name *proven-theorem-names*)
    (set! *proven-theorem-names* (cons name *proven-theorem-names*))))

;;; Names of results in the PROOF SUPPORT SET: claimed-provable results
;;; we accept without a mechanical proof in VNB.  They are logically
;;; treated the same as axioms or theorems (usable as assumptions, install
;;; macetes), but tracked separately by (catalog) so the distinction is
;;; visible.  Examples include classical results (e.g. Well-Ordering)
;;; that are too expensive to mechanize and not in active doubt.
(define *support-theorem-names* '())

(define (rev-name-of name)
  (string->symbol (string-append (symbol->string name) "-rev")))

;;; -rev companion -> the forward theorem install-theorem! minted it from.
;;; Written at MINT TIME (install-theorem!, below), beside the code that chose
;;; the name, so it cannot drift from the naming convention the way a
;;; `-rev'-suffix fallback in debt-of would.
;;;
;;; Read by debt-of / oracles-of / proof-citations-of (proof-debt.scm), which is
;;; the whole reason it exists.  A companion is stamped with its forward's
;;; PROVENANCE (register-provenance!, above) but was given no bill of its own, so
;;; debt-of took the `proven' branch, found no *proof-debt* entry and returned
;;; the empty bill: `(mac 'binomial-theorem-rev)' cost NOTHING where
;;; `(mac 'binomial-theorem)' cost twelve leaves, for the same fact spelled
;;; backwards.  The companion is not a separate theorem; its debt IS the
;;; forward's, exactly as *view-specialized-source* says of a view companion.
(define *rev-companion-source* (make-equal-hash-table))

(define (rev-companion-source name)
  (hash-table-ref/default *rev-companion-source* name #f))

;;; The -rev companion minted from NAME, or #f.  An installed statement that is merely SPELLED
;;; NAME-rev is a fact of its own (2026-12-16): it takes nothing from NAME.
(define (rev-companion-of name)
  (let ((rev (rev-name-of name)))
    (and (eq? (rev-companion-source rev) name)
         (hash-table-ref/default *theorem-table* rev #f)
         rev)))

(define (register-support-theorem! name)
  (unless (memq name *support-theorem-names*)
    (set! *support-theorem-names* (cons name *support-theorem-names*)))
  ;; The auto-generated -rev companion is the same fact flipped; if it exists,
  ;; it belongs to the PSS alongside its forward (else it orphans as an
  ;; asserted/not-PSS leaf -- the early "fuzzy border" leak).
  (let ((rev (rev-companion-of name)))
    (when (and rev (not (memq rev *support-theorem-names*)))
      (set! *support-theorem-names* (cons rev *support-theorem-names*)))))

;;; -----------------------------------------------------------------------
;;; WARRANTS -- the grounds on which we accept a statement.
;;;
;;; Any axiom / PSS entry / theorem may carry a WARRANT: a record
;;; (kind . text) saying WHY we are entitled to assert it.  This makes the
;;; library's epistemic status explicit and honest -- "asserted as an axiom"
;;; otherwise hides whether the thing is a deep classical theorem, a
;;; one-line triviality not yet ground out, or a genuine primitive.  Warrant
;;; kinds, weakest to strongest:
;;;
;;;   hand-wave  -- heuristic / plausibility argument; convincing, not rigorous.
;;;   well-known -- a standard textbook fact, asserted without argument.
;;;   reference  -- cites a specific source (named in the text).
;;;   informal   -- a rigorous paper-proof exists (often sketched in the text
;;;                 or the file comment), just not mechanized in VNB.
;;;   proof      -- a machine-checked VNB proof exists.
;;;
;;; A warrant is a promissory note, not a permanent verdict: any weaker kind
;;; may later be discharged into `proof'.  Nothing logical hangs on it -- it
;;; is metadata for review and triage.
(define *warrant-kinds* '(hand-wave well-known reference informal proof))

;;; -----------------------------------------------------------------------
;;; BOOK REGISTRY -- the sources a `reference' warrant may cite.
;;;
;;; A reference splits into two jobs that were being conflated in the free
;;; text.  A HUMAN citation -- a named/numbered result, edition-stable
;;; ("Lang, Algebra, Prop. II.2.1"), what a person reads and re-finds on any
;;; edition.  And an optional MACHINE anchor -- {book-key, page} -- a tool
;;; resolves against the PDF the user actually holds.  ONE registry carries
;;; both: a short key -> the book's cite name + title (+ edition, + local PDF).
;;;
;;;   (cite-book! 'lang "Lang" "Algebra" "3rd ed." "/home/ubuntu/books/lang.pdf")
;;;   (warrant! 'foo 'reference '(lang "Prop. II.2.1"))       ; human only
;;;   (warrant! 'foo 'reference '(lang "Prop. II.2.1" 87))    ; + page anchor
;;;
;;; DELIBERATELY additive and reversible: a reference locator may still be a
;;; bare STRING (the pre-registry form, 158 legacy entries), in which case it
;;; is the human citation verbatim -- no key, no anchor.  Nothing is migrated;
;;; if the discipline proves unworkable, the registry lifts out cleanly.
(define-record-type <book>
  (make-book bkey name title edition pdf-path)
  book?
  (bkey     book-key)
  (name     book-name)                  ; short cite name, e.g. "Lang"
  (title    book-title)                 ; e.g. "Algebra"
  (edition  book-edition)               ; e.g. "3rd ed."  (NOT in the inline cite)
  (pdf-path book-pdf-path))             ; local PDF, or #f when not yet on disk

(define *books* (make-equal-hash-table))   ; key-symbol -> <book>

(define (register-book! key name title edition pdf-path)
  (define (blank? s) (or (not s) (and (string? s) (string-null? s))))
  (hash-table-set! *books* key
    (make-book key name
               (and (not (blank? title)) title)
               (and (not (blank? edition)) edition)
               (and (not (blank? pdf-path)) pdf-path)))
  key)

(define (book-of key) (hash-table-ref/default *books* key #f))

;;; "Lang, Algebra" -- short name plus title (title dropped if absent).  Falls
;;; back to the bare key string when the book was never registered.
(define (book-cite-name bk key)
  (if bk
      (if (book-title bk)
          (string-append (book-name bk) ", " (book-title bk))
          (book-name bk))
      (symbol->string key)))

;;; Parse a reference locator (as passed to warrant! with kind 'reference).
;;; Returns (values HUMAN-STRING ANCHOR) where ANCHOR is #f or (book-key . page):
;;;   STRING             -- legacy: HUMAN = the string verbatim, ANCHOR = #f.
;;;   (KEY LOCATOR)      -- HUMAN = "<cite-name>, <LOCATOR>", ANCHOR = #f.
;;;   (KEY LOCATOR PAGE) -- additionally ANCHOR = (KEY . PAGE).
;;; An unregistered KEY warns (like an unknown warrant kind) but still renders.
(define (reference-parse loc)
  (cond
    ((string? loc) (values loc #f))
    ((and (pair? loc) (symbol? (car loc)))
     (let* ((key   (car loc))
            (where (and (pair? (cdr loc)) (cadr loc)))
            (page  (and (pair? (cdr loc)) (pair? (cddr loc)) (caddr loc)))
            (bk    (book-of key)))
       (unless bk
         (display ";; WARNING: reference cites unregistered book ")
         (write key) (display " -- register it with (cite-book! ...)") (newline))
       (values (if (and where (not (string-null? where)))
                   (string-append (book-cite-name bk key) ", " where)
                   (book-cite-name bk key))
               (and page (cons key page)))))
    (else
     (display ";; WARNING: malformed reference locator ") (write loc) (newline)
     (values (call-with-output-string (lambda (p) (write loc p))) #f))))

(define *reference-anchors* (make-equal-hash-table))  ; name -> (book-key . page)
(define (reference-anchor-of name)
  (hash-table-ref/default *reference-anchors* name #f))

;;; -----------------------------------------------------------------------
;;; REST-ON GRAPH -- declared logical dependencies of ASSERTED theorems.
;;;
;;; An asserted (e.g. reference-warranted) theorem has no VNB proof, so it is a
;;; LEAF in the proof-citation graph: the cycle checker cannot see that its
;;; TEXTBOOK proof rests on other base theorems, hence cannot catch a circular
;;; reference base.  (rests-on! 'R '(A B)) records that R's cited proof depends
;;; on A and B -- asserted metadata (the machine enforces the declared order is
;;; acyclic; it cannot verify the claim itself).  proof-debt.scm's
;;; proof-citations-of reads this for NON-proven nodes, so the SAME
;;; proof-cycle-check then walks the asserted base too, and a new proof is
;;; non-circular by construction (unreachable from its own declared base).  A
;;; proven node ignores its rests-on (its real proof citations supersede the
;;; declaration).  Undeclared => a sink, exactly as before.  Storage lives here
;;; (loaded early, before any citing file); proof-debt.scm does the walking.
(define *rests-on-graph* (make-equal-hash-table))   ; name -> (dep ...)

(define (register-rests-on! name deps)
  (unless (list? deps)
    (display ";; WARNING: rests-on for ") (write name)
    (display " expects a list of theorem names, got ") (write deps) (newline))
  (hash-table-set! *rests-on-graph* name (if (list? deps) deps '()))
  name)

(define (rests-on-of name)
  (hash-table-ref/default *rests-on-graph* name '()))

(define (rests-on-declared-names)
  (hash-table-keys *rests-on-graph*))

;;; rests-on deps that name no installed theorem -- typo guard, since a mistyped
;;; dep would silently be a sink and weaken the cycle check.  Returns a list of
;;; (declaring-name . bad-dep).  Soft-nudged at load-end (all names installed by
;;; then; a forward reference during load is not yet resolvable, so check late).
(define (rests-on-unknown-deps)
  (let ((bad '()))
    (hash-table-walk *rests-on-graph*
      (lambda (name deps)
        (for-each (lambda (d)
                    (unless (hash-table-ref/default *theorem-table* d #f)
                      (set! bad (cons (cons name d) bad))))
                  deps)))
    (reverse bad)))

(define *warrants* (make-equal-hash-table))   ; name -> (kind . text)

(define (register-warrant! name kind text)
  (unless (memq kind *warrant-kinds*)
    (display ";; WARNING: unknown warrant kind ")
    (write kind) (display " for ") (write name)
    (display " -- expected one of ")
    (write *warrant-kinds*) (newline))
  ;; For 'reference, TEXT may be a structured locator (book-key ...): resolve
  ;; it to the human citation stored/rendered as before, and stash any machine
  ;; anchor separately.  A bare string passes through untouched (legacy form),
  ;; so every existing warrant and every renderer is unaffected.
  ;; A SECOND warrant for the same name must not silently DOWNGRADE it.
  ;; Nine facts were downgraded exactly that way (found 2026-08-05):
  ;; card-singleton, finsum-empty, finsum-singleton, union-empty-left and the
  ;; five ord-segment-* each carry an `informal' warrant in their own file --
  ;; several naming an archived MACHINE PROOF -- and theorem-library/
  ;; founder-warrants.scm, which loads later, re-warranted them `well-known'.
  ;; Since `informal' OUTRANKS `well-known' (a rigorous paper proof beats a
  ;; textbook fact asserted with no argument -- the order is
  ;; (cons 'none *warrant-kinds*), which is what proof-debt's *pd-trust-order*
  ;; is defined as), every bill
  ;; citing them reported a WORSE tier than the library can justify.
  ;; So: keep the better warrant, and say so.  A deliberate downgrade is still
  ;; possible -- it just has to be visible.
  (let* ((old (hash-table-ref/default *warrants* name #f))
         (rank (lambda (k) (let loop ((ks (cons 'none *warrant-kinds*)) (i 0))
                             (cond ((null? ks) 0)
                                   ((eq? (car ks) k) i)
                                   (else (loop (cdr ks) (+ i 1)))))))
         (downgrade? (and old (memq kind *warrant-kinds*)
                          (memq (car old) *warrant-kinds*)
                          (< (rank kind) (rank (car old))))))
    (when downgrade?
      (display ";VNB warning: warrant! would DOWNGRADE ") (display name)
      (display " from ") (display (car old)) (display " to ") (display kind)
      (display " -- keeping ") (display (car old))
      (display " (a later warrant may only improve a fact's standing;")
      (display " to lower it, remove the better one).\n")))
  (let ((text* text) (anchor #f))
    (when (eq? kind 'reference)
      (call-with-values (lambda () (reference-parse text))
        (lambda (human a) (set! text* human) (set! anchor a))))
    (let* ((old (hash-table-ref/default *warrants* name #f))
           (rank (lambda (k) (let loop ((ks (cons 'none *warrant-kinds*)) (i 0))
                               (cond ((null? ks) 0)
                                     ((eq? (car ks) k) i)
                                     (else (loop (cdr ks) (+ i 1)))))))
           (keep-old? (and old (memq kind *warrant-kinds*)
                           (memq (car old) *warrant-kinds*)
                           (< (rank kind) (rank (car old))))))
      (unless keep-old?
        (hash-table-set! *warrants* name (cons kind text*))))
    (if anchor
        (hash-table-set! *reference-anchors* name anchor)
        (hash-table-delete! *reference-anchors* name))
    ;; Propagate the warrant to the auto-generated -rev companion (same fact,
    ;; flipped), so warranting a forward doesn't leave its reverse unwarranted.
    (let ((rev (rev-companion-of name)))
      (when rev
        (hash-table-set! *warrants* rev (cons kind text*))
        (when anchor (hash-table-set! *reference-anchors* rev anchor)))))
  name)

(define (warrant-of name)
  (hash-table-ref/default *warrants* name #f))

;;; -----------------------------------------------------------------------
;;; Case-fold shadowing audit.  The reader case-folds symbols, so a binder pair
;;; differing only in case (FORALL N ... FORSOME n) collapses to the SAME name:
;;; the inner binder then shadows the outer, silently changing the formula
;;; (cluster-point, difference-membership).  After the read, that collision is
;;; ALWAYS "a binder whose variable is already in scope" -- so walking every
;;; installed formula with the kernel's full binder vocabulary and flagging any
;;; in-scope rebinding is a COMPLETE check for the class: zero hits => zero
;;; case-fold collisions in the library.  (def-predicate stores params as outer
;;; FORALL binders, so binder-vs-parameter collisions are covered too.)
;;; Authoritative complement to scan-case-fold.py (source-level, parser-limited).
(define (wff-shadowing-binders e)
  (let ((hits '()))
    (define (bind v scope where)
      (when (memq v scope) (set! hits (cons (list where v) hits)))
      (cons v scope))
    (define (walk e scope)
      (cond
        ((functoid? e)
         (let ((scope* (fold-left (lambda (s b) (bind (car b) s 'FUNCTOID))
                                  scope (functoid-bindings e))))
           (for-each (lambda (b) (walk (cdr b) scope)) (functoid-bindings e))
           (walk (functoid-body e) scope*)))
        ((not (pair? e)) #t)
        (else
         (case (car e)
           ((FORALL FORSOME COMP IOTA)            ; (OP var body)
            (walk (caddr e) (bind (cadr e) scope (car e))))
           ((SEP)                                 ; (SEP var dom body)
            (walk (caddr e) scope)
            (walk (cadddr e) (bind (cadr e) scope 'SEP)))
           ((BIG-UNION)                           ; (BIG-UNION var A body)
            (walk (caddr e) scope)
            (walk (cadddr e) (bind (cadr e) scope 'BIG-UNION)))
           ((VNB-LAMBDA)                          ; (VNB-LAMBDA bspec A body)
            (walk (caddr e) scope)
            (walk (cadddr e)
                  (fold-left (lambda (s v) (bind v s 'VNB-LAMBDA))
                             scope (vnb-lambda-bvars (cadr e)))))
           (else (for-each (lambda (c) (walk c scope)) (cdr e)))))))
    (walk e '())
    (reverse hits)))

(declare-binder-walker! 'wff-shadowing-binders
                        '(FORALL FORSOME IOTA COMP SEP BIG-UNION VNB-LAMBDA))

;;; Every installed formula whose statement has a shadowing binder.  Returns a
;;; list of (name . shadows); empty = the whole library is collision-free.
(define (case-fold-audit)
  (let ((bad '()))
    (for-each (lambda (name)
                (let* ((f  (lookup-theorem name))
                       (sh (and f (wff-shadowing-binders f))))
                  (when (pair? sh) (set! bad (cons (cons name sh) bad)))))
              (hash-table-keys *theorem-table*))
    (reverse bad)))

;;; -----------------------------------------------------------------------
;;; ACCESSOR-NAMED-BINDER audit.  The constant-head registry is consulted ONLY
;;; in head position and is SCOPE-BLIND: a bound variable whose (case-folded)
;;; name is a registered constant -- an accessor, operator, functoid, predicate
;;; or defined fn -- reads as that constant the instant it appears applied,
;;; (v x) silently becoming the CONSTANT v, not the bound v.  The quantifier
;;; then binds a variable the body never mentions: the formula means something
;;; other than what was written, with no error.  This walker flags every binder
;;; whose variable is a registered constant; constant-binder-audit sweeps the
;;; whole installed library (empty => clean).  Companion to wff-shadowing-binders
;;; (binder-over-binder); together they close the case-fold collision class.
;;; THE CLASS NAMES (2026-09-18).  `*constant-registry*' keys on APPLIED heads, so the
;;; bare class constants are not in it, and a binder spelled like one passed this gate:
;;; the support `vtaylor-clear' bound `rR' -- which the reader folds onto RR -- and typed
;;; it `(IN rR RR)', so its statement read `forall X. X in X => ...' and said nothing
;;; about the reals (found by rake batch 5).  A binder may not be named like any of these.
;;; `*class-name-constants*' is in expressions.scm since 2026-12-15, beside
;;; `constant-symbol?', which is the whole test: it also knows every name that occurs
;;; free in an installed statement, so the class name of a structure (GROUP, RING, ...)
;;; from its first axiom on.  A hand list alone let  forall group. ...  through.

(define (wff-constant-binders e0)
  ;; Coerce: handed a wff RECORD, the walk below (which descends pairs) would
  ;; find no binders and report CLEAN -- a silent false negative in the very
  ;; gate that exists to catch silent hazards.  Take the formula out first.
  (let ((e (if (wff? e0) (wff-formula e0) e0))
        (hits '()))
    (define (chk v where)
      (let ((k (constant-symbol? v)))
        (when k (set! hits (cons (list where v k) hits)))))
    (define (walk e)
      (cond
        ((functoid? e)
         (for-each (lambda (b) (chk (car b) 'FUNCTOID) (walk (cdr b)))
                   (functoid-bindings e))
         (walk (functoid-body e)))
        ((not (pair? e)) #t)
        (else
         (case (car e)
           ((FORALL FORSOME COMP IOTA) (chk (cadr e) (car e)) (walk (caddr e)))
           ((SEP)       (walk (caddr e)) (chk (cadr e) 'SEP) (walk (cadddr e)))
           ((BIG-UNION) (walk (caddr e)) (chk (cadr e) 'BIG-UNION) (walk (cadddr e)))
           ((VNB-LAMBDA)
            (walk (caddr e))                     ; the domain, outside the binder
            (for-each (lambda (v) (chk v 'VNB-LAMBDA)) (vnb-lambda-bvars (cadr e)))
            (walk (cadddr e)))
           ;; the HEAD too when it is compound: ((VNB-LAMBDA succ A b) x) binds (2026-12-15)
           (else (if (not (symbol? (car e))) (walk (car e)))
                 (for-each walk (cdr e)))))))
    (walk e)
    (reverse hits)))

(declare-binder-walker! 'wff-constant-binders
                        '(FORALL FORSOME IOTA COMP SEP BIG-UNION VNB-LAMBDA))

(define (constant-binder-audit)
  (let ((bad '()))
    (for-each (lambda (name)
                (let* ((f  (lookup-theorem name))
                       (sh (and f (wff-constant-binders f))))
                  (when (pair? sh) (set! bad (cons (cons name sh) bad)))))
              (hash-table-keys *theorem-table*))
    (reverse bad)))

;;; -----------------------------------------------------------------------
;;; FUNCTOID-BODY binder audit.  case-fold-audit and constant-binder-audit walk
;;; *theorem-table* only.  A def-functoid's body lives in *functoid-registry*
;;; and is NEVER checked -- so a lambda/SEP binder INSIDE the body that
;;; case-folds onto a PARAMETER captures it silently: MONALG-MUL '(A M f g) with
;;; body binder `m' made (OPR M) read as OPR-of-the-summation-point (m===M under
;;; the reader's fold), and the wrong term shipped with a completely clean load
;;; (2026-07-25).  A functoid's parameters scope over its body exactly like outer
;;; FORALL binders, so wrapping the body in a FORALL per parameter turns the
;;; param-vs-body-binder collision into an ordinary in-scope rebinding that
;;; wff-shadowing-binders already detects -- and catches body-binder-over-body-
;;; binder collisions for free.  Returns (name . shadows) per offending functoid;
;;; empty => every functoid body is collision-free.
(define (functoid-binder-audit)
  (let ((bad '()))
    (for-each
     (lambda (name)
       (let ((reg (hash-table-ref/default *functoid-registry* name #f)))
         (when reg
           (let* ((pvars   (car reg))
                  (body    (cadr reg))
                  ;; params as nested outer FORALLs over the body
                  (wrapped (fold-right (lambda (p b) (list 'FORALL p b)) body pvars))
                  ;; and (2026-12-15) a body binder named like a constant, or a
                  ;; parameter so named that the body APPLIES: there the head is
                  ;; the constant.  Such a parameter in argument position only
                  ;; (GAUSS-PHI's sigma, an accessor too) is an ordinary parameter.
                  (sh      (append (wff-shadowing-binders wrapped)
                                   (wff-constant-binders body)
                                   (filter (lambda (p) (and (constant-symbol? p)
                                                            (applied-free? p body)))
                                           pvars))))
             (when (pair? sh) (set! bad (cons (cons name sh) bad)))))))
     (hash-table-keys *functoid-registry*))
    (reverse bad)))

;;; LOUD, deliberately unpleasant report.  A binder that collides with a
;;; registered constant is a silent soundness hazard; make it impossible to
;;; ignore and unpleasant enough that nobody does it twice.
(define (bang-line) (display "!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!\n"))
(define (shout-constant-binders! bad)
  (newline) (bang-line) (bang-line)
  (display "!!!!!                                                                  !!!!!\n")
  (display "!!!!!     STOP.  A BOUND VARIABLE IS NAMED LIKE A REGISTERED CONSTANT.  !!!!!\n")
  (display "!!!!!     THIS IS A SILENT SOUNDNESS HAZARD.  DO NOT DO THIS.           !!!!!\n")
  (display "!!!!!                                                                  !!!!!\n")
  (display "!!!!!     The head registry is SCOPE-BLIND: wherever your bound var     !!!!!\n")
  (display "!!!!!     appears APPLIED, (v ...) reads as the CONSTANT v, not your    !!!!!\n")
  (display "!!!!!     variable.  Your quantifier then binds a name the body never   !!!!!\n")
  (display "!!!!!     uses.  The formula MEANS SOMETHING ELSE -- with no error.     !!!!!\n")
  (display "!!!!!                                                                  !!!!!\n")
  (display "!!!!!     FIX: RENAME THE BOUND VARIABLE.  (Trailing underscore, or a   !!!!!\n")
  (display "!!!!!     name that is not an accessor/operator/functoid/predicate.)    !!!!!\n")
  (display "!!!!!                                                                  !!!!!\n")
  (bang-line)
  (display "!!!!!     OFFENDERS:                                                    !!!!!\n")
  (for-each
   (lambda (entry)
     (let ((name (car entry)))
       (for-each
        (lambda (hit)
          (display "!!!!!  in `") (display name) (display "' : the ")
          (display (car hit)) (display " binder `") (display (cadr hit))
          (display "' shadows a registered ") (display (caddr hit)) (display ".\n"))
        (cdr entry))))
   bad)
  (bang-line) (bang-line) (newline))

;;; -----------------------------------------------------------------------
;;; Classic-name discovery.  Theorems carry terse internal names (rolle, mvt,
;;; extreme-value-max); humans look them up by their textbook names ("Rolle's
;;; theorem", "intermediate value theorem").  (alias! 'name "Classic Name" ...)
;;; records the human names; (find-theorem "rolle") searches the internal name,
;;; the warrant prose, AND the aliases, case-insensitively, and prints matches.
(define *theorem-aliases* (make-equal-hash-table))   ; name -> list of name strings
(define (alias! name . strs)
  (hash-table-set! *theorem-aliases* name
                   (append (hash-table-ref/default *theorem-aliases* name '()) strs)))
(define (aliases-of name) (hash-table-ref/default *theorem-aliases* name '()))

;;; WHAT `find-theorem' MUST SAY, and did not until 2026-08-18: whether the hit
;;; is PROVED.  The record used to carry name/aliases/warrant/statement, and the
;;; printed line showed the warrant KIND when there was one -- so a proven
;;; theorem, which needs no warrant and therefore has none, printed exactly like
;;; an assertion nobody ever justified.  A user reading
;;;
;;;     (warrant . #f)
;;;
;;; off `diagonalization' concluded, reasonably, that it was unproved.  It is
;;; proved (theorem-library/diagonalization.scm), and `warrant . #f' is what
;;; being proved LOOKS like.  The warrant field cannot be read as a status; the
;;; status has to be its own field.
;;;
;;; `provenance-of' and `debt-of' live in proof-debt.scm, which loads ~380 files
;;; AFTER this one.  These are therefore FORWARD references, and they are
;;; legitimate: a Scheme body resolves its free variables at CALL time, and no
;;; file loaded before proof-debt ever CALLS find-theorem (the earlier
;;; mentions, in suggest.scm and proof-commands.scm, are inside strings telling
;;; a user to run it).
;;;
;;; A first attempt guarded them with
;;; `(environment-bound? system-global-environment 'provenance-of)', which
;;; reported #f and silently degraded every hit to `unknown' -- the prover does
;;; not load into `system-global-environment', so that is the wrong environment
;;; to ask.  A guard that answers the wrong question is worse than no guard: it
;;; turns a loud unbound-variable error into a quietly wrong status, which is
;;; precisely the defect this whole change exists to remove.
(define (ft--provenance n) (provenance-of n))

;;; `debt-of' answers for EVERY provenance: '() for primitive/definitional, the
;;; recorded bill for proven, and (list name) -- itself as its own leaf -- for
;;; asserted.  So the empty list means `modulo 0' only when read together with
;;; the provenance, which is why the tag below dispatches on provenance first.
(define (ft--bill n) (debt-of n))

;;; The one-line tag.  Terse on purpose: this prints once per hit and a search
;;; can return forty.  `modulo 0' is the strongest thing a proof can say, so it
;;; is spelled out; a non-empty bill shows its SIZE, and `(status 'name)' or
;;; `(debt-of 'name)' gives the leaves.
(define (ft--status-tag n w)
  (let ((prov (ft--provenance n)))
    (case prov
      ((primitive)    "[primitive]")
      ((definitional) "[definitional]")
      ((proven certified)
       ;; `certified' (certificates.scm): proven by the exam, no proof in this image
       (let ((bill (ft--bill n))
             (word (if (eq? prov 'certified) "CERTIFIED" "PROVEN")))
         (cond ((not (list? bill)) (string-append "[" word "]"))
               ((null? bill)       (string-append "[" word " -- modulo 0]"))
               (else (string-append "[" word " -- modulo " (number->string (length bill)) "]")))))
      (else
       (if w
           (string-append "[asserted: " (symbol->string (car w)) "]")
           "[asserted: NO WARRANT]")))))

(define (find-theorem pattern)
  ;; Accept a SYMBOL too -- every other proof-surface command takes a quoted
  ;; symbol ((mac 'poly), (fact 'thm)), so (find-theorem 'foo) is the natural
  ;; call; string-downcase on a symbol used to type-crash the REPL rudely.
  (let* ((pattern (if (symbol? pattern) (symbol->string pattern) pattern))
         (pat   (string-downcase pattern))
         (names (sort (hash-table-keys *theorem-table*)
                      (lambda (a b) (string<? (symbol->string a) (symbol->string b)))))
         (hit?  (lambda (n)
                  (let ((nm (string-downcase (symbol->string n)))
                        (w  (warrant-of n)))
                    (or (substring? pat nm)
                        (and w (substring? pat (string-downcase (cdr w))))
                        ;; find-first, not any-pred: any-pred is defined in
                        ;; driver-kit.scm, 110 files later.
                        (find-first (lambda (s) (substring? pat (string-downcase s)))
                                    (aliases-of n))))))
         ;; one record per hit: an alist carrying EVERYTHING printed, so a
         ;; caller can consume the result, not just read the side-effect.
         (records (map (lambda (n)
                         (list (cons 'name       n)
                               (cons 'aliases    (aliases-of n))
                               (cons 'warrant    (warrant-of n))     ; (kind . text) or #f
                               (cons 'provenance (ft--provenance n)) ; proven/asserted/...
                               (cons 'bill       (ft--bill n))       ; leaf list, or #f
                               (cons 'statement  (lookup-theorem n))))
                       (filter hit? names))))
    (if (null? records)
        (begin (display ";; find-theorem: no match for \"") (display pattern) (display "\"")
               (newline))
        (for-each
         (lambda (r)
           (let ((n (cdr (assq 'name r))) (al (cdr (assq 'aliases r))) (w (cdr (assq 'warrant r))))
             (display ";; ") (display n)
             (when (pair? al) (display "  (") (display (car al)) (display ")"))
             (display "  ") (display (ft--status-tag n w))
             (newline)
             (display ";;     ") (display (expression->string (cdr (assq 'statement r)))) (newline)))
         records))
    records))

;;; -----------------------------------------------------------------------
;;; Glosses: a plain-English rendition of a support's STATEMENT (what the
;;; formula says, in words), distinct from its WARRANT (why we accept it).
;;; Only the deeply-nested multi-line supports carry one -- the short ones
;;; read fine as formulas.  Metadata for review/PSS.md, like warrants.
(define *glosses* (make-equal-hash-table))   ; name -> text

(define (register-gloss! name text)
  (hash-table-set! *glosses* name text)
  ;; Propagate to the -rev companion (same statement, flipped) so a glossed
  ;; forward does not leave its reverse bare -- mirrors register-warrant!.
  (let ((rev (rev-companion-of name)))
    (when rev
      (hash-table-set! *glosses* rev text)))
  name)

(define (gloss-of name)
  (hash-table-ref/default *glosses* name #f))

;;; DISCIPLINE (soft, going forward): a reference-warranted entry SHOULD carry
;;; a gloss! -- the plain-English statement is what makes the base searchable
;;; by content rather than by symbol soup.  Returns the reference-warranted
;;; names with no gloss, sorted.  Soft-nudged (count only) in load.scm; never a
;;; gate.  The 158 legacy computational lemmas are grandfathered, not migrated.
(define (reference-warrants-without-gloss)
  (let ((bad '()))
    (hash-table-walk *warrants*
      (lambda (name w)
        (when (and (eq? (car w) 'reference) (not (gloss-of name)))
          (set! bad (cons name bad)))))
    ;; Drop auto-installed -rev companions: they inherit the forward's warrant
    ;; and gloss and are not independent entries (collapse-rev-names loads later,
    ;; in interactive.scm, but this runs at load-end when it is present).
    (sort (collapse-rev-names bad)
          (lambda (a b) (string<? (symbol->string a) (symbol->string b))))))

;;; -----------------------------------------------------------------------
;;; UNVERIFIED `proof' WARRANTS.
;;;
;;; The kind `proof' asserts that "a machine-checked VNB proof exists" (see
;;; *warrant-kinds* above).  On a fact whose provenance is `proven' that is
;;; redundant but true.  On an ASSERTED fact it is a claim about something
;;; outside the loaded library, and nothing checks it.
;;;
;;; `warrant-invariant' (load.scm) asks this question already but excludes
;;; *support-theorem-names*, i.e. the PSS -- and the PSS is where every such
;;; entry actually lives.  This is the complement, so between them the two
;;; cover the warrant table.
;;;
;;; Two returns, because the two populations are not equally bad:
;;;   named   -- the text names a .scm file, so the claim is at least AUDITABLE:
;;;              load that file and see whether it still reaches its qed.
;;;   unnamed -- the text is the derivation written out in prose.  There is no
;;;              file to check, so `proof' here means "somebody believed this
;;;              would go through", which is what `informal' is for.
;;;
;;; Measured 2026-08-02: 49 entries, 5 named / 44 unnamed; of the 5 named, two
;;; (continuous-implies-open-preimage, gauge-is-degree) no longer reached their
;;; qed -- both drivers still search for the pre-rename accessors `x(s)'/`a(s)'.
;;; Soft-nudged (count only) in load.scm; never a gate.
(define (proof-warrants-unproven)
  (define (names-a-file? text)
    (and (string? text)
         (or (string-search-forward ".scm" text 0)
             (string-search-forward "theorem-library" text 0)
             (string-search-forward "calculus/" text 0))))
  (let ((named '()) (unnamed '()))
    (hash-table-walk *warrants*
      (lambda (name w)
        (when (and (eq? (car w) 'proof)
                   (not (memq (provenance-of name) '(proven certified))))
          (if (names-a-file? (cdr w))
              (set! named (cons name named))
              (set! unnamed (cons name unnamed))))))
    (let ((srt (lambda (l)
                 (sort (collapse-rev-names l)
                       (lambda (a b) (string<? (symbol->string a)
                                               (symbol->string b)))))))
      (list (srt named) (srt unnamed)))))

;;; -----------------------------------------------------------------------
;;; Categories: which KIND of PSS fact this is -- and, as an intake
;;; discipline, WHY it is asserted rather than proven (see each title's
;;; "why not grind" rationale in PSS.md).  Orthogonal to warrant (why we
;;; accept it) and gloss (what it says).  The canonical ordered list drives
;;; both the topic! validity check and the section order in write-pss-md.
(define *pss-topic-order*
  '((plumbing      . "Plumbing & typing")
    (inequalities  . "Inequalities & order")
    (combinatorial . "Combinatorial constructions")
    (analysis      . "Real analysis: limits, series, completeness")
    (algebra       . "Algebraic & ring-structure facts")
    (topology      . "Metric topology & continuity")
    (constructions . "Metric-space constructions")
    (set-quotient  . "Set & quotient constructions")))

(define (pss-topic-title cat)
  (cond ((assq cat *pss-topic-order*) => cdr) (else #f)))

(define *pss-topics* (make-equal-hash-table))   ; name -> category symbol

(define (register-topic! name cat)
  (if (not (pss-topic-title cat))
      (begin
        (display ";; WARNING: unknown PSS topic ") (write cat)
        (display " for ") (write name) (display " -- expected one of ")
        (write (map car *pss-topic-order*)) (newline))
      (begin
        (hash-table-set! *pss-topics* name cat)
        ;; Propagate to the -rev companion, like warrants/glosses.
        (let ((rev (rev-companion-of name)))
          (when rev
            (hash-table-set! *pss-topics* rev cat)))))
  name)

(define (topic-of name)
  (hash-table-ref/default *pss-topics* name #f))

;;; Soft-nudge support: the PSS support names (collapsed of -rev) with no
;;; category yet.  load.scm reports the count; categorisation is a discipline,
;;; not a soundness gate, so this never fails the build.
(define (pss-names-without-topic)
  (filter (lambda (n) (not (topic-of n)))
          (collapse-rev-names
           (filter (lambda (n) (memq n *support-theorem-names*))
                   (hash-table-keys *theorem-table*)))))

;;; -----------------------------------------------------------------------
;;; Provenance: the epistemic origin of an installed statement, orthogonal
;;; to the support/proven display tags.  Every theorem-table entry gets one,
;;; stamped at install time from the dynamic variable *current-provenance*:
;;;
;;;   primitive    -- a genuine VNB foundational axiom (the trusted base):
;;;                   the make-vnb-base-library core + theorem-library/axioms.
;;;   definitional -- a conservative definitional extension emitted by a
;;;                   def-/declare- form (IS-X folding, accessor laws, view
;;;                   typing + auto-specializations).  Adds no logical
;;;                   strength: it only names new vocabulary.
;;;   asserted     -- genuine mathematical content accepted WITHOUT a machine
;;;                   proof.  The bare default; the natural home for a warrant.
;;;   proven       -- machine-checked (installed via add-theorem!).
;;;
;;; The def-/declare- forms fluid-let this to 'definitional around their
;;; bodies; the base-library build and the axioms file fluid-let it to
;;; 'primitive; add-theorem! binds 'proven.  Everything else --
;;; including every hand-written (add-axiom! ...) and (support ...)
;;; in the library files -- falls through to 'asserted.
(define *provenance-kinds* '(primitive definitional asserted proven certified))

(define *current-provenance* 'asserted)          ; default for bare installs

(define *provenance* (make-equal-hash-table))    ; name -> kind

(define (register-provenance! name kind)
  (refuse-unlicensed-mark! name kind)                        ; library.scm (2026-12-16)
  ;; VIAGAP (2026-10-29): the NBG relation's definientia index (primitive-inferences.scm)
  ;; is rebuilt when a formula enters or leaves the definitional / primitive tiers.
  (if (or (memq kind '(definitional primitive))
          (memq (hash-table-ref/default *provenance* name #f) '(definitional primitive)))
      (pi-note-definition-change!))
  (table-set! *provenance* name kind)
  ;; Propagate to the auto-generated -rev companion -- the SAME FACT flipped,
  ;; installed by install-theorem! rather than written by an author, so it has
  ;; no provenance of its own to defend.  This mirrors register-warrant!, which
  ;; has propagated for exactly this reason.
  ;;
  ;; Without it, a RE-STAMP BY NAME silently moves only the forward direction.
  ;; install-theorem! stamps both from *current-provenance* at install time, so
  ;; a file that installs its facts and re-stamps them afterwards -- ring.scm
  ;; does precisely that for the eleven IS-RING projections (ring.scm:139) --
  ;; left nine companions behind: ring-mul-assoc `definitional', and
  ;; ring-mul-assoc-rev `asserted' with no warrant, i.e. trust: none.  A proof
  ;; that happened to rewrite right-to-left then paid debt the left-to-right
  ;; direction did not, for the same fact.
  ;;
  ;; The companion, and not a statement that merely has its name (2026-12-16): an axiom
  ;; X-rev became `proven' when X was proved, and left every bill.
  (let ((rev (rev-companion-of name)))
    (when rev
      (table-set! *provenance* rev kind)))
  (if *vnb-loading* (table-delete! *asserted-statements* name))
  name)

;;; AN ASSERTION STAYS ONE (2026-12-16).  A defining command that meets an asserted statement
;;; under its own name used to mark it `definitional', and it left every bill.  debt-of bills a
;;; statement that was asserted and then only re-marked.  Inside the load of the library the
;;; mark decides (definitional-reclass.scm).
(define *asserted-statements* (make-equal-hash-table))       ; name -> the formula asserted
(define (asserted-then-marked? name)
  (let ((f (hash-table-ref/default *asserted-statements* name #f)))
    (and f (eq? f (hash-table-ref/default *theorem-table* name #f)))))

;;; NAME is about to get another statement.  What was minted from the OLD one keeps the old
;;; content, so it can no longer be billed as NAME: it becomes an assertion of its own.
(define (orphan-companions! name)
  (define (orphan-in! table)
    (if table
        (for-each
         (lambda (c)
           (if (eq? (hash-table-ref/default table c #f) name)
               (begin (table-delete! table c)
                      (table-delete! *mark-licences* c)       ; what licensed it was the source
                      (register-provenance! c 'asserted)
                      (orphan-companions! c))))
         (hash-table-keys table))))
  (orphan-in! *rev-companion-source*)
  (orphan-in! (view-companion-table)))

(define (view-companion-table)            ; structures.scm defines it, after this file
  (pi--safe-ref (lambda () *view-specialized-source*)))

;;; Names whose statement was retracted (retract-theorem!, extend-band.scm) and not installed again
;;; (2026-12-19).  Such a name is no assertion: its provenance reads `retracted'.  Its debt is itself,
;;; as for any name that is no proven statement, so a bill that cites it still names it.
(define *retracted-theorem-names* (make-strong-eqv-hash-table))
(define (provenance-of name)
  (or (hash-table-ref/default *provenance* name #f)
      (if (and (hash-table-ref/default *retracted-theorem-names* name #f)
               (not (hash-table-ref/default *theorem-table* name #f)))
          'retracted
          'asserted)))
;;; The definedness certificate reads a predicate's defining IFF from the theorem
;;; table only when its provenance is definitional, primitive or proven
;;; (primitive-inferences.scm, pi--pred-def-trusted?, 2026-09-20).
(set! *pi-provenance-of* provenance-of)

;;; Binary connectives whose theorems should auto-install a reverse-direction
;;; companion macete:
;;;   IFF -- (P iff Q) is symmetric.
;;;   =   -- (a = b) is symmetric.  Strict equality; both sides defined.
;;;   ==  -- (a == b) is symmetric quasi-equality (both undef OR both equal).
;;; All three are reflexively symmetric, so the flipped formula is a
;;; logical consequence of the original.
(define *symmetric-core-heads* '(IFF = ==))

;;; If the formula's core (under any FORALL prefix and at-most-one IMPLIES)
;;; is one of the symmetric binary forms listed in *symmetric-core-heads*,
;;; return the formula with that form's arguments swapped.  Returns #f if
;;; no such core is found.  Used by install-theorem! to auto-install a
;;; reverse-direction macete name-rev.
(define (flip-symmetric-core-in-formula f)
  (cond
    ((not (pair? f)) #f)
    ((eq? (car f) 'FORALL)
     (let ((flipped (flip-symmetric-core-in-formula (caddr f))))
       (and flipped `(FORALL ,(cadr f) ,flipped))))
    ((eq? (car f) 'IMPLIES)
     (let ((flipped (flip-symmetric-core-in-formula (caddr f))))
       (and flipped `(IMPLIES ,(cadr f) ,flipped))))
    ((memq (car f) *symmetric-core-heads*)
     `(,(car f) ,(caddr f) ,(cadr f)))
    (else #f)))

;;; -----------------------------------------------------------------------
;;; THE INSTALL-TIME GRADING GATE  (2026-08-04)
;;;
;;; `support' and `add-axiom!' install a raw S-expression: they never run
;;; it past `make-wff', which is the only thing in the tree that grades a formula.
;;; That door produced the flat-conjunction defect (2026-07-28) -- a `(AND a b c)'
;;; the kernel reads with binary-left/right, silently DROPPING the third conjunct,
;;; so the installed fact did not say what it appeared to say -- and it is the
;;; same door behind the free-variable and unregistered-head defects.  Rather
;;; than a fourth after-the-fact audit, grade every formula AS IT IS INSTALLED.
;;;
;;; WARN-ONLY, and it records: a failure names a fact that is already in the
;;; library, so raising here would strand every later file.  `connective-arity-audit'
;;; (load.scm) remains the fatal gate for the one defect known to be always wrong.
;;;
;;; WHAT IT DOES NOT CATCH, so nobody reads more into a clean line than it says:
;;; `validate-wff!' grades SHAPE -- arity, and wff-vs-term position.  A free
;;; variable is well-formed (that is `free-variable-audit'), and so is an applied
;;; head nobody registered (that is `head-registry-sweep').  Three gates, three
;;; defects, one door.
;;;
;;; The four variadic macete schemas (union-decompose, intersection-decompose and
;;; their -rev) are exempt BY SHAPE, not by name: `(UNION (RESTVAR AS))' and
;;; `(SPLICE OR e AS ...)' are the engine's variadic syntax (macetes.scm:42), not
;;; first-order wffs, and make-wff rightly refuses them.
(define *install-validation-failures* '())   ; ((name message file) ...)

(define (install--variadic-schema? e)
  (cond ((pair? e) (or (memq (car e) '(RESTVAR SPLICE))
                       (any install--variadic-schema? e)))
        (else #f)))

;;; The symbols FORMULA defines as objects, if it is being installed primitive or
;;; definitional: a side S of (= S u) / (== S u) / (= u S) / (== u S) / (IN S C), S a
;;; symbol -- the shape pi--object-definition accepts once installed (D7, 2026-11-15).
(define (install--defined-objects formula)
  (if (and (memq *current-provenance* '(primitive definitional))
           (pair? formula) (= (length formula) 3))
      (filter (lambda (s) (and (symbol? s) (pi--object-def-shape? formula s)))
              (list (cadr formula) (caddr formula)))
      '()))

;;; forall x.. h(x..) == B  as  forall x.. h(x..) iff B : a functoid may stand for a formula.
(define (equation->iff f)
  (cond ((not (and (list? f) (= (length f) 3))) f)
        ((eq? (car f) 'FORALL) (list 'FORALL (cadr f) (equation->iff (caddr f))))
        ((eq? (car f) '==) (cons 'IFF (cdr f)))
        (else f)))

;;; The four variadic schemata, by NAME (2026-12-15): the shape alone would let any formula with a
;;; RESTVAR in it past the grader.
(define (install--variadic? name formula)
  (and (memq name '(union-decompose union-decompose-rev intersection-decompose intersection-decompose-rev))
       (install--variadic-schema? formula)))

;;; validate-wff! (wff.scm) does not look at the head of an application; a string there is no name.
(define (formula-stray-atom e)
  (cond ((functoid? e) (or (any (lambda (b) (formula-stray-atom (cdr b))) (functoid-bindings e))
                           (formula-stray-atom (functoid-body e))))
        ((pair? e) (or (formula-stray-atom (car e)) (formula-stray-atom (cdr e))))
        (else (not (or (symbol? e) (number? e) (null? e))))))

;;; Why FORMULA is no well-formed statement, or #f.  DEFINED: the symbols it defines as objects.
;;; Silent: install--grade! prints validate-wff!'s remarks, once.
(define (statement-fault formula defined)
  (call-with-current-continuation
    (lambda (k)
      (with-exception-handler
        (lambda (c) (k (if (condition? c) (condition/report-string c) "not a formula")))
        (lambda ()
          (with-output-to-string
            (lambda () (fluid-let ((*wff-head-only-exempt* defined)) (validate-wff! formula))))
          (and (formula-stray-atom formula) "it contains a string or another object that is no name"))))))

(define (statement-fault-message name why)
  (string-append "`" (write-to-string name) "' is not given a well-formed statement: " why
    ".  Write the formula as an expression, or in string syntax through the parser:  (list '"
    (write-to-string name) " (parse-string \"...\"))"))

;;; Raised BEFORE anything is written, by every procedure that records a statement
;;; (install-theorem! itself runs under vnb-guard, which turns an error into a value).
(define (refuse-ill-formed! name formula-or-wff)
  (let* ((formula (if (wff? formula-or-wff) (wff-formula formula-or-wff) formula-or-wff))
         (why (and (not (install--variadic? name formula))
                   (statement-fault formula (if (pair? formula) (install--defined-objects formula) '())))))
    (if why (error (string-append "install: " (statement-fault-message name why))))
    (let ((b (and (not (install--variadic? name formula)) (bound-name-fault formula '()))))
      (if b (error (string-append "install: `" (write-to-string name) "' is refused.  " b))))))

(define (install--grade! name formula)
  (if (not (install--variadic? name formula))
      (let* ((defined (install--defined-objects formula)) (why (statement-fault formula defined)))
        (if why
            (begin                 ; recorded too: install-theorem! runs under vnb-guard
              (set! *install-validation-failures*
                    (cons (list name why (safe-load-pathname)) *install-validation-failures*))
              (error (string-append "install: " (statement-fault-message name why)))))
        (with-mode (lambda () *wff-head-only-exempt*) (lambda (v) (set! *wff-head-only-exempt* v)) defined
          (lambda () (validate-wff! formula)))))
  ;; Record this formula's bound names, so that a constant registered LATER
  ;; whose spelling collides is reported when it is registered rather than by
  ;; the end-of-load sweep.  See register-constant! (expressions.scm).
  ;; KREPAIR (2026-12-15): a binder named like a constant is REFUSED, and the free
  ;; symbols of the formula are constants from here on.  The variadic schemata are
  ;; exempt: `e', `or' and `AS' there are the macete engine's metavariables.
  (unless (install--variadic? name formula)
    (let ((b (bound-name-fault formula '())))
      (if b (error (string-append "install: `" (write-to-string name) "' is refused.  " b))))
    ;; THE CLOSURE RULE (the user, 2026-12-17/19): a theorem or an axiom is installed only if its statement
    ;; has no free variable.  Asked here, at the door every install goes through, never at an inference.
    (let ((fv (closure-free-symbols formula)))
      (if (pair? fv)
          (error (string-append "install: `" (write-to-string name) "' is refused: its statement has the free variable"
                                (if (pair? (cdr fv)) "s " " ") (write-to-string fv)
                                ".  A theorem or an axiom is closed: bind it, or define the constant first."))))
    (note-installed-free-symbols! name formula))
  (note-installed-binders! name formula)
  (note-mentioned-symbols! name formula))

;;; ((name message file) ...), install order.  Empty is the good case.
(define (install-validation-failures)
  (reverse *install-validation-failures*))

;;; A NAME ALREADY IN THE TABLE is silently overwritten, and always was.
;;;
;;; Demonstrated 2026-08-22 on a scratch copy: prove `forall zq in nn. zq <= zq',
;;; type `(qed 'series-cauchy-criterion)' -- a name the library already holds as
;;; an asserted support -- and it is ACCEPTED.  The theorem table then says the
;;; triviality IS series-cauchy-criterion, every citation follows the new
;;; statement, and nothing is printed.
;;;
;;; That is the exact shape of the workflow a user is in when RETIRING a
;;; support: prove the statement, `qed' it under the support's own name, delete
;;; the `support' from its file.  Get the statement subtly wrong -- one binder,
;;; one argument order -- and the library silently acquires a different theorem
;;; under a name a dozen proofs cite.
;;;
;;; WARN-ONLY, deliberately.  Re-installing the SAME statement is legitimate and
;;; routine (a file re-loaded in one session), so this cannot be fatal without
;;; measuring first; the two cases are reported differently, and a DIFFERING
;;; statement is called out as a probable bug rather than a note.  If a full
;;; library load turns out to produce no differing-statement warnings, the
;;; differing case is a candidate to promote to an error.
;;; Names a file DELIBERATELY redefines.  All four are `is-hom-<S>-def':
;;; `declare-structure' generates a homomorphism definition mechanically from
;;; the slot shape, and for these four the generated one is not merely weaker
;;; but WRONG -- it reads off slot equality, giving `opens(a) = opens(b)' for a
;;; map between topological spaces and `idl(a) = idl(b)' between two ringoids --
;;; so the file states the real definition afterwards and the override is the
;;; point.  Measured 2026-08-22: these are the only differing redefinitions in a
;;; full library load, so anything else the warning names is unplanned.
;;; Measured 2026-08-22 over a full load: exactly THREE, all of this shape.  A
;;; fourth differing redefinition showed up in the same measurement and was NOT
;;; deliberate -- `smith-staircase', where the existence theorem was installed
;;; under the PREDICATE's own name and destroyed its defining iff; that one was
;;; repaired by renaming the theorem to `smith-normal-form'
;;; (theorem-library/smith-staircase-proof.scm), not by adding it here.  This
;;; list is for redefinitions that are the point, not for ones nobody noticed.
;;; EMPTY since 2026-12-16: a structure with arrows of its own says (own-hom), and no definition
;;; is replaced (structures.scm, declare-hom!).
(define *install-intentional-redefinitions* '())

;;; Names re-installed during the LIBRARY LOAD, newest first -- the tally the
;;; end of load.scm reports as `install-duplicate-audit'.  Each warning below
;;; printed on every load for weeks and nobody acted on it, because a warning
;;; scrolled past is not a count.  Measured 2026-09-16: seven, of four kinds (a
;;; definitional fact re-added as an asserted PSS entry, a fact asserted twice, a
;;; fact proven twice, and four supports never retired after their proofs
;;; landed), all repaired the same day.  Only counted while *vnb-loading*, so
;;; an interactive `qed' over a library name does not inflate it.
(define *install-duplicates* '())

(define (install--warn-overwrite! name formula)
  (let ((old (hash-table-ref/default *theorem-table* name #f)))
    ;; *vnb-loading* is load.scm's, resolved at call time like
    ;; safe-load-pathname above.
    (when (and old (not (memq name *install-intentional-redefinitions*))
               *vnb-loading*)
      (set! *install-duplicates* (cons name *install-duplicates*)))
    (when (and old (not (memq name *install-intentional-redefinitions*)))
      (if (alpha-equiv? old formula)
          (begin
            (display ";VNB warning: install-theorem!: ") (display name)
            (display " is already installed; re-installing the same statement.")
            (newline))
          (begin
            (display ";VNB warning: install-theorem!: ") (display name)
            (display " is already installed with a DIFFERENT statement --")
            (newline)
            (display ";              was: ") (display (expression->string old)) (newline)
            (display ";              now: ") (display (expression->string formula)) (newline)
            (display ";              The old one is being REPLACED and every citation")
            (newline)
            (display ";              will follow the new statement.  This is almost")
            (newline)
            (display ";              always a name collision, not an intended update.")
            (newline))))))

(define (install-theorem! name formula-or-wff)
  (vnb-guard
    (lambda ()
      (let ((formula (own-copy (if (wff? formula-or-wff)        ; own-copy, atomic: expressions.scm
                                   (wff-formula formula-or-wff)
                                   formula-or-wff))))
        (install--grade! name formula)
        ;; one name, one thing (2026-12-17, expressions.scm): asked after the grading, which makes the
        ;; free names of the formula constants, the theorem's own name perhaps among them
        (for-each
         (lambda (n)
           (let ((why (or (theorem-name-fault n (if (eq? n name) formula #f))
                          (and (hash-table-ref/default *macete-table* n #f) (not (installed-statement n))
                               (string-append "`" (write-to-string n) "' is the name of a rewrite rule that is no theorem."
                                              "  Choose another name for the theorem.")))))
             (if why (error (string-append "install: " why)))))
         (if (flip-symmetric-core-in-formula formula) (list name (rev-name-of name)) (list name)))
        ;; a definition or a primitive axiom is not overwritten by another statement (2026-12-16)
        (let ((old (hash-table-ref/default *theorem-table* name #f)))
          (if (and old (memq (provenance-of name) '(definitional primitive)) (not (alpha-equiv? old formula)))
              (error (string-append "install: `" (write-to-string name) "' names a " (symbol->string (provenance-of name))
                                    " statement, and is not given to another one.  Choose a new name."))))
        ;; nor any installed statement (2026-12-19, F2): the bills that cite NAME name the statement they used.
        ;; The same statement again (alpha-equivalent) is accepted: a file loaded again.
        (let ((old (hash-table-ref/default *theorem-table* name #f)))
          (if (and old (not (memq name *install-intentional-redefinitions*)) (not (alpha-equiv? old formula)))
              (error (string-append "install: `" (write-to-string name) "' is already installed with another statement ("
                                    (write-to-string (provenance-of name)) ").  Retract it first, (retract-theorem! '"
                                    (write-to-string name) "), or choose a new name."))))
        ;; The companion NAME-rev is written below.  A statement of that name which is not NAME's
        ;; companion stands in its own right, asserted or proved: it is not overwritten.
        (let ((rev (rev-name-of name)))
          (if (and (hash-table-ref/default *theorem-table* rev #f) (not (eq? (rev-companion-source rev) name))
                   (flip-symmetric-core-in-formula formula))
              (error (string-append "install: `" (write-to-string name) "' would put its reversed form under the name `"
                                    (write-to-string rev) "', which is another installed statement.  Choose a new name."))))
        ;; a licence is for one statement, and ends when the name gets another
        (let ((l (hash-table-ref/default *mark-licences* name #f)))
          (if (and l (not (and (cdr l) (alpha-equiv? (cdr l) formula)))) (table-delete! *mark-licences* name)))
        (install--warn-overwrite! name formula)
        (let ((old (hash-table-ref/default *theorem-table* name #f)))
          (let ((rev (rev-name-of name)) (flipped (flip-symmetric-core-in-formula formula)))
            (if (and flipped (not (eq? (rev-companion-source rev) name)))
                (install--warn-overwrite! rev flipped)))      ; a statement that was not NAME's companion
          (if (and old (not (alpha-equiv? old formula))) (orphan-companions! name)))
        (table-set! *provenance* name 'asserted)        ; until the mark is licensed, below
        (table-delete! *retracted-theorem-names* name)  ; installed again (2026-12-19)
        (table-set! *theorem-table* name formula)
        (hash-table-delete! *lemma-fingerprint-memo* name)   ; stale on reinstall
        ;; NAME is being installed as a theorem in its own right, so it is not
        ;; (any longer) somebody's auto-minted companion.  Matters only for a
        ;; hand-written theorem whose name happens to end in -rev.
        (table-delete! *rev-companion-source* name)
        ;; nor a view's companion (2026-12-16); def-functor records the link after this call
        (let ((views (view-companion-table)))
          (if views (table-delete! views name)))
        (if (or (eq? *current-provenance* 'asserted)
                ;; the same statement again, now called a definition
                (and (not *vnb-loading*) (memq *current-provenance* '(primitive definitional))
                     (let ((f (hash-table-ref/default *asserted-statements* name #f)))
                       (and f (alpha-equiv? f formula)))))
            (table-set! *asserted-statements* name formula)
            (table-delete! *asserted-statements* name))
        (let ((src (safe-load-pathname)))   ; #f at the REPL; qed installs interactively
          (when src (table-set! *theorem-source* name src)))
        (register-provenance! name *current-provenance*)
        (install-macete! name (theorem->elementary-macete formula name))
        ;; Symmetric-core theorems also install a reverse-direction macete.
        (let ((flipped (flip-symmetric-core-in-formula formula)))
          (when flipped
            (let ((rev-name (string->symbol
                             (string-append (symbol->string name) "-rev"))))
              (table-set! *theorem-table* rev-name flipped)
              (table-delete! *retracted-theorem-names* rev-name)
              (hash-table-delete! *lemma-fingerprint-memo* rev-name)
              ;; Record the parentage HERE, where the name is chosen, so the
              ;; ledger reads a companion's debt off its forward.
              (table-set! *rev-companion-source* rev-name name)
              (register-provenance! rev-name *current-provenance*)
              (install-macete! rev-name
                (theorem->elementary-macete flipped rev-name)))))
        name))))

;;; Re-marking and installing are all or nothing; install-theorem! keeps its own report of an error.
(set! register-provenance! (atomic register-provenance!))
(set! declare-named-only! (atomic declare-named-only!))
(set! install-theorem!
  (let ((install install-theorem!))
    (lambda (name formula) (vnb-guard (lambda () (all-or-nothing (lambda () (install name formula))))))))
(undoable-variable! (lambda () *current-provenance*) (lambda (v) (set! *current-provenance* v)))
(undoable-variable! (lambda () *named-only-macetes*) (lambda (v) (set! *named-only-macetes* v)))
(undoable-variable! (lambda () *named-only-late-declarations*) (lambda (v) (set! *named-only-late-declarations* v)))
(undoable-variable! (lambda () *proven-theorem-names*) (lambda (v) (set! *proven-theorem-names* v)))
(undoable-variable! (lambda () *support-theorem-names*) (lambda (v) (set! *support-theorem-names* v)))
(undoable-variable! (lambda () *install-duplicates*) (lambda (v) (set! *install-duplicates* v)))

(define (lookup-theorem name)
  (or (hash-table-ref/default *theorem-table* name #f)
      (error (string-append "lookup-theorem: unknown theorem" (replaced-hint name)) name)))

;;; -----------------------------------------------------------------------
;;; Apply a named macete to a sequent node

(define (apply-macete! name sqn)
  ((lookup-macete name) sqn))

;;; -----------------------------------------------------------------------
;;; Apply a named macete to a wff, outside any proof.
;;; Returns a new wff if any rewrite fires, or #f if nothing matches.
;;; Uses an empty local context as the seed; lc-extend builds it up
;;; as the rewriter descends into implications, conjunctions, etc.

(define (apply-macete name w)
  (vnb-guard
    (lambda ()
      (let-values (((schema-vars core)
                    (strip-foralls (prenex-positive (lookup-theorem name)))))
        (let-values (((conditions source replacement)
                      (extract-rewrite-patterns core)))
          (let* ((g      (wff-formula w))
                 (result (rewrite-expr source replacement schema-vars
                                       conditions g '()))
                 (new-g  (car result)))
            (if (alpha-equiv? new-g g) #f (wff-child w new-g))))))))

;;; -----------------------------------------------------------------------
;;; Apply a definitional/equational macete to an ASSUMPTION -- the
;;; hypothesis-side dual of apply-macete!.  Where apply-macete! unfolds a
;;; defined predicate in the GOAL, this unfolds it inside a cited assumption,
;;; replacing H by its equivalent body IN PLACE.  Together with `ai` this is
;;; the hypothesis-side counterpart of the goal-side `mac`/`di` pair: it lets
;;; a proof reach the typing conjuncts and quantified payload that were
;;; otherwise locked inside a folded hypothesis.
;;;
;;; SOUNDNESS.  Replacing assumption H by H' is sound exactly when H => H'.
;;; We gate on macete-equivalence?: the macete's core must be a genuine
;;; two-way equivalence (IFF / = / ==, the same class install-theorem! flags
;;; for a -rev companion), so H <=> H' (UNDER the macete's side-conditions)
;;; and the rewrite loses nothing.  Every def-predicate / def-functoid unfold
;;; is an unconditional IFF and qualifies.
;;;
;;; CONDITIONAL equivalences (e.g. preimage-complement, an equation that holds
;;; only when the typing side-conditions do) are supported the IMPS way: the
;;; rewrite fires and each side-condition that is not already discharged from
;;; the assumption context is SPAWNED as a minor-premise subgoal -- never
;;; silently dropped.  Conditions already present among the assumptions are
;;; discharged automatically (local-ctx is seeded with them), so unfolding the
;;; other hypotheses first -- with mac-h -- makes most side-conditions vanish.
;;; The main rewritten sequent is returned FIRST so focus-after-rule keeps the
;;; user on the main line, with the conditions as additional open goals.

(define (macete-equivalence? name)
  (let ((thm (hash-table-ref/default *theorem-table* name #f)))
    (and thm (flip-symmetric-core-in-formula thm) #t)))

;;; The S-10 rogue (undetermined-by-the-match) schema vars of name's
;;; source->replacement rewrite; '() = clean.  mac-h refuses a rewrite with
;;; rogue vars, declining the inert/-rev directions exactly as the goal side
;;; does at install time -- otherwise a var like a codomain `t' present only in
;;; the replacement/conditions would be conjured free.
(define (macete-rogue-vars name)
  (let-values (((schema-vars core)
                (strip-foralls (prenex-positive (lookup-theorem name)))))
    (let-values (((conditions source replacement)
                  (extract-rewrite-patterns core)))
      (let loop ((vs (theorem-rogue-schema-vars schema-vars conditions
                                                source replacement))
                 (seen '()))
        (cond ((null? vs) (reverse seen))
              ((member (car vs) seen) (loop (cdr vs) seen))
              (else (loop (cdr vs) (cons (car vs) seen))))))))

(define (apply-macete-to-assumption! name hyp-formula sqn)
  (and (macete-equivalence? name)
       (null? (macete-rogue-vars name))
       (let* ((asms (sequent-node-assumptions sqn))
              (f    (asms-find asms hyp-formula)))
         (and f
              (let-values (((schema-vars core)
                            (strip-foralls (prenex-positive (lookup-theorem name)))))
                (let-values (((conditions source replacement)
                              (extract-rewrite-patterns core)))
                  (let* ((goal      (sequent-node-assertion sqn))
                         (dg        (sqn-dg sqn))
                         (h         (wff-formula f))
                         (local-ctx (map wff-formula asms))
                         (result    (fluid-let ((*macete-spawn-conditions?* #t)
                                                (*rewrite-owe-definedness?* (rw--theorem-macete? name)))
                                      (rewrite-expr source replacement schema-vars
                                                    conditions h local-ctx)))
                         (new-h     (car result))
                         (minors    (cdr result)))
                    (and (not (alpha-equiv? new-h h))
                         (rw--note-owed-minors!
                          (dg-apply-rule! dg `(macete-hyp ,name ,source ,replacement)
                           (cons (make-sequent
                                  (context-add-assumption
                                   (context-remove-assumption asms f)
                                   (wff-child f new-h))
                                  goal)
                                 (map (lambda (mp)
                                        (make-sequent asms (wff-child goal mp)))
                                      minors))
                           sqn))))))))))
