;;; structures.scm -- mathematical structure definitions
;;;
;;; (def-structure name slots axiom-names)
;;;
;;;   name        — symbol, e.g. 'NORMEDSPACE
;;;   slots       — list of (NAME KIND . EXTRA) entries in DECLARATION ORDER:
;;;                   (NAME carrier)
;;;                   (NAME op DOMAIN RANGE)
;;;                   (NAME constant SET)
;;;                   (NAME family CARRIER)          a set of subsets of CARRIER
;;;                   (NAME family-fun FAMILY RANGE) a function on the family FAMILY
;;;                   (NAME relation CARRIER)        a set of pairs of points of CARRIER
;;;                   (NAME relation C1 C2 ... Cn)   a set of n-tuples (LIST x1 ... xn),
;;;                                                  xi a point of Ci (n >= 2; n = 2
;;;                                                  with C1 = C2 is the line above)
;;;                 (also `derived' and `substructure', below).
;;;                 Carrier and op accessor names appear bare in domain/range;
;;;                 def-structure expands them to (ACCESSOR s) automatically.
;;;   axiom-names — list of (PROPERTY accessor ...) clauses: each names a
;;;                 characteristic law (operation-properties.scm) and the
;;;                 accessors it constrains, e.g. (is-associative MUL A).
;;;                 build-is-axiom folds them into the IS-NAME definition.
;;;
;;; Nothing in the library calls this directly.  The surface is the macro
;;; `declare-structure`, which expands to the procedure
;;; `def-structure-from-clauses`; that parses `(carriers ...)`, `(op ...)`,
;;; `(constant ...)`, `(derived ...)`, `(substructure ...)`, `(family ...)`,
;;; `(family-fun ...)`, `(relation ...)`, `(property ...)`
;;; and `(law ...)` clauses into the slot list.  The two are the same thing:
;;; the macro exists only to spare the caller the quoting.
;;;
;;; Auto-generates:
;;;   Accessor macetes (one per slot, indexed by position in declaration order):
;;;     (ACCESSOR s)  ->  (NTH k s)   for k = 1, 2, ..., n
;;;   Declaration order matters: two structures may share an accessor name
;;;   only if it sits at the same slot index in both (the install is global).
;;;   E.g. FIELD declares (carriers A), then ops ADD MUL NEG, then constants
;;;   ZERO ONE, then (carriers NON-ZERO) and (op INV ...) -- so ADD/MUL/NEG/
;;;   ZERO/ONE keep the same indices they have under RING.
;;;   IS-NAME definitional axiom in *library* -- SHAPE plus the named
;;;   characteristic laws, so IS-NAME genuinely means "is an X", not merely
;;;   "has the X-shape":
;;;     (FORALL s (IFF (IS-NAME s)
;;;                    (AND (= (LENGTH s) n)
;;;                         (IN (carrier1 s) SET)
;;;                         ...
;;;                         (IN (op1 s) (FUN domain1 range1))
;;;                         ...
;;;                         (property1 (accA s) ...)        ; from axiom-names
;;;                         ...)))
;;;   NAME-class axiom in *library*:
;;;     (FORALL s (IFF (IN s NAME) (IS-NAME s)))
;;;   so the bare symbol NAME is usable as a class in bounded quantification.
;;;
;;; -----------------------------------------------------------------------
;;; What a structure name denotes, and why operations over it are functoids
;;;
;;; A structure *species* -- the symbol NAME (ABELIAN-GROUP, RING, ...) -- is
;;; not itself a structure.  By the NAME-class axiom above it denotes the
;;; **proper class** { s | IS-NAME(s) }.  It is proper, not a set: there are,
;;; e.g., abelian groups of unboundedly large carrier, so the collection of
;;; all of them is too big to be a set.
;;;
;;; An individual structure -- an `ag` with IS-ABELIAN-GROUP(ag) -- is just a
;;; VNB list (a tuple) of LENGTH n.  The accessors are literally projections:
;;; (CARR ag) = (NTH 1 ag), (OPR ag) = (NTH 2 ag), and so on.  The IS-NAME axiom
;;; is exactly the shape constraint: right length, carriers are sets, ops land
;;; in the declared FUN classes.
;;;
;;; Consequence for any operation defined over a structure argument -- e.g.
;;; SUM-AG(ag, f, n) in sequences.scm.  Such an operation is a **functoid** (a
;;; syntactic term-former with defining rewrite rules), never a VNB function
;;; (a set of ordered pairs).  Two independent reasons:
;;;
;;;   1. Proper-class argument.  Its structure argument ranges over NAME, a
;;;      proper class.  A VNB function is a set; its domain must be a set.
;;;
;;;   2. Dependent codomain.  SUM-AG(ag,f,n) lands in (CARR ag) -- the result
;;;      class depends on the argument.  FUN(X,Y) needs fixed X,Y; it cannot
;;;      express a codomain that varies with the input.
;;;
;;; So a "signature" like  ABELIAN-GROUP x FUN(NN,CARR(ag)) x NN -> CARR(ag)  is
;;; informal shorthand, not a VNB object: a functoid has no membership type.
;;; What is real is a conditional **typing theorem** -- e.g. sum-ag-type:
;;;   IS-ABELIAN-GROUP(ag) AND f in FUN(NN,CARR(ag)) AND n in NN
;;;     ==> SUM-AG(ag,f,n) in CARR(ag).
;;; The term (SUM-AG ag f n) is well-formed for any arguments; it denotes
;;; something well-behaved only when those hypotheses hold (VNB partiality).

;;; A structure-def stores its slots in a single list, in declaration order.
;;; Each slot entry is (NAME KIND . EXTRA) where KIND ∈ {carrier, op, constant}:
;;;     carrier:   (NAME carrier)
;;;     op:        (NAME op DOMAIN RANGE)
;;;     constant:  (NAME constant SET)
;;; The accessor index of NAME is its position in this list (1-based), so
;;; declaration order controls which (NTH k s) reduction (NAME s) gets.  This
;;; lets a structure with extra slots (e.g. FIELD = RING + NON-ZERO + INV)
;;; keep the shared accessor indices stable, avoiding collision with the
;;; parent structure's global accessor macetes.
(define-record-type <structure-def>
  (%make-structure-def name slots axiom-names source-file)
  structure-def?
  (name         structure-def-name)
  (slots        structure-def-slots)        ; list of (name kind . extra) in declaration order
  (axiom-names  structure-def-axiom-names)
  (source-file  structure-def-source-file))   ; pathname (or #f) captured at declaration

;;; Backward-compat derived accessors.  Both list slots in declaration order
;;; (filtered by kind).
;;; Carriers, INCLUDING the derived ones (NON-ZERO is a carrier -- it is just
;;; not an independent one).  The hom generator wants the independent ones only,
;;; and asks for kind `carrier' directly.
;;; Tell wff.scm's destructuring-binder expander what a declared structure's
;;; slots are called, so `forall([[x,d] in metric-space], ...)' projects with
;;; PTS and DIST rather than NTH 1 and NTH 2.  See the long note at
;;; `*structure-slot-names-hook*' (wff.scm) for why this is a hook and not a
;;; forward reference.  Set here, beside the table it reads.
(set! *structure-slot-names-hook*
  (lambda (name)
    (let ((sd (hash-table-ref/default *structure-table* name #f)))
      (and sd (map car (structure-def-slots sd))))))

(define (structure-def-carriers sd)
  (let loop ((rest (structure-def-slots sd)) (acc '()))
    (cond
      ((null? rest) (reverse acc))
      ((memq (cadar rest) '(carrier derived))
       (loop (cdr rest) (cons (caar rest) acc)))
      (else (loop (cdr rest) acc)))))

(define (structure-def-op-specs sd)
  ;; Re-emit each op/constant slot in the old shape:
  ;;   (NAME DOMAIN RANGE) for ops, (NAME SET) for constants.
  (let loop ((rest (structure-def-slots sd)) (acc '()))
    (cond
      ((null? rest) (reverse acc))
      ((memq (cadar rest) '(op constant))
       (loop (cdr rest) (cons (cons (caar rest) (cddar rest)) acc)))
      (else (loop (cdr rest) acc)))))

(define *structure-table* (make-equal-hash-table))

(define (lookup-structure name)
  (hash-table-ref/default *structure-table* name #f))

;;; -----------------------------------------------------------------------
;;; The DECLARATION, kept verbatim.
;;;
;;; Everything else here stores the EXPANSION of a declaration -- the slot
;;; list, the IS-X axiom.  Neither can be printed back to the reader: the
;;; expansion of COMMUTATIVE-RING is a six-conjunct IFF over `s' whose one
;;; interesting clause is buried in it, and the pretty-printer that used to
;;; unbury it (destructure-isx-expr, interactive.scm) did so by inventing
;;; bound variables NAMED AFTER THE ACCESSORS -- printing a string that reads
;;; back, through the scope-blind head registry, as a different formula.
;;; What a reader wants is the two lines that were actually written:
;;;
;;;   (declare-structure COMMUTATIVE-RING
;;;     (same-shape-as RING)
;;;     (law "forall([a in carr(s), b in carr(s)], mul(s)(a, b) = mul(s)(b, a))"))
;;;
;;; so we keep them.  def-structure-from-clauses is the single funnel --
;;; `declare-structure' is a macro that expands to it, and nothing else in the
;;; library reaches def-structure directly -- so one hash-table set! there
;;; catches every structure, shape and refinement alike.  Law strings are stored
;;; AS WRITTEN, in surface syntax: they parse.
(define *structure-decl-table* (make-equal-hash-table))

(define (record-structure-declaration! name clauses)
  (table-set! *structure-decl-table* name clauses))

(define (structure-declaration name)
  (hash-table-ref/default *structure-decl-table* name #f))

;;; The declaration as source text, ready to drop into a fenced code block.
;;;
;;; A law is a STRING and must print as one -- but `write' escapes the newlines
;;; of a law written over several lines into a literal \n, which is unreadable
;;; and is not how it appears in the source.  A Scheme string literal may span
;;; lines, so we emit the characters as they were written.  Laws contain no `"'
;;; or `\' (they are surface-syntax formulas), and we escape them anyway rather
;;; than rely on that.
(define (structure--write-clause-datum d)
  (cond
    ((string? d)
     (display "\"")
     (string-for-each (lambda (c)
                        (case c
                          ((#\" #\\) (display "\\") (display c))
                          (else      (display c))))
                      d)
     (display "\""))
    ((pair? d)
     (display "(")
     (let loop ((xs d) (first #t))
       (cond ((null? xs) (display ")"))
             ((not (pair? xs))            ; improper tail
              (display " . ") (structure--write-clause-datum xs) (display ")"))
             (else
              (unless first (display " "))
              (structure--write-clause-datum (car xs))
              (loop (cdr xs) #f)))))
    (else (write d))))

(define (structure-declaration->string name)
  (let ((clauses (structure-declaration name)))
    (and clauses
         (with-output-to-string
           (lambda ()
             (display "(declare-structure ") (display name) (newline)
             (let loop ((cs clauses))
               (unless (null? cs)
                 (display "  ") (structure--write-clause-datum (car cs))
                 (if (null? (cdr cs)) (display ")") (newline))
                 (loop (cdr cs)))))))))

;;; -----------------------------------------------------------------------
;;; ONE NAME, ONE SLOT.
;;;
;;; An accessor macete is keyed by NAME and is GLOBAL: `mul' rewrites (MUL s)
;;; to (NTH k s) for EVERY s, whatever structure s is.  So a name may live at
;;; exactly one index, library-wide.  Three names did not:
;;;
;;;     nrm : normed-ag@5  normed-field@7
;;;     mul : monoid@2 group@2 semigroup@2 abelian-group@2 comm-monoid@2
;;;           normed-ag@2   ...but ring@3 field@3 normed-field@3
;;;     inv : group@4 abelian-group@4 normed-ag@4   ...but field@8
;;;
;;; Only one rewrite survives per name (the last structure to declare it wins),
;;; and it is then WRONG for every other structure.  This was not theoretical:
;;; `mul' held the group family's index 2, so
;;;
;;;     (mac 'mul) on (MUL ZZ-RING)  -->  (NTH 2 ZZ-RING)  -->  binplus
;;;
;;; and the checker would take `mul(zz-ring) = binplus' -- the multiplication of
;;; the integers is ADDITION -- all the way to a qed.  (Billed, at least: the
;;; macete appears in the bill as the asserted leaf `mul'.  No library proof ever
;;; cited one, which is why nobody noticed.)  numeric-instances.scm advertises
;;; exactly this computation as a feature.
;;;
;;; So: an accessor name is registered with its index, and a name claimed at a
;;; SECOND index is AMBIGUOUS -- no global reduction can be right for it.  We
;;; install none, and withdraw the one already installed: (mac 'mul) is now an
;;; unknown macete rather than a false one.  `accessor-index-audit' names the
;;; ambiguous accessors, and the test suite pins the list, so a NEW collision --
;;; e.g. a numbered carrier CARRj put at slot j in one structure and slot j' in
;;; another -- fails loudly instead of installing a lie.
;;;
;;; Resolving the three (renaming one side of each, restoring the reductions) is
;;; a separate, deliberate change to library vocabulary.
(define *accessor-index* (make-equal-hash-table))   ; name -> (index . structure)
(define *ambiguous-accessors* (make-equal-hash-table))  ; name -> ((struct . idx) ...)

(define (accessor-ambiguous? name)
  (hash-table-ref/default *ambiguous-accessors* name #f))

;;; Every accessor claimed at more than one slot index, as
;;;   ((name (struct . idx) (struct . idx) ...) ...)
;;; Empty => every accessor name denotes one slot, and every accessor macete is
;;; sound.  Companion to case-fold-audit / constant-binder-audit.
(define (accessor-index-audit)
  (map (lambda (name)
         (cons name (reverse (hash-table-ref/default *ambiguous-accessors* name '()))))
       (sort (hash-table-keys *ambiguous-accessors*)
             (lambda (a b) (string<? (symbol->string a) (symbol->string b))))))

;;; Record NAME as living at slot K of structure STRUCT.  Returns #t if the name
;;; is unambiguous (so a global reduction is installable), #f if this claim
;;; collides with an earlier one -- in which case the earlier macete, now known
;;; to be wrong for at least one structure, is WITHDRAWN.
;;; ENGLISH READINGS FOR ACCESSORS, GENERATED HERE.
;;;
;;; 178 of the tree's 414 heads carry no `english' -- and 28 of those are
;;; ACCESSORS, which between them account for the bulk of what a reader meets:
;;; `carr' alone occurs 2168 times in installed formulas and reads as nothing.
;;; Since the Focus workspace made every head hover-sensitive (2026-09-11) an
;;; undeclared reading is a hole the READER sees, not a gap in a table.
;;;
;;; Writing a `notation!' beside each accessor in each structure file would be
;;; sixty-odd hand edits that a new structure can silently forget.  The
;;; declaration already knows the accessor's name, so the reading is generated
;;; from it, ONCE, here -- and every structure declared from now on gets one
;;; for free.
;;;
;;; The name -> word table is hand-written because it has to be: `carr' does
;;; not mechanically yield "carrier", and a wrong reading is worse than none.
;;; Anything absent from it falls back to a form that is merely uninformative,
;;; never wrong.  Kept beside the registration rather than in operators.scm so
;;; that adding an accessor and naming it are the same edit.
(define *accessor-english*
  '((ACT      . "scalar action")      (ADD      . "addition")
    (CARR     . "carrier")            (DIST     . "distance function")
    (FNRM     . "norm on the scalar field")
    (IDEN     . "identity element")   (IDL      . "distinguished ideal")
    (INV      . "inverse operation")  (IP       . "inner product")
    (MEAS     . "measure")            (MUL      . "multiplication")
    (MUL-INV  . "multiplicative inverse")
    (NEG      . "negation")           (NON-ZERO . "non-zero elements")
    (NRM      . "norm")               (ONE      . "multiplicative identity")
    (OPENS    . "open sets")          (OPR      . "group operation")
    (PTS      . "points")             (REL      . "equivalence relation")
    (SCAL     . "scalar ring")        (SIGMA    . "sigma-algebra")
    (VADD     . "vector addition")    (VEC      . "vectors")
    (VNEG     . "vector negation")    (VNRM     . "vector norm")
    (VZERO    . "zero vector")        (ZERO     . "additive identity")))

;;; Declare NAME's reading, unless it already has one -- a hand-written
;;; `notation!' in a structure file always wins over this default.
(define (register-accessor-english! name)
  (let ((e (operator-ref name)))
    (if (not (and e (operator-english e)))
        (let ((word (assq name *accessor-english*)))
          (notation! name 'kind 'accessor 'arity 1
                     'english (if word
                                  (string-append "the " (cdr word) " of $1")
                                  (string-append "the "
                                                 (string-downcase (symbol->string name))
                                                 " slot of $1")))))))

(define (register-accessor-index! name k struct)
  (register-accessor-english! name)
  (let ((prev (hash-table-ref/default *accessor-index* name #f)))
    (cond
      ((not prev)
       (table-set! *accessor-index* name (cons k struct))
       (not (accessor-ambiguous? name)))
      ((= (car prev) k)                    ; same slot: consistent, keep it
       (not (accessor-ambiguous? name)))
      (else
       (let ((hits (hash-table-ref/default *ambiguous-accessors* name '())))
         (table-set! *ambiguous-accessors* name
           (cons (cons struct k)
                 (if (null? hits)
                     (list (cons (cdr prev) (car prev)))
                     hits))))
       ;; the installed rewrite is wrong for at least one of the claimants
       (table-delete! *macete-table* name)
       #f))))

;;; ONE NAME, ONE SLOT, REFUSED AT THE DOOR (the user, 2026-11-05).  An accessor
;;; name already held at slot j by another structure, declared here at slot k /= j,
;;; is an ERROR before anything is registered: the message names the structure and
;;; the slot that hold it.  Without this the declaration went through silently,
;;; register-accessor-index! marked the name ambiguous and WITHDREW its reduction --
;;; for the older structure too -- and only the load-end accessor-index-audit said
;;; so; at the REPL nothing said so.  A name repeated inside one declaration is
;;; refused the same way.  Re-declaring a structure under its own name is allowed.
(define (def-structure--refuse-slot-clash! name slots)
  (define (refuse! msg)
    ;; def-structure-from-clauses recorded the declaration verbatim before
    ;; expanding it; a refused NEW structure must leave no trace in the browser.
    (if (not (lookup-structure name))
        (table-delete! *structure-decl-table* name))
    (error msg))
  (let loop ((rest slots) (k 1) (seen '()))
    (unless (null? rest)
      (let* ((slot-name (caar rest))
             (prev (hash-table-ref/default *accessor-index* slot-name #f)))
        (if (memq slot-name seen)
            (refuse! (string-append
                    "declare-structure " (symbol->string name) ": the component name "
                    (symbol->string slot-name)
                    " is declared twice; choose another name for one of them")))
        (if (and prev (not (= (car prev) k)) (not (eq? (cdr prev) name)))
            (refuse! (string-append
                    "declare-structure " (symbol->string name) ": the component name "
                    (symbol->string slot-name) " is already the accessor of slot "
                    (number->string (car prev)) " of " (symbol->string (cdr prev))
                    "; here it would be slot " (number->string k)
                    ".  An accessor name denotes one slot in every structure. "
                    "Choose another name, or place it at slot "
                    (number->string (car prev)) ".  Nothing was declared.")))
        (loop (cdr rest) (+ k 1) (cons slot-name seen))))))

;;; Install macete: (accessor s) -> (NTH k s) for any s.
;;;
;;; PROVENANCE: definitional.  (CARR s) = (NTH 1 s) IS the definition of the
;;; accessor -- def-structure mints the name and this equation together, exactly
;;; as def-functoid mints a functoid and its unfold (which is stamped
;;; definitional for the same reason).  Left unstamped it defaults to `asserted',
;;; and every proof that so much as projects a slot picks up a phantom debt leaf
;;; named `carr' -- which is what the functoriality proofs' bills read before
;;; this line existed: "modulo {carr, opr, iden} [trust: none]".
;;;
;;; This is the same channel that billed the FALSE `mul' rewrite, so it is fair
;;; to ask what stops a wrong accessor macete from now being trusted silently.
;;; The answer is the two audits (accessor-index-audit, accessor-type-audit),
;;; both HARD gates in load.scm: an accessor name may denote only one slot, and
;;; may be applied only to a structure that has it.  A wrong one cannot load.
(define (install-accessor-macete! accessor-name k)
  (license-mark! accessor-name 'definitional #f)             ; a rewrite rule, no statement
  (register-provenance! accessor-name 'definitional)
  (install-macete! accessor-name
    (make-elementary-macete
      '(svar)
      '()
      `(,accessor-name svar)
      `(NTH ,k svar)
      accessor-name)))                    ; the NAME in the rule tag (batch 10-C)

;;; -----------------------------------------------------------------------
;;; INSTANCES: an accessor of a CONCRETE structure reduces to its VALUE.
;;;
;;; (MUL ZZ-RING) MEANS bintimes.  Saying so took three steps -- `slot' to reach
;;; (NTH 3 ZZ-RING), `mac' the tuple equation to expose the list, `nth-r' to
;;; project -- of which the last two are pure bookkeeping: the answer is fixed
;;; the moment the instance is declared, and nothing about a proof can change it.
;;; Worse, the intermediate step puts NTH -- the REPRESENTATION -- in the user's
;;; goal.  Which slot MUL occupies is an implementation fact about the RING
;;; tuple; a reader of the goal should never meet it.
;;;
;;; So declare-instance! does the projection once, at declaration time, and
;;; installs (ACC NAME) -> value_k as a ground macete, one per slot.  `slot'
;;; fires those when the accessor's argument IS an instance, and falls back to
;;; the (NTH k s) reduction for a variable structure -- where there is nothing
;;; to project to, and where the machinery that wants NTH form
;;; (fnc--normalize-goal!) lives.
;;;
;;; THE TUPLE EQUATION IS A DEFINITION, and goes in through def-constant.
;;; (= ZZ-RING (LIST ZZ binplus bintimes binneg 0 1)) is what the name ZZ-RING
;;; MEANS -- nothing else pins it -- so it is `definitional', as rr-ms-def
;;; already was, and not an asserted phantom debt leaf that every proof touching
;;; the integers-as-a-ring had to pay.  The mathematical content of the instance
;;; is IS-RING(ZZ-RING), which stays an asserted axiom and stays billed.
;;;
;;; PROVENANCE IS THEN INHERITED, never invented: the value equation is the tuple
;;; equation plus two definitional steps, so it is worth exactly what the tuple
;;; equation is worth -- read off (provenance-of DEF-AXIOM), not hard-coded.  A
;;; hard-coded `definitional' here would silently launder any instance later
;;; declared on an asserted equation: the def-view-as bug, one level down.
;;;
;;; The length check is a gate, not a convenience: a tuple whose length differs
;;; from its structure's shape cannot satisfy that structure's IS-X (which pins
;;; length(s) = n), and declaring one was a real inconsistency once (the 7-tuple
;;; RR-NORMED-FIELD asserted IS-RING, fixed 2026-05-30).  Now it cannot load.

;; inst -> (struct . ((acc macete-name value) ...))
(define *structure-instances* (make-equal-hash-table))

(define (instance-structure inst)
  (let ((e (hash-table-ref/default *structure-instances* inst #f)))
    (and e (car e))))

;;; The macete (ACC INST) -> value, or #f if INST is not an instance / has no
;;; such slot.  The ONE lookup `slot' uses; nothing else should fire these.
;;; The instance's components, in slot order, or #f if INST is not an instance.
(define (instance-tuple inst)
  (let ((e (hash-table-ref/default *structure-instances* inst #f)))
    (and e (map caddr (cdr e)))))

(define (instance-value-macete inst acc)
  (let ((e (hash-table-ref/default *structure-instances* inst #f)))
    (and e (let ((hit (assq acc (cdr e)))) (and hit (cadr hit))))))

(define (instance-value-macete-name? name)
  (there-exists? (hash-table-values *structure-instances*)
    (lambda (e)
      (there-exists? (cdr e) (lambda (p) (eq? (cadr p) name))))))

;;; ((INST STRUCT (ACC . value) ...) ...) -- what the instances project to.
(define (instance-audit)
  (map (lambda (inst)
         (let ((e (hash-table-ref/default *structure-instances* inst '(#f))))
           (cons* inst (car e)
                  (map (lambda (p) (cons (car p) (caddr p))) (cdr e)))))
       (sort (hash-table-keys *structure-instances*)
             (lambda (a b) (string<? (symbol->string a) (symbol->string b))))))

;;; Declare NAME as the STRUCT-shaped tuple TUPLE, defining it by the equation
;;; DEF-AXIOM -- kept under the name it always had, so every existing
;;; (mac 'zz-ring-def) still cites it.
;;;
;;; It also registers NAME as a definitional structure with STRUCT as its parent,
;;; so that every declared instance HAS a card, appears in (known-structures) and
;;; is a node in the structure graph.  RR-MS and CC-MS did not: the six numeric
;;; instances were registered by hand (numeric-instances.scm) and the two metric
;;; spaces were forgotten, so `(describe-structure 'RR-MS)' answered "Unknown
;;; structure" -- for a constant the library proves theorems about.  A later,
;;; deeper registration still overrides this one (ZZ-RING's parent is
;;; EUCLIDEAN-RING, not the RING shape it was declared with); the point is that
;;; forgetting one can no longer LOSE it.
(define (declare-instance! name struct def-axiom tuple)
  (let* ((shape (declared-structure-shape struct 'class)) (slots (and shape (structure-slot-names shape))))
    (if (not slots)
        (error "declare-instance!: unknown structure" struct))
    (if (not (= (length slots) (length tuple)))
        (error "declare-instance!: tuple length does not match the shape of"
               struct (list 'got (length tuple) 'want (length slots))))
    (for-each (lambda (acc)                          ; before anything is written (2026-12-15)
                (let ((mname (symbol-append name '@ acc)))
                  (if (or (hash-table-ref/default *macete-table* mname #f) (installed-statement mname))
                      (error "declare-instance!: macete name already taken" mname))))
              slots)
    (def-constant name (list def-axiom `(= ,name (LIST ,@tuple))))
    (register-definitional-structure! name struct)
    (let ((prov (provenance-of def-axiom)))
      (table-set! *structure-instances* name
        (cons struct
              (let loop ((accs slots) (vals tuple) (k 1) (acc '()))
                (if (null? accs)
                    (reverse acc)
                    (let ((mname (symbol-append name '@ (car accs))))
                      (if (hash-table-ref/default *macete-table* mname #f)
                          (error "declare-instance!: macete name already taken" mname))
                      ;; The slot equation goes in as a THEOREM, not as a bare
                      ;; rewrite rule.  install-theorem! builds the same
                      ;; elementary macete from it, so `slot' and `mac' behave
                      ;; exactly as before -- but the hypothesis side now works
                      ;; too: apply-macete-to-assumption! rebuilds its rule from
                      ;; (lookup-theorem name), so a macete that is not a theorem
                      ;; can never rewrite an assumption.  It IS a fact --
                      ;; (ADD ZZ-RING) == binplus is what ZZ-RING MEANS -- and
                      ;; transport! (transport.scm) needs to cite it as one.
                      ;; `==' (not `='): the slot value is unconditionally that
                      ;; term, so no definedness obligation is owed.
                      (if (eq? prov 'definitional)
                          (license-mark! mname 'definitional `(== (,(car accs) ,name) ,(car vals))))
                      (fluid-let ((*current-provenance* prov))
                        (install-theorem! mname
                          `(== (,(car accs) ,name) ,(car vals))))
                      (register-provenance! mname prov)
                      (loop (cdr accs) (cdr vals) (+ k 1)
                            (cons (list (car accs) mname (car vals)) acc)))))))))
  name)

;;; Expand bare accessor names in a domain/range expression to (ACCESSOR s).
;;; Recurses through the full cons tree so nested CARTESIAN etc. are handled.
(define (expand-accessors expr all-accessors ivar)
  (cond
    ((and (symbol? expr) (member expr all-accessors))
     `(,expr ,ivar))
    ((pair? expr)
     (if (assq ivar (formula-binder-names expr))       ; (SEP s A .. ACC ..) would read (ACC s) at the bound s
         (error "expand-accessors: a binder has the name of the instance variable; rename it" ivar expr))
     (cons (expand-accessors (car expr) all-accessors ivar)
           (expand-accessors (cdr expr) all-accessors ivar)))
    (else expr)))

;;; Build the IS-NAME definitional axiom formula.
;;; Instance variable is always 's.
;;; `properties' is the axiom-names list: each entry is (NAME accessor ...),
;;; a named operation-property (operation-properties.scm) applied to the
;;; structure's accessors.  It becomes the conjunct (NAME (acc1 s) ...) of
;;; the IS-X definition, so IS-X carries the structure's characteristic
;;; laws, not just its shape.
;;; THE CARRIERS OF A RELATION SLOT (2026-12-06, gap G1 of the Sylvester-Gallai
;;; port).  A relation slot is stored as (R relation C) -- the BINARY relation on
;;; the carrier C, batch 40's slot, read as C x C -- or (R relation C1 ... Cn),
;;; n >= 2, an n-ary relation, a set of n-tuples (LIST x1 ... xn) with xi in Ci.
;;; structure--relation-carriers returns C1 ... Cn, (C C) for the binary slot.
(define (structure--relation-carriers slot)
  (let ((cs (cddr slot)))
    (if (and (pair? cs) (null? (cdr cs)))
        (list (car cs) (car cs))
        cs)))

;;; The stored carriers of a declaration clause (relation R C1 ... Cn): (C) for one
;;; name or for two equal names (the binary relation, one spelling), else the
;;; names as written.  Refuses a clause without a carrier or with a non-symbol.
(define (structure--relation-clause-carriers name clause)
  (let ((cs (if (pair? (cdr clause)) (cddr clause) '())))
    (if (or (not (pair? (cdr clause))) (not (symbol? (cadr clause)))
            (null? cs) (not (every symbol? cs)))
        (error (string-append
                "declare-structure " (symbol->string name)
                ": a (relation R C1 ... Cn) clause names the relation and at least one"
                " carrier, all symbols; one carrier C is the binary relation on C")
               clause))
    (if (or (null? (cdr cs))
            (and (null? (cddr cs)) (eq? (car cs) (cadr cs))))
        (list (car cs))
        cs)))

(define (build-is-axiom struct-name slots properties #!optional laws ivar0)
  (let* ((ivar          (if (default-object? ivar0) 's ivar0))
         (all-accessors (map car slots))
         (is-name       (symbol-append 'IS- struct-name))
         (n             (length slots))
         ;; extra LAWS: raw conjuncts (surface syntax welcome), free variable `s'.
         ;; MODULE's action axioms are of this kind -- no named operation-property
         ;; expresses r.(x+y) = r.x + r.y -- and it used to hand-write its whole
         ;; IS-MODULE IFF for want of them.
         (law-conjuncts (if (default-object? laws)
                            '()
                            (map structure--law->formula laws)))
         (property-conjuncts
          (map (lambda (prop)
                 (cons (car prop)
                       (map (lambda (a) (expand-accessors a all-accessors ivar))
                            (cdr prop))))
               properties))
         (slot-conjuncts
          ;; Emit the membership conjunct(s) per slot, in declaration order.
          ;; Carriers use the (IN _ SET) form (no separate SET(_) predicate).
          ;; A slot may contribute MORE than one conjunct (a derived carrier
          ;; contributes two), so this is append-map, not map: a nested (AND a b)
          ;; inside the conjunct chain would print the same but re-parse
          ;; right-associated, and the docs' round-trip gate rightly rejects that.
          (append-map
           (lambda (slot)
                 (let ((name (car slot)) (kind (cadr slot)))
                   (case kind
                     ((carrier)
                      `((IN (,name ,ivar) SET)))
                     ((op)
                      (let ((dom (expand-accessors (caddr  slot) all-accessors ivar))
                            (rng (expand-accessors (cadddr slot) all-accessors ivar)))
                        `((IN (,name ,ivar) (FUN ,dom ,rng)))))
                     ((constant)
                      (let ((set (expand-accessors (caddr slot) all-accessors ivar)))
                        `((IN (,name ,ivar) ,set))))
                     ;; A DERIVED carrier is a carrier CARVED OUT of another by a
                     ;; defining expression -- FIELD's NON-ZERO = CARR \ {ZERO}.
                     ;; It occupies a tuple slot (so accessor indices are stable),
                     ;; but it is not an independent sort: its value is FIXED by
                     ;; the others, so IS-X says so.  Until 2026-07-12 NON-ZERO was
                     ;; a plain carrier and IS-FIELD said NOTHING relating it to
                     ;; CARR -- a field's NON-ZERO could have been any set at all,
                     ;; the equation living in a separate ASSERTED axiom
                     ;; (field-non-zero-carrier).  A definition should not need a
                     ;; support to finish it.
                     ((derived)
                      (let ((defn (expand-accessors (cadddr slot) all-accessors ivar)))
                        `((IN (,name ,ivar) SET)
                          (= (,name ,ivar) ,defn))))
                     ;; A FAMILY slot (family F C) holds a set of subsets of the
                     ;; carrier C -- a sigma-algebra, a topology.  Its typing is
                     ;; what the old (constant F (POWER (POWER C))) spelling gave,
                     ;; so IS-X is unchanged by the re-declaration; what changes
                     ;; is the MORPHISM it generates (build-hom-axiom: a preimage
                     ;; condition, not the equation F(a) = F(b)).
                     ((family)
                      (let ((c (expand-accessors (caddr slot) all-accessors ivar)))
                        `((IN (,name ,ivar) (POWER (POWER ,c))))))
                     ;; A FUNCTION ON A FAMILY (family-fun M F R) -- a measure on
                     ;; the sigma-algebra F: typed as the (op M F R) spelling
                     ;; typed it; its morphism clause is transport along preimages.
                     ((family-fun)
                      (let ((dom (expand-accessors (caddr  slot) all-accessors ivar))
                            (rng (expand-accessors (cadddr slot) all-accessors ivar)))
                        `((IN (,name ,ivar) (FUN ,dom ,rng)))))
                     ;; A RELATION slot (relation R C) holds a set of PAIRS of
                     ;; points of the carrier C (batch 40, 2026-09-28): SETOID's
                     ;; REL.  Its typing is the honest one, a subset of C x C;
                     ;; as a second carrier it was only (IN (R s) SET).
                     ;; An N-ARY relation (relation R C1 ... Cn), n >= 3 or two
                     ;; distinct carriers (2026-12-06, Sylvester-Gallai batch 0,
                     ;; gap G1: ORDERED-GEOMETRY's betweenness), is a subset of
                     ;; the n-ary CARTESIAN; the binary slot (R relation C) reads
                     ;; as C x C, the text above unchanged.
                     ((relation)
                      (let ((cs (map (lambda (c) (expand-accessors c all-accessors ivar))
                                     (structure--relation-carriers slot))))
                        `((IN (,name ,ivar) (POWER (CARTESIAN ,@cs))))))
                     ;; A substructure slot is typed by its structure predicate:
                     ;; (substructure K FIELD) -> conjunct (IS-FIELD (K s)).
                     ((substructure)
                      (let ((type (caddr slot)))
                        `((,(symbol-append 'IS- type) (,name ,ivar)))))
                     (else
                      (error "build-is-axiom: unknown slot kind" kind slot)))))
               slots))
         ;; THE SETHOOD CONJUNCT (W1I, 2026-11-06, the user's decision "Go with the
         ;; s in SET sweep"): a structure is a SET, said by its definition, LAST so
         ;; that a consumer reading the conjuncts by position is untouched.  A
         ;; same-shape refinement inherits it through its parent conjunct.  With the
         ;; NBG confining relation it makes position 1 of every IS-X confining, so an
         ;; IS-X(v) guard confines v.  The citable form is the generated theorem
         ;; is-X-is-set (driver-kit.scm, dk-is-set-theorem!; isx-set--declared! below).
         (conjuncts
          (cons `(= (LENGTH ,ivar) ,n)
                (append slot-conjuncts property-conjuncts law-conjuncts
                        (list `(IN ,ivar SET)))))
         (body (conjuncts->and conjuncts)))
    `(FORALL ,ivar (IFF (,is-name ,ivar) ,body))))

(define (conjuncts->and cs)
  (cond
    ((null? cs)        'TRUTH)
    ((null? (cdr cs))  (car cs))
    (else              `(AND ,(car cs) ,(conjuncts->and (cdr cs))))))

;;; Build a guarded universal  (FORALL v1..vn. a1 => a2 => ... => concl)  and an
;;; iff-over-a-conjunction  (FORALL v1..vn. IFF(lhs, AND(c1,...,ck)))  from FLAT
;;; lists, so a deep formula is written as data rather than a hand-counted paren
;;; pyramid.  (The recurring miscount is always the same: a right-nested AND/IMPLIES
;;; chain loses its last close.  There is no last close to lose here.)
;;;
;;; Each takes a SINGULAR spelling as well: a bare symbol for BINDERS means one
;;; binder, and then the second argument is one FORMULA rather than a list of
;;; them --
;;;   (forall-guarded  'x '(IN x A) body)  =  (FORALL  x (IMPLIES (IN x A) body))
;;;   (forsome-guarded 'x '(IN x A) body)  =  (FORSOME x (AND     (IN x A) body))
;;; The singular spelling is what a deep ALTERNATING pyramid wants: it peels one
;;; binder at a time, so FORALL and FORSOME layers interleave in the order
;;; written.  The plural spelling puts all n binders outermost and so cannot
;;; express an alternation at all.
;;;
;;; Seven files -- ascoli-arzela-statement, ascoli-bridge, baire-category,
;;; frechet-open-mapping, order-zorn, seminorm-hahn-banach, separable -- each
;;; carried a private copy of this pair under its own prefix (aa- bb- ba- fr- oz-
;;; sn- sep-): fourteen byte-identical defines, because the FORSOME half was
;;; missing here and nobody writes half a pair.  Collapsed 2026-07-30.
(define (forall-guarded binders antecedents consequent)
  (if (symbol? binders)
      (forall-guarded (list binders) (list antecedents) consequent)
      (nest-quantifiers 'FORALL binders
        (fold-right (lambda (a acc) `(IMPLIES ,a ,acc)) consequent antecedents))))

;;; The existential mirror: the guards are CONJOINED with the body, where
;;; forall-guarded implies them.
(define (forsome-guarded binders guards body)
  (if (symbol? binders)
      (forsome-guarded (list binders) (list guards) body)
      (nest-quantifiers 'FORSOME binders
        (conjuncts->and (append guards (list body))))))

(define (forall-iff binders lhs conjuncts)
  (nest-quantifiers 'FORALL binders `(IFF ,lhs ,(conjuncts->and conjuncts))))

(define (symbol-append . syms)
  (string->symbol (apply string-append (map symbol->string syms))))

;;; --- the English of a structure predicate, derived from its name -----------
;;;
;;; IS-METRIC-SPACE -> "a is a metric space", and the same entry folds into a
;;; quantifier qualifier ("for every metric space a") because the table stores the
;;; bare NOUN plus its ARTICLE, not a finished sentence (wff-english.scm).
;;;
;;; Derived, never imposed: a `notation!' beside the structure overrides this, and
;;; `english-derived-nouns' lists every predicate still wearing the machine's
;;; wording -- which is where a human goes to write "Euclidean ring" over
;;; "euclidean ring".  A structure declared BEFORE this ran (or re-declared) keeps
;;; whatever a human already said.

(define *derived-structure-nouns* '())      ; is-name ... , in declaration order

(define (english-derived-nouns) (reverse *derived-structure-nouns*))

(define (structure--noun-of name)
  (let loop ((cs (string->list (string-downcase (symbol->string name)))) (acc '()))
    (cond ((null? cs) (list->string (reverse acc)))
          ((char=? (car cs) #\-) (loop (cdr cs) (cons #\space acc)))
          (else (loop (cdr cs) (cons (car cs) acc))))))

(define (structure--article-for phrase)
  (if (and (> (string-length phrase) 0)
           (memv (string-ref phrase 0) '(#\a #\e #\i #\o #\u)))
      "an" "a"))

(define (declare-structure-noun! is-name name)
  (let ((entry (operator-ref is-name)))
    (when (and entry (not (operator-noun entry)) (not (operator-english entry)))
      (let ((phrase (structure--noun-of name)))
        (notation! is-name 'kind 'predicate 'arity 1
                   'noun phrase 'article (structure--article-for phrase))
        (set! *derived-structure-nouns* (cons is-name *derived-structure-nouns*))))))

;;; The check of a structure: its name, its predicate, its defining axiom (2026-12-15).
;;; WHAT DECLARE-STRUCTURE DECLARED (2026-12-16).  symbol -> #(role structure shape parent), one entry for
;;; the predicate IS-X (role `predicate') and one for the class X (role `class').  Written by
;;; def-structure and def-substructure alone, after the definitions of both symbols are installed;
;;; the parent of a refinement is the one its definition names, and its shape is the parent's.  The
;;; kernel, the checkers and the commands below read it.  *definitional-structure-table* is for the
;;; browser: it holds instances too, and a file may write it.
(define *declared-structures* (make-strong-eqv-hash-table))
(define (declared-structure-entry sym role)
  (let ((e (and (symbol? sym) (hash-table-ref/default *declared-structures* sym #f))))
    (and e (eq? (vector-ref e 0) role) e)))       ; (what a proof rests on here: cert--vocabulary, certificates.scm)
(define (declared-structure-shape sym role)               ; -> structure-def, or #f
  (let ((e (declared-structure-entry sym role))) (and e (vector-ref e 2))))
(define (declared-structure-of-predicate sym)             ; IS-X -> X, or #f
  (let ((e (declared-structure-entry sym 'predicate))) (and e (vector-ref e 1))))
(define (record-declared-structure! name is-name shape parent)
  (table-set! *declared-structures* is-name (vector 'predicate name shape parent))
  (table-set! *declared-structures* name (vector 'class name shape parent)))

(define (structure--check! name is-axiom ivar slot-names)
  (let ((is-name (symbol-append 'IS- name)))
    ;; NAME is a class, { s | IS-NAME(s) }.  NBG has it when no binder of the laws ranges over proper
    ;; classes; the commands refuse such a comprehension everywhere else (2026-12-16).
    (let ((bad (pi--comp-unconfined-binder (definition-body (cdr is-axiom)))))
      (if bad
          (definition-fault! "declare-structure" name
            (string-append "has a law with a binder not confined to sets, " (pi--offender-description bad)
                           "; then there need be no class " (write-to-string name)
                           ".  Let the law speak of sets, or define a predicate with def-predicate."))))
    (check-definition! "declare-structure" (list name is-name)
      (list is-axiom
            (cons (symbol-append name '-class) `(FORALL ,ivar (IFF (IN ,ivar ,name) (,is-name ,ivar)))))
      slot-names
      'class-axiom)))

;;; THE ARROWS (2026-12-16).  IS-HOM-NAME is a definition like any other: one statement, under a new
;;; name, checked before anything is written.  A structure whose arrows are not the maps that preserve
;;; its slots says so in its declaration, with the clause (own-hom); then no definition is generated and
;;; `declare-hom!' gives the one there is.  Before, declare-hom! REPLACED the generated definition, and
;;; a theorem proved from the first stayed beside the second.
(define *structure-own-hom* (make-equal-hash-table))     ; structure -> #t
(define (structure-own-hom? name) (hash-table-ref/default *structure-own-hom* name #f))

(define (structure--check-hom! name slot-names build)    ; BUILD -> hom, args, axiom
  (call-with-values build
    (lambda (hom args axiom)
      (check-definition! "declare-structure" (list hom) (list (cons (symbol-append hom '-def) axiom))
                         (cons* name (symbol-append 'IS- name) slot-names)
                         #f)
      (structure--check-hom-set! name))))

(define (structure--check-hom-set! name)
  (let* ((hs (structure-hom-set-name name)) (used (symbol-in-use hs)))
    (if (and used (not (hash-table-ref/default *functoid-registry* hs #f)))    ; a reload is def-functoid's matter
        (definition-fault! "declare-structure" hs
          (string-append "is already in use, by `" (write-to-string used) "'; the set of arrows needs a new name")))))

(define (def-structure name slots axiom-names #!optional laws ivar0)
  (def-structure--refuse-slot-clash! name slots)
  ;; 2026-12-15: everything that can be refused is refused before the first write.
  (begin
    (begin
      (for-each refuse-bound-name! (cons* name (symbol-append 'IS- name) (map car slots)))
      (for-each (lambda (s)                 ; a slot may be shared with another structure, no more
                  (if (and (constant-symbol? (car s))
                           (not (eq? (hash-table-ref/default *constant-registry* (car s) #f) 'accessor)))
                      (definition-fault! "declare-structure" (car s)
                        "is already a constant that is not an accessor; a slot needs another name"))
                  (if (installed-statement (car s))         ; it would take the mark of the slot (2026-12-16)
                      (definition-fault! "declare-structure" (car s)
                        "already names an installed statement; a slot needs another name")))
                slots)
      (let ((old (lookup-structure name)))        ; given again: the same slots, of the same kinds
        (if (and old (not (equal? (structure-def-slots old) slots)))
            (definition-fault! "declare-structure" name
              "is already declared, with other slots; what was proved of it was proved of those")))
      (structure--check! name
        (cons (symbol-append 'IS- name)
              (build-is-axiom name slots axiom-names
                              (if (default-object? laws) '() laws)
                              (if (default-object? ivar0) 's ivar0)))
        's (map car slots))
      ;; ... the generated arrows too (2026-12-16): IS-HOM-NAME and HOM-NAME are new names
      (if (not (structure-own-hom? name))
          (structure--check-hom! name (map car slots) (lambda () (build-hom-axiom name slots))))))
  (fluid-let ((*current-provenance* 'definitional))
   (let* ((source (safe-load-pathname))   ; #f when not in a load context (also at the REPL)
         (sd (%make-structure-def name slots axiom-names source)))
    (table-set! *structure-table* name sd)
    ;; Walk slots in declaration order: each slot's position is its accessor
    ;; index, regardless of whether it's a carrier, op, or constant.
    (let loop ((rest slots) (k 1))
      (unless (null? rest)
        (let ((slot-name (caar rest)))
          (register-constant! slot-name 'accessor)
          (register-operator! slot-name 'accessor '(s))
          ;; ONE NAME, ONE SLOT: install the (NAME s) -> (NTH k s) reduction only
          ;; if this name denotes slot k everywhere.  A second index makes it
          ;; ambiguous and the reduction is withdrawn -- see the comment above
          ;; register-accessor-index!.
          (if (register-accessor-index! slot-name k name)
              (install-accessor-macete! slot-name k))
          (loop (cdr rest) (+ k 1)))))
    ;; IS-NAME definitional axiom (shape + the named characteristic laws)
    (let ((is-name (symbol-append 'IS- name))
          (axiom   (build-is-axiom name slots axiom-names
                                   (if (default-object? laws) '() laws)
                                   (if (default-object? ivar0) 's ivar0))))
      (add-axiom! *library* is-name axiom)
      ;; the ONE table (operators.scm): every structure predicate is a unary
      ;; predicate, and def-structure is the only thing that makes one.
      (register-operator! is-name 'predicate '(s))
      ;; ... and it gets its ENGLISH here too.  This used to say "the noun is
      ;; declared with `notation!' beside the structure, since only a human knows
      ;; it" -- and the result was that 104 of 113 predicates had no reading at
      ;; all, so the proof reader said `is-metric-space(a)' where a human says
      ;; "a is a metric space".  The DEFAULT is derivable from the name; only the
      ;; wording of a proper noun is not (`euclidean ring' wants a capital E).
      ;; So: derive, record that it was derived, and let a human's `notation!'
      ;; override it.  english-derived-nouns names the ones still wearing the
      ;; machine's wording.
      (declare-structure-noun! is-name name))
    ;; the MORPHISMS of this species, read off the same slot list (see
    ;; build-hom-axiom).  Objects without morphisms are not a category.
    (if (not (structure-own-hom? name))
        (begin
          (install-hom-axiom! name slots)
          ;; ... and their HOM-SET, HOM-NAME(a, b), when there is one carrier
          (install-hom-set! name)))
    ;; Associated class: NAME itself is the proper class
    ;;   { s | IS-NAME(s) }.  Letting NAME (and not just IS-NAME) name
    ;;   the class makes bounded quantification natural:
    ;;     forall([s in NAME], ...)
    ;;   rather than the unbounded form
    ;;     forall([s], IS-NAME(s) implies ...).
    (let ((is-name           (symbol-append 'IS- name))
          (class-axiom-name  (symbol-append name '-class)))
      (add-axiom! *library* class-axiom-name
        `(FORALL s (IFF (IN s ,name) (,is-name s))))
      (record-declared-structure! name is-name sd #f))
    (isx-set--declared! name)
    name)))

;;; THE GENERATED SETHOOD THEOREMS (W1I, 2026-11-06).  Every declared structure X,
;;; shape or same-shape refinement, gets the PROVEN theorem
;;;     is-X-is-set :  forall s. IS-X(s) => s in SET
;;; (a projection of the last conjunct build-is-axiom writes; for a refinement, the
;;; parent's theorem).  The proof needs the tactics, which load after this file:
;;; a declaration made before structure-library/is-set-laws.scm is queued here and
;;; proved there (the catch-up), and that file installs `*isx-set-hook*', after
;;; which a declaration proves its theorem at once.  So is-X-is-set exists as soon
;;; as X does, for every structure declared after the catch-up, and before the
;;; first proof file for those declared earlier.
(define *isx-set-pending* '())
(define *isx-set-hook* #f)
(define (isx-set--declared! name)
  (if *isx-set-hook*
      (after-command! (lambda () (*isx-set-hook* name)))
      (set! *isx-set-pending* (append *isx-set-pending* (list name)))))

;;; -----------------------------------------------------------------------
;;; declare-structure — user-facing syntax (no quoting required)
;;;
;;; (declare-structure NAME
;;;   (carrier C)                    ; one carrier
;;;   (carriers C1 C2 ...)           ; shorthand for (carrier C1) (carrier C2) ...
;;;   (op OPNAME DOMAIN RANGE)       ; OPNAME(s) ∈ FUN(DOMAIN, RANGE)
;;;   (constant CNAME SET)           ; element of SET (uses 2-arg spec internally)
;;;   (property PRED ACC ...))       ; characteristic law PRED applied to ACCs
;;;
;;; DOMAIN is a class expression: a carrier/op accessor name, or a compound
;;; like (CARTESIAN A A) for a binary operation.  No auto-tupling: every VNB
;;; function is unary on its domain; write the Cartesian product explicitly.
;;;
;;; --- Curried/tupled apply convention ---
;;; An op declared as `(op MUL (CARTESIAN A A) A)` is typed as the unary
;;; function `(MUL s) ∈ FUN(CARTESIAN(CARR(s), CARR(s)), CARR(s))` — its single
;;; argument is an element of CARTESIAN(A,A).  But the string-syntax form
;;;     mul(s)(a, b)
;;; parses into the curried S-expression
;;;     ((MUL s) a b)
;;; — a 3-element apply, not the unary apply ((MUL s) (LIST a b)).
;;; The two forms are reconciled by the `apply-tupling-N` axioms
;;; (theorem-library/axioms.scm):
;;;     (f a_1 ... a_n)  =  (f (LIST a_1 ... a_n))
;;; See those axioms' comment for the full story; see the manual
;;; (ch-defs.tex §def-structure, ch-expressions.tex §Function application,
;;; ch-proofs.tex §curried two-argument application) for the user-facing
;;; account.
;;;
;;; A (property PRED ACC ...) clause names a characteristic law from
;;; operation-properties.scm (is-associative, is-commutative, is-identity,
;;; has-inverses, is-distributive, is-metric) and the accessors it
;;; constrains; build-is-axiom folds (PRED (ACC s) ...) into the IS-NAME
;;; definition.  So IS-NAME means "is an X", not just "is X-shaped" --- and
;;; a richer structure (e.g. ABELIAN-GROUP = GROUP + is-commutative) is a
;;; genuine sub-predicate of its parent.  Equational law axioms may still be
;;; added by separate add-axiom! calls; with the laws now in IS-NAME
;;; those are redundant restatements, kept only for direct use by name.

(define-syntax declare-structure
  (syntax-rules ()
    ((_ name clause ...)
     (def-structure-from-clauses 'name (list 'clause ...)))))

;;; -----------------------------------------------------------------------
;;; def-substructure -- a SAME-SHAPE refinement.
;;;
;;;   (declare-structure EUCLIDEAN-RING
;;;     (same-shape-as INTEGRAL-DOMAIN)
;;;     (law (FORSOME deg ...)))            ; extra conditions, free variable `s'
;;;
;;; COMMUTATIVE-RING, INTEGRAL-DOMAIN, EUCLIDEAN-RING and PID are rings with
;;; MORE LAWS and the SAME SHAPE -- the same six slots.  They cannot be ordinary
;;; def-structures, and the reason is not bookkeeping:
;;;
;;;   def-structure's IS-NAME asserts the SHAPE (the tuple and its slot types)
;;;   plus the named laws.  A shape clause here would be a disaster.  A
;;;   shape-only IS-COMMUTATIVE-RING is EQUIVALENT to IS-RING -- same six slots
;;;   -- and would force every ring commutative; INTEGRAL-DOMAIN's ONE /= ZERO
;;;   would outright contradict the zero ring.
;;;
;;; So a refinement must not ADD a shape clause: it must INHERIT the shape by
;;; naming its parent, which is what the hand-written IFFs did:
;;;
;;;   IS-EUCLIDEAN-RING(s)  <=>  IS-INTEGRAL-DOMAIN(s) and <the new laws>
;;;
;;; That literal IS-PARENT conjunct is load-bearing twice over: it carries the
;;; shape, and it is why `euclidean-ring-is-integral-domain' is provable modulo 0
;;; by a single mac-h (subtype-laws.scm) -- the parent is right there on the RHS.
;;; Generated here, it holds by construction.
;;;
;;; What this funnel buys is the four things each of those files had to remember
;;; BY HAND, and did not always: the `definitional' provenance (a mere unfold
;;; must carry no debt), the NAME-class axiom, register-definitional-structure!
;;; (the parent chain the proof reader collapses subtype citations with), and
;;; register-operator! (the operator table -- which those five predicates were
;;; invisible to, being reachable by no def-* at all).
;;;
;;; It declares NO slots: the accessors are the parent's.  Declaring one is an
;;; error -- a different shape is a different structure, related by def-functor,
;;; not by this.
;;; A law may be written in the SURFACE SYNTAX, as a string -- and should be.
;;; The S-expression form of a real law is a paren thicket nobody can read or
;;; check by eye:
;;;
;;;   (law "forsome([deg in fun(carr(s), nn)], forall([a in carr(s), b in carr(s)],
;;;         not(b = zero(s)) implies forsome([q in carr(s), r in carr(s)],
;;;         a = add(s)(mul(s)(q, b), r) and (r = zero(s) or succ(deg(r)) <= deg(b)))))")
;;;
;;; parses and expands to exactly the S-expression it replaces (the typed-binder
;;; sugar `[a in carr(s), b in carr(s)]' expands the same way make-wff expands it).
(define (structure--law->formula l) (surface->expression "declare-structure" 'law l))

(define (def-substructure name parent laws0 #!optional ivar0)
  (let* ((laws      (map structure--law->formula laws0))
         (ivar      (if (default-object? ivar0) 's ivar0))
         (is-name   (symbol-append 'IS- name))
         (is-parent (symbol-append 'IS- parent))
         (shape     (or (declared-structure-shape parent 'class)
                        (error (string-append "declare-structure " (symbol->string name) ": (same-shape-as "
                                              (write-to-string parent) ") does not name a declared structure"))))
         (def-name  (symbol-append 'is- name '-def))
         ;; IS-NAME(s) <=> IS-PARENT(s) and <laws>.  The parent FIRST and
         ;; LITERAL: subtype-laws.scm unfolds this and reads it straight off.
         (rhs       (conjuncts->and (cons `(,is-parent ,ivar) laws))))
    (begin                      ; before anything is written (2026-12-15)
      (begin
        (refuse-bound-name! name) (refuse-bound-name! is-name)
        (structure--check! name (cons def-name `(FORALL ,ivar (IFF (,is-name ,ivar) ,rhs))) ivar '())
        (if (and (not (structure-own-hom? name)) (structure-own-hom? parent)
                 (not (constant-symbol? (structure-hom-name parent))))
            (error (string-append "declare-structure " (symbol->string name) ": its parent `" (symbol->string parent)
                                  "' was declared with (own-hom) and has no arrows, so none can be made for this one.  Put the"
                                  " clause (own-hom) in this declaration too, or declare the parent's arrows first (declare-hom!).")))
        (if (and (not (structure-own-hom? name)) (find-shape-structure parent))
            (structure--check-hom! name '() (lambda () (build-refinement-hom-axiom name parent))))))
    (fluid-let ((*current-provenance* 'definitional))
      (add-axiom! *library* def-name
        `(FORALL ,ivar (IFF (,is-name ,ivar) ,rhs)))
      ;; the associated proper class, exactly as def-structure installs one
      (add-axiom! *library* (symbol-append name '-class)
        `(FORALL ,ivar (IFF (IN ,ivar ,name) (,is-name ,ivar)))))
    (record-declared-structure! name is-name shape parent)
    (register-definitional-structure! name parent)
    (register-operator! is-name 'predicate (list ivar))
    (declare-structure-noun! is-name name)   ; "s is a commutative ring"
    ;; a hom of X's is a hom of PARENTs between X's -- same shape, same maps
    (if (not (structure-own-hom? name))
        (begin
          (install-refinement-hom-axiom! name parent)
          (install-hom-set! name)))          ; HOM-NAME(a, b), see install-hom-set!
    (isx-set--declared! name)                ; is-NAME-is-set, from the parent's (W1I)
    name))

;;; A (property NAME accessor ...) clause names a characteristic law from
;;; operation-properties.scm and the accessors it constrains; collected into
;;; the axiom-names list and folded into IS-NAME by build-is-axiom.
(define (def-structure-from-clauses name clauses)
  ;; A (same-shape-as PARENT) clause makes this a REFINEMENT, not a shape: it
  ;; inherits the parent's slots and accessors and adds laws.  See
  ;; def-substructure above for why it must not emit a shape clause of its own.
  (for-each (lambda (c) (if (and (pair? c) (eq? (car c) 'law)) (structure--law->formula (cadr c))))
            clauses)                                   ; a law that does not parse, before any write
  ;; Keep the clauses as written: they, not the expansion, are what the
  ;; browser and describe-structure show (see *structure-decl-table*).
  (record-structure-declaration! name clauses)
  ;; The variable a (law ...) clause uses to name the instance is named EXPLICITLY
  ;; by an (instance-var VAR) clause, and REQUIRED whenever the declaration carries
  ;; any (law ...) clause: a law's bare `s' (or whatever) is a free variable captured
  ;; by the FORALL of the IS-NAME axiom, and a reader should not have to infer which
  ;; variable that is.  VAR is threaded through as the actual binder (build-is-axiom /
  ;; def-substructure), so a group's laws may read over `g' if declared so.  A
  ;; law-free declaration needs no instance variable and defaults to `s' internally.
  (let* ((iv-clause (find-first (lambda (c) (and (pair? c) (eq? (car c) 'instance-var)))
                                clauses))
         (has-law   (find-first (lambda (c) (and (pair? c) (eq? (car c) 'law))) clauses))
         (ivar      (if iv-clause (cadr iv-clause) 's))
         (own-hom   (and (member '(own-hom) clauses) #t))
         (clauses   (filter (lambda (c) (not (and (pair? c) (memq (car c) '(instance-var own-hom)))))
                            clauses)))
    (table-set! *structure-own-hom* name own-hom)
    (when (and has-law (not iv-clause))
      (error (string-append
              "declare-structure " (symbol->string name)
              ": a (law ...) clause uses a free variable for the structure instance,"
              " so the declaration must name it with an (instance-var VAR) clause"
              " (conventionally (instance-var s)).")))
    (unless (symbol? ivar)
      (error (string-append "declare-structure " (symbol->string name)
                            ": (instance-var VAR) needs a symbol") ivar))
    (let ((sh (find-first (lambda (c) (and (pair? c) (eq? (car c) 'same-shape-as)))
                          clauses)))
      (if sh
          (let ((strays (filter (lambda (c)
                                  (and (pair? c)
                                       (memq (car c) '(carrier carriers op constant substructure
                                                       family family-fun relation))))
                                clauses)))
            (if (pair? strays)
                (error (string-append
                        "declare-structure " (symbol->string name)
                        ": (same-shape-as ...) inherits the parent's shape, so it "
                        "cannot declare slots.  A different shape is a different "
                        "structure -- relate it with def-functor.")
                       strays))
            ;; A (property ...) clause names a law folded in by build-is-axiom, which a
            ;; refinement never reaches: def-substructure takes only the (law ...) clauses,
            ;; so the property was DROPPED, silently (BA-1 F1, 2026-11-09: commutativity of
            ;; COMMUTATIVE-BANACH-ALGEBRA never reached its IFF).  Refused since 2026-11-11
            ;; (the user's decision): state it as a (law ...).
            (let ((props (filter (lambda (c) (and (pair? c) (eq? (car c) 'property))) clauses)))
              (if (pair? props)
                  (error (string-append
                          "declare-structure " (symbol->string name)
                          ": a (same-shape-as ...) refinement takes (law ...) clauses only; "
                          "a (property ...) clause would be dropped.  State it as a (law ...).")
                         props)))
            (def-substructure name (cadr sh)
              (map cadr (filter (lambda (c) (and (pair? c) (eq? (car c) 'law))) clauses))
              ivar))
          (def-structure-from-shape-clauses name clauses ivar)))))

(define (def-structure-from-shape-clauses name clauses #!optional ivar0)
  ;; Build the slot list in declaration order.  A (carriers C1 C2 ...) clause
  ;; contributes one carrier slot per name, in left-to-right order.  Op and
  ;; constant clauses each contribute one slot.  Property clauses contribute
  ;; to the props list, not slots.
  (let loop ((rest clauses) (slots '()) (props '()) (laws '()))
    (if (null? rest)
        (def-structure name (reverse slots) (reverse props) (reverse laws)
                       (if (default-object? ivar0) 's ivar0))
        (let* ((clause (car rest))
               (kind   (car clause)))
          (cond
            ;; (carrier C) declares one carrier; (carriers C1 C2 ...) is shorthand
            ;; for (carrier C1) (carrier C2) ... (the user, 2026-11-04, notes-69).
            ((memq kind '(carrier carriers))
             (if (and (eq? kind 'carrier) (not (= (length clause) 2)))
                 (error "declare-structure: (carrier C) takes exactly one name; use (carriers C1 C2 ...) for several" clause))
             (loop (cdr rest)
                   (append (map (lambda (c) (list c 'carrier))
                                (reverse (cdr clause)))
                           slots)
                   props laws))
            ((eq? kind 'op)
             (loop (cdr rest)
                   (cons (list (cadr clause) 'op (caddr clause) (cadddr clause))
                         slots)
                   props laws))
            ((eq? kind 'constant)
             (loop (cdr rest)
                   (cons (list (cadr clause) 'constant (caddr clause)) slots)
                   props laws))
            ;; (family F C) -- F(s) is a set of subsets of the carrier C(s):
            ;; a sigma-algebra, a topology.  (family-fun M F R) -- M(s) is a
            ;; function on the family F(s) into R: a measure.  Two slot KINDS,
            ;; not spellings: the typing they give IS-X is the one the old
            ;; (constant F (POWER (POWER C))) / (op M F R) spellings gave, and
            ;; the hom generator has one rule for each (build-hom-axiom).
            ((eq? kind 'family)
             (loop (cdr rest)
                   (cons (list (cadr clause) 'family (caddr clause)) slots)
                   props laws))
            ((eq? kind 'family-fun)
             (loop (cdr rest)
                   (cons (list (cadr clause) 'family-fun (caddr clause) (cadddr clause))
                         slots)
                   props laws))
            ;; (relation R C) -- R(s) is a set of pairs of points of the carrier
            ;; C(s) (batch 40, 2026-09-28): a relation ON the carrier, not a
            ;; second carrier.  IS-X types it R(s) in POWER(CARTESIAN(C s, C s));
            ;; the hom rule (build-hom-axiom) is "related points go to related
            ;; points" under the ONE map of C.
            ;; (relation R C1 ... Cn) -- an n-ary relation, R(s) a set of
            ;; n-tuples (2026-12-06, gap G1).  ONE carrier name is the binary
            ;; relation on it, and so is (relation R C C): both store the slot
            ;; (R relation C), so the binary case has one spelling and its
            ;; generated text is the batch 40 text.
            ((eq? kind 'relation)
             (loop (cdr rest)
                   (cons (cons* (cadr clause) 'relation
                                (structure--relation-clause-carriers name clause))
                         slots)
                   props laws))
            ;; (substructure NAME TYPE) -- the slot holds a whole structure
            ;; (e.g. a vector space's base FIELD), typed by IS-TYPE rather than
            ;; the bare (IN _ SET) of a carrier.  Op signatures reach into it
            ;; with foreign accessors, e.g. (op SMUL (CARTESIAN (CARR K) V) V) --
            ;; expand-accessors leaves A intact and rewrites K to (K s), giving
            ;; (CARR (K s)) = the carrier of the base field.
            ((eq? kind 'substructure)
             (loop (cdr rest)
                   (cons (list (cadr clause) 'substructure (caddr clause)) slots)
                   props laws))
            ;; (derived NAME BASE-CARRIER DEFINING-EXPR) -- a carrier carved out
            ;; of BASE-CARRIER, e.g. FIELD's
            ;;   (derived NON-ZERO CARR (DIFFERENCE CARR (SINGLETON ZERO)))
            ;; It gets a tuple slot, IS-X pins its value, and a HOMOMORPHISM does
            ;; not give it a map of its own: it rides the base carrier's map.
            ((eq? kind 'derived)
             (loop (cdr rest)
                   (cons (list (cadr clause) 'derived (caddr clause) (cadddr clause))
                         slots)
                   props laws))
            ((eq? kind 'property)
             (loop (cdr rest) slots (cons (cdr clause) props) laws))
            ;; (law FORMULA) -- a raw conjunct of IS-NAME, in the surface syntax:
            ;; the laws no named operation-property expresses (MODULE's action
            ;; axioms).  Free variable `s', like every other clause.
            ((eq? kind 'law)
             (loop (cdr rest) slots props (cons (cadr clause) laws)))
            (else
             (error "declare-structure: unknown clause kind" kind)))))))

;;; -----------------------------------------------------------------------
;;; def-functoid
;;;
;;; (def-functoid name (param ...) body)
;;;
;;; Installs a macete that rewrites (name arg ...) to body[args/params].
;;; The params list may be a single symbol or a list of symbols.
;;; def-functoid is a definitional device: it installs a named rewrite rule
;;; at the proof-checker level.  There is no formal quantifier over functoids.
;;;
;;; Example:
;;;   (def-functoid GroupCarrier (G) (CARRIER G))
;;;   => installs macete that rewrites (groupcarrier x) to (carrier x)

;; Catalog registry: name -> (list params body source-file).  *constant-registry*
;; records only the KIND tag, so functoids are otherwise invisible to the
;; reference docs (unlike def-constant/def-predicate, which land in
;; DEFINITIONS.md).  This lets (write-functoids-md) list them with their
;; unfolding bodies.  def-functor functoids are recorded here too, but the
;; catalog writer filters them out via lookup-view-as (they have their own
;; STRUCTURE-INDEX section).

(define (def-functoid name params body)
  ;; A functoid is a DEFINITION: its unfold macete rewrites the defined symbol
  ;; to its body and so carries no logical debt.  Stamp it `definitional' (as
  ;; def-predicate does), otherwise its provenance defaults to `asserted' and a
  ;; mere unfold (e.g. `mac COMPOSE') shows up as an outstanding asserted leaf
  ;; in the proof-debt ledger -- a phantom debt.
  ;; An EMPTY parameter list is refused (2026-09-18).  '() is not a pair, so the
  ;; line below used to read it as ONE parameter named (), and the unfold macete's
  ;; left-hand side became (NAME ()), which matches nothing: the constant was left
  ;; uninterpreted with a clean load (RR-BOUNDED-MS, found by rake batch 5).  A
  ;; defined object with no parameters is a `def-constant'.
  (if (null? params)
      (error "def-functoid: empty parameter list -- use def-constant for" name))
  (set! body (surface->expression "def-functoid" name body))
  (fluid-let ((*current-provenance* 'definitional))
    (let* ((pvars (if (pair? params) params (list params)))
           (wrapped (fold-right (lambda (p b) (list 'FORALL p b)) body pvars)))
      ;; KREPAIR (2026-12-15): no binder of the body may be named like a constant, and the
      ;; symbols free in the body outside the parameters are constants from now on.
      ;; A parameter named like a constant is refused when the body applies it: there the head
      ;; is the constant.  (In argument position it is an ordinary parameter: GAUSS-PHI's sigma.)
      (let* ((p (find-first (lambda (p) (and (constant-symbol? p) (applied-free? p body))) pvars))
             (b (if p (bound-constant-message p wrapped)
                    (bound-name-fault (fold-right (lambda (p b) (if (constant-symbol? p) b (list 'FORALL p b))) body pvars)
                                      (list name)))))
        (if b (error (string-append "def-functoid: `" (symbol->string name) "' is refused.  " b))))
      (refuse-bound-name! name)
      (let ((old (hash-table-ref/default *functoid-registry* name #f)))
        (if (not (and old (equal? (car old) pvars) (equal? (cadr old) body)))    ; a reloaded file
            (check-definition! "def-functoid" (list name)
              (list (cons name (fold-right (lambda (p b) (list 'FORALL p b))
                                           (list '== (cons name pvars) body) pvars)))
              '() #f)))
      (note-installed-free-symbols! name wrapped)
      (note-installed-binders! name wrapped)      ; parameters and bound names (2026-12-15)
      (note-mentioned-symbols! name wrapped)
      (install-macete! name
        (make-elementary-macete pvars '() (cons name pvars) body name))
      (register-provenance! name *current-provenance*)
      (register-constant! name 'functoid)
      (register-operator! name 'functoid pvars)     ; the ONE table (operators.scm)
      (table-set! *functoid-registry* name
        (list pvars body (safe-load-pathname)))
      name)))

;;; -----------------------------------------------------------------------
;;; def-predicate
;;;
;;; (def-predicate pred-name params body)
;;;
;;;   pred-name : symbol        -- the predicate being defined, e.g. 'IS-CAUCHY-SEQ
;;;   params    : (p1 p2 ...)   -- argument variable symbols
;;;   body      : S-expression  -- defining formula in terms of p1, p2, ...
;;;
;;; Installs one characterising axiom named pred-name:
;;;   forall p1 p2 ... . pred-name(p1,p2,...) <=> body
;;;
;;; Example:
;;;   (def-predicate 'IS-CAUCHY-SEQ '(PTS f) '(AND ... ))

(define (def-predicate pred-name params body)
  (set! body (surface->expression "def-predicate" pred-name body))
  (fluid-let ((*current-provenance* 'definitional))
   (let* ((app     `(,pred-name ,@params))
         (iff     `(IFF ,app ,body))
         (formula (fold-right (lambda (p f) `(FORALL ,p ,f)) iff params)))
    (refuse-bound-name! pred-name)                   ; before anything is written (2026-12-15)
    (check-definition! "def-predicate" (list pred-name) (list (cons pred-name formula)) '() #f)
    (register-operator! pred-name 'predicate params)   ; the ONE table (operators.scm)
    (library--add-definition! *library* pred-name
      (list (cons pred-name formula)) 'checked))))     ; not asked again: the name is registered now

;;; -----------------------------------------------------------------------
;;; specialize-structure
;;;
;;; (specialize-structure 'HARP 'RING 'harp-is-ring)
;;;
;;; Given a proved theorem `is-thm-name` of the form (IS-RING HARP), scans
;;; *theorem-table* for every theorem of the shape
;;;
;;;   (FORALL s (IMPLIES (IS-RING s) P[s]))
;;;
;;; and installs P[HARP] as a new theorem named <original-name>-harp.
;;;
;;; Soundness: the inference is forall-elim + modus-ponens on the certified
;;; IS-RING(HARP) witness.  No new axioms are introduced.

(define (generic-for-struct? formula is-pred)
  ;; Returns (cons bound-var P[var]) if formula matches
  ;;   (FORALL s (IMPLIES (IS-PRED s) P[s])), else #f.
  (and (pair? formula)
       (eq? (car formula) 'FORALL)
       (let* ((s    (quantifier-var formula))
              (body (quantifier-body formula)))
         (and (pair? body)
              (eq? (car body) 'IMPLIES)
              (let ((ante (binary-left body)))
                (and (pair? ante)
                     (= (length ante) 2)
                     (eq? (car ante) is-pred)
                     (eq? (cadr ante) s)
                     (cons s (binary-right body))))))))

;;; -----------------------------------------------------------------------
;;; def-functor -- declare one structure as a view of another
;;;
;;; (def-functor NAME
;;;   SOURCE-STRUCT  (src-comp-1 src-comp-2 ... src-comp-n)
;;;   TARGET-STRUCT  (tgt-slot-1 tgt-slot-2 ... tgt-slot-n))
;;;
;;; A view-as is a FORGETFUL FUNCTOR, in exactly two cases: it forgets SHAPE
;;; (the source list is a sub-list of the source's slots -- some slots drop)
;;; and/or forgets PROPERTIES (the target's IS-X folds fewer laws than the
;;; source's).  The source list is written in the TARGET's coordinate order,
;;; which is all "reshuffle" / "re-carrier" amount to -- not extra functor
;;; kinds.  Non-forgetful functors (quotient, completion) are constructions,
;;; not views; they are plain def-functoids.
;;;
;;; Example:
;;;   (def-functor RING-ADDITIVE-AG
;;;     RING          (CARR ADD NEG ZERO)
;;;     ABELIAN-GROUP (CARR MUL INV E))
;;;
;;; Reads as: given a RING r, build the ABELIAN-GROUP-shaped object whose A
;;; slot is r's A, MUL slot is r's ADD, INV slot is r's NEG, E slot is r's
;;; ZERO.  The TARGET component list must equal the target structure's slot
;;; order (the same order in which the target was declared); the form
;;; checks this.
;;;
;;; Installs three things:
;;;   1. A functoid (NAME r) whose defining equation is
;;;        (NAME r) = (LIST (src-comp-1 r) ... (src-comp-n r))
;;;   2. The typing OBLIGATION (D8, 2026-11-15, the user's decision "Prove views"):
;;;        forall r. IS-SOURCE(r) => IS-TARGET((NAME r))
;;;      named  <name>-is-<target>  (e.g. ring-additive-ag-is-abelian-group).
;;;      It is NOT installed here.  Until 2026-11-15 it was installed as a
;;;      `definitional' axiom, unproved, and one of them was FALSE
;;;      (field-multiplicative-group-is-group, DEFSTAMP F1: 0 = 1 modulo 0).  It is
;;;      now POSTED (*view-obligations*) and PROVEN: by the generic driver
;;;      dk-view-typing! (driver-kit.scm) -- in the catch-up file
;;;      theorem-library/view-typing-laws.scm for a view declared before it, at the
;;;      next flush point (view-typing-flush!) for a view declared after it -- or,
;;;      when MODE is 'deferred, by a proof in a theorem-library file that names it.
;;;      The theorem is installed only when proven; the end-of-load gate
;;;      report-view-obligations! (FATAL in a strict load) lists every obligation
;;;      that is not a proven theorem of exactly that statement, and every view whose
;;;      typing proof rests on a companion of the same view (a circle).
;;;      A source component may be an accessor (the usual case) or a TERM in the
;;;      variable r (FIELD-MULTIPLICATIVE-GROUP's restricted multiplication):
;;;      view-as-comp-at reads either at an argument.
;;;   3. Auto-specializations: for every theorem of the form
;;;        forall s. IS-TARGET(s) => P[s]
;;;      currently in *theorem-table*, install
;;;        forall r. IS-SOURCE(r) => P[s := (NAME r)]
;;;      with target-slot accessors reduced to source components (so
;;;      `(MUL (NAME r))` becomes `(ADD r)`, etc.).  Named
;;;        <original-thm>-<lowered-view-name>
;;;
;;; The view declaration is recorded in *view-as-table* so the catalog /
;;; Emacs browser can index it.

(define-record-type <view-as>
  (%make-view-as name source-struct source-comps target-struct target-comps source-file)
  view-as?
  (name           view-as-name)
  (source-struct  view-as-source-struct)
  (source-comps   view-as-source-comps)
  (target-struct  view-as-target-struct)
  (target-comps   view-as-target-comps)
  (source-file    view-as-source-file))   ; pathname (or #f) of the def-functor call site

(define *view-as-table* (make-equal-hash-table))

(define (lookup-view-as name)
  (hash-table-ref/default *view-as-table* name #f))

(define (structure-slot-names sd)
  (map car (structure-def-slots sd)))

;;; A view's source component at the argument D: (C D) for an accessor C, else the
;;; TERM C with its variable r replaced by D (D8, 2026-11-15).
(define (view-as-comp-at c d)
  (if (symbol? c) (list c d) (subst-free 'r d c)))

;;; Declaration order of the views (a view's index is its position here).
(define *view-as-order* '())
(define (view-as-index name)
  (let loop ((l *view-as-order*) (k 0))
    (cond ((null? l) #f) ((eq? (car l) name) k) (#t (loop (cdr l) (+ k 1))))))

;;; companion name -> the view that minted it (read by the view-obligation gate's
;;; circle test: a typing proof may not rest on a companion of its own view).
(define *view-companion-view* (make-equal-hash-table))

;;; Replace `(tgt-slot (view-name r-sym))` with `(src-comp r-sym)` throughout
;;; expr, using slot->comp alist.  It goes from a term to its parts, so two arguments that stand side by
;;; side are not taken for a term, and it does not go under a binder that binds r-sym again (2026-12-17).
(define (view-as-reduce-accessors expr view-name slot->comp r-sym)
  (cond
    ((and (pair? expr)
          (= (length expr) 2)
          (pair? (cadr expr))
          (= (length (cadr expr)) 2)
          (eq? (car  (cadr expr)) view-name)
          (eq? (cadr (cadr expr)) r-sym)
          (assq (car expr) slot->comp))
     (view-as-comp-at (cdr (assq (car expr) slot->comp)) r-sym))
    ((and (pair? expr) (memq (car expr) '(FORALL FORSOME IOTA COMP SEP BIG-UNION VNB-LAMBDA)) (pair? (cdr expr)) (formula-mentions? r-sym (cadr expr)))
     expr)
    ((and (pair? expr) (list? expr))
     (map (lambda (e) (view-as-reduce-accessors e view-name slot->comp r-sym)) expr))
    (else expr)))

(declare-binder-walker! 'view-as-reduce-accessors '(FORALL FORSOME IOTA COMP SEP BIG-UNION VNB-LAMBDA))

;;; A variable for a companion of FORMULA: no symbol of the formula, free or bound, and no constant.
(define (view-as-new-variable formula)
  (let loop ((k 1))
    (let ((v (string->symbol (string-append "r" (number->string k) "_"))))
      (if (or (constant-symbol? v) (formula-mentions? v formula)) (loop (+ k 1)) v))))

;;; Specialize every theorem  (FORALL s (IMPLIES (IS-TARGET s) P[s]))
;;; via the view, installing  (FORALL r (IMPLIES (IS-SOURCE r) P[(NAME r)]))
;;; with accessor reduction.  Called once at def-functor time; can be re-run
;;; manually after adding new TARGET theorems via (view-as-auto-specialize! 'NAME).
;;;
;;; The optional second argument restricts the walk to ONE theorem, and exists
;;; because the unrestricted re-run is not a cheap thing to reach for: moving a
;;; single fact off the axiom shelf and proving it late in the load put it past
;;; the specializer, and re-running MODULE-VECTOR-AG to recover its one companion
;;; installed 67 -- every abelian-group theorem proved since views.scm loaded.
;;; They are sound (definitional transports of proved facts, no debt), but 67
;;; new names to deliver 1 is a side effect, not a decision.  Name the theorem
;;; and get exactly its companion.  Errors on an unknown name rather than
;;; quietly specializing nothing.
;;; companion name -> the TARGET-structure theorem it was specialized from.
;;; Read by debt-of (proof-debt.scm): a companion's bill is its source's bill.
(define *view-specialized-source* (make-equal-hash-table))
(define (view-specialized-source name)
  (hash-table-ref/default *view-specialized-source* name #f))

;;; NO COMPANION BEFORE THE TYPING (2026-12-16).  P(NAME r) follows from a theorem  IS-TGT(s) => P(s)
;;; only through  IS-SRC(r) => IS-TGT(NAME r).  Until that typing is a theorem (view--discharged?) a
;;; companion would be an axiom that no bill names, so the request WAITS here: view -> list of
;;; (THEOREM . N), newest first, N the number of views declared when it was made.
;;; `view-typing-installed!' serves the list, and hands each new companion to the views numbered N
;;; and later, which would have found it at their declaration.  The reversed form (-rev) of a companion is not
;;; handed on: its statement stands under the name of the companion itself.
(define *view-waiting* (make-equal-hash-table))

(define (view--wait! view-name only-name from)           ; FROM: the first view it is to be handed to, or #f : all later ones
  (let* ((is-tgt (symbol-append 'IS- (view-as-target-struct (lookup-view-as view-name))))
         (n      (or from (length *view-as-order*)))
         (old    (hash-table-ref/default *view-waiting* view-name '()))
         (new    (filter (lambda (t) (and (generic-for-struct? (hash-table-ref/default *theorem-table* t #f) is-tgt)
                                          (not (assq t old))))
                         (if only-name (list only-name) (hash-table-keys *theorem-table*)))))
    (table-set! *view-waiting* view-name (append (map (lambda (t) (cons t n)) new) old))
    (display ";; def-functor ") (display view-name) (display ": ") (display (length new))
    (display " theorems wait for the typing  ") (display (view-typing-name view-name)) (newline)
    0))

(define (view--serve-waiting! v)
  (let ((entries (reverse (hash-table-ref/default *view-waiting* v '()))))
    ;; the list stays: a file that is loaded again (a fallback) proves the typing again, and the
    ;; companions that were retracted with it are made again; one that is installed is left alone
    (for-each (lambda (e)
                (if (hash-table-ref/default *theorem-table* (car e) #f)
                    (begin (view-as-auto-specialize! v (car e))
                           (for-each (lambda (c) (view--transport! c (cdr e))) (reverse *view-as-last-minted*)))))
              entries)))

(define (view--transport! thm k)          ; THM onto the views numbered K and later, and on from there
  (let ((f (hash-table-ref/default *theorem-table* thm #f)))
    (let loop ((ws (if (< k (length *view-as-order*)) (list-tail *view-as-order* k) '())) (j k))
      (if (pair? ws)
          (begin
            (if (and f (generic-for-struct? f (symbol-append 'IS- (view-as-target-struct (lookup-view-as (car ws))))))
                (begin (view-as-auto-specialize! (car ws) thm (+ j 1))
                       (for-each (lambda (c) (view--transport! c (+ j 1))) (reverse *view-as-last-minted*))))
            (loop (cdr ws) (+ j 1)))))))

(define *view-as-last-minted* '())     ; companions minted by the latest call, newest first
(define (view-as-auto-specialize! view-name #!optional only-name from)
  (if (not (lookup-view-as view-name))
      (error "view-as-auto-specialize!: unknown view" view-name))
  (set! *view-as-last-minted* '())
  (if (view--discharged? view-name)
      (if (default-object? only-name) (view--specialize! view-name) (view--specialize! view-name only-name))
      (view--wait! view-name (if (default-object? only-name) #f only-name) (if (default-object? from) #f from))))

(define (view--specialize! view-name #!optional only-name)
  (fluid-let ((*current-provenance* 'definitional))
   (let* ((v          (or (lookup-view-as view-name)
                         (error "view-as-auto-specialize!: unknown view"
                                view-name)))
         (is-src     (symbol-append 'IS- (view-as-source-struct v)))
         (is-tgt     (symbol-append 'IS- (view-as-target-struct v)))
         (slot->comp (map cons
                          (view-as-target-comps v)
                          (view-as-source-comps v)))
         (suffix     (string->symbol
                      (string-append "-"
                       (string-downcase (symbol->string view-name)))))
         (count      (begin (set! *view-as-last-minted* '()) 0))
         (all        (if (default-object? only-name)
                         (hash-table->alist *theorem-table*)
                         (let ((f (hash-table-ref/default *theorem-table*
                                                          only-name #f)))
                           (if f
                               (list (cons only-name f))
                               (error "view-as-auto-specialize!: unknown theorem"
                                      only-name))))))
    (for-each
      (lambda (entry)
        (let* ((thm-name (car entry))
               (formula  (cdr entry))
               (match    (generic-for-struct? formula is-tgt)))
          (when match
            ;; Made with a variable that occurs nowhere in the theorem, and only then renamed to r by
            ;; the ordinary substitution (2026-12-17).  Made with r itself, a theorem that binds its main
            ;; variable again and r below it gave a false companion (agent W).
            (let* ((s         (car match))
                   (p-body    (cdr match))
                   (r-sym     (view-as-new-variable formula))
                   (p-sub     (subst-free s `(,view-name ,r-sym) p-body))
                   (p-reduced (view-as-reduce-accessors
                                p-sub view-name slot->comp r-sym))
                   (made
                    `(FORALL ,r-sym
                       (IMPLIES (,is-src ,r-sym) ,p-reduced)))
                   (new-formula
                    `(FORALL r
                       (IMPLIES (,is-src r) ,(subst-free r-sym 'r p-reduced))))
                   (new-name (symbol-append thm-name suffix)))
              (unless (hash-table-ref/default *theorem-table* new-name #f)
                ;; made by substitution, and checked like any statement (2026-12-16)
                (let ((why (or (and (not (alpha-equiv? made new-formula)) "its variable cannot be named r")
                               (statement-fault new-formula '())
                               (and (any (lambda (v) (not (constant-symbol? v))) (free-vars new-formula)) "it has a free variable"))))
                  (if why (error (string-append "view `" (write-to-string view-name) "': no companion of `"
                                                (write-to-string thm-name) "'.  ")
                                 why)))
                (license-mark! new-name 'definitional new-formula)     ; the view's typing is a theorem
                (add-axiom! *library* new-name new-formula)
                ;; Record where this companion came from.  It is stamped
                ;; `definitional' (the fluid-let above) because the TRANSPORT is
                ;; definitional -- but the transported CONTENT is only as trusted
                ;; as thm-name.  Without this table, citing an asserted structure
                ;; law through its view companion would report zero debt; see
                ;; debt-of in proof-debt.scm.
                (table-set! *view-specialized-source* new-name thm-name)
                (table-set! *view-companion-view* new-name view-name)
                (set! *view-as-last-minted* (cons new-name *view-as-last-minted*))
                (set! count (+ count 1)))))))
      all)
    (display ";; def-functor ") (display view-name) (display ": ")
    (display count) (display " ")
    (display (view-as-target-struct v))
    (display " theorems specialized")
    (if (default-object? only-name)
        (display ".")
        (begin (display " (restricted to ") (display only-name) (display ").")))
    (newline)
    count)))

;;; Walk up the definitional-structure parent chain to find the underlying
;;; shape structure-def (one declared with slot clauses).  Refinements
;;; (COMMUTATIVE-RING, EUCLIDEAN-RING, …) declare no slots of their own, so a
;;; view-as FROM a refinement uses its ancestor's slots.
(define (find-shape-structure name)
  (or (declared-structure-shape name 'class)              ; the rest is for names that are no structure
      (lookup-structure name)
      (let ((dsd (lookup-definitional-structure name)))
        (and dsd (find-shape-structure
                  (definitional-structure-parent dsd))))))

(define (def-functor name source-struct source-comps target-struct target-comps #!optional mode0)
  (define mode (if (default-object? mode0) 'generic mode0))
  (fluid-let ((*current-provenance* 'definitional))
  (unless (memq mode '(generic deferred))
    (error "def-functor: MODE is 'generic or 'deferred" name mode))
  ;; Validation — source/target may be shape OR definitional structures;
  ;; in the latter case we walk up to the ancestor shape for the slot list.
  (let ((src-def (declared-structure-shape source-struct 'class))
        (tgt-def (declared-structure-shape target-struct 'class)))
    (unless src-def
      (error "def-functor: unknown source structure" source-struct))
    (unless tgt-def
      (error "def-functor: unknown target structure" target-struct))
    (unless (= (length source-comps) (length target-comps))
      (error "def-functor: source/target component lists differ in length"
             source-comps target-comps))
    ;; Target components must equal the target's slot order exactly --
    ;; the form is self-documenting *and* self-checking.
    (let ((tgt-slots (structure-slot-names tgt-def)))
      (unless (equal? target-comps tgt-slots)
        (error "def-functor: target components must equal target slot order"
               'got: target-comps 'expected: tgt-slots)))
    ;; Source components must all be valid accessors of source-struct, or terms in r.
    (let ((src-slots (structure-slot-names src-def)))
      (for-each (lambda (c)
                  (unless (or (member c src-slots) (pair? c))
                    (error "def-functor: not a source accessor" c
                           'source-struct: source-struct
                           'source-slots: src-slots)))
                source-comps)))
  ;; A view given again (a file loaded again) is the same view: what was proved of it was proved of
  ;; these structures and components (2026-12-16).
  (let ((old (lookup-view-as name)))
    (if (and old (not (and (eq? (view-as-source-struct old) source-struct) (eq? (view-as-target-struct old) target-struct)
                           (equal? (view-as-source-comps old) source-comps) (equal? (view-as-target-comps old) target-comps))))
        (definition-fault! "def-functor" name "is already a view, of other structures or components; choose a new name")))
  ;; Record the view.
  (table-set! *view-as-table* name
    (%make-view-as name source-struct source-comps target-struct target-comps
                   (safe-load-pathname)))
  (if (not (memq name *view-as-order*))
      (set! *view-as-order* (append *view-as-order* (list name))))
  ;; Functoid: (NAME r) = (LIST (c1 r) ... (cn r)).
  (def-functoid name '(r)
    `(LIST ,@(map (lambda (c) (view-as-comp-at c 'r)) source-comps)))
  ;; The typing OBLIGATION, posted, not installed (D8): see the header above.
  (table-set! *view-obligations* name
    (list (view-typing-name name) (view-typing-statement name) mode))
  ;; Auto-specialize target theorems.
  (view-as-auto-specialize! name)
  ;; A generic obligation is QUEUED; a theorem-library file proves the queue
  ;; (view-typing-flush!) before the first citer: the catch-up file
  ;; view-typing-laws.scm, and the FLUSH POINTS after the later vocabularies
  ;; (D8b: proven in a theorem-library file, the typing is installed from its
  ;; certificate by a certified build instead of re-proven at every load).
  (if (eq? mode 'generic)
      (set! *view-typing-pending* (append *view-typing-pending* (list name))))
  name))

;;; --- THE VIEW TYPING OBLIGATIONS (D8, 2026-11-15) ---------------------------
;;; view -> (typing-name statement mode).  MODE generic: proven by dk-view-typing!
;;; (the catch-up, or the hook); deferred: proven by a named proof in a file.
(define *view-obligations* (make-equal-hash-table))
(define *view-typing-pending* '())     ; generic views declared and not yet proven, in order
(define *view-typing-prover* #f)      ; set by view-typing-laws.scm: proves one view, never raises

;;; THE FLUSH (D8b, 2026-11-15).  Prove every queued generic obligation, in
;;; declaration order (a composite is proven after the view it composes through).
;;; Called once by the catch-up file (view-typing-laws.scm) and at the head of the
;;; theorem-library file that follows each later vocabulary declaring a generic view
;;; (ba-subtype-laws after ba-vocab, sip-a after sip-vocab, sip-b after
;;; sip-complex-vocab, l2-hilbert after cnvs-vocab).  Until 2026-11-15 (D8) the later
;;; views were proven AT the declaration, inside a structure-library file: those
;;; proofs have no certificate store, so every certified build re-ran them.  A view
;;; left queued at the end of the load is an outstanding obligation for the gate.
(define (view-typing-flush!)
  (if (not *view-typing-prover*)
      (error "view-typing-flush!: called before theorem-library/view-typing-laws (the driver is not installed)"))
  (let ((pending *view-typing-pending*))
    (set! *view-typing-pending* '())
    (for-each *view-typing-prover* pending)
    pending))
(define *view-typing-failures* '())   ; ((view why) ...): generic proofs that failed (view-typing-laws.scm)

(define (view-typing-name v)
  (let ((vd (lookup-view-as v)))
    (and vd (symbol-append v '-is- (view-as-target-struct vd)))))
(define (view-typing-statement v)
  (let ((vd (lookup-view-as v)))
    (and vd `(FORALL r (IMPLIES (,(symbol-append 'IS- (view-as-source-struct vd)) r)
                                (,(symbol-append 'IS- (view-as-target-struct vd)) (,v r)))))))
(define (view-obligation v)
  (let ((st (view-typing-statement v))) (and st (make-wff st))))
(define (view-obligation-mode v)
  (let ((ob (hash-table-ref/default *view-obligations* v #f))) (and ob (caddr ob))))

;;; THE REPLAY.  The old def-functor installed the typing axiom at the declaration,
;;; so every view W declared LATER whose target is V's SOURCE transported it (and
;;; then the views after W transported that companion in turn).  A typing that is
;;; proven later than its view's declaration is installed after those W, so it is
;;; handed to each of them here, in declaration order, restricted to the one
;;; theorem: the same companions, under the same names, as before.  Called by
;;; dk-view-typing! and by every deferred proof after its qed.
(define (view-typing-installed! v)
  (let ((thm (view-typing-name v)) (k (view-as-index v)))
    (if (not (hash-table-ref/default *theorem-table* thm #f))
        (error "view-typing-installed!: the typing theorem is not installed" thm))
    (if (not (view--discharged? v))
        (error "view-typing-installed!: the typing is not a proved theorem with the statement of the obligation" thm))
    (view--serve-waiting! v)                  ; what waited for this typing (2026-12-16)
    (view--transport! thm (+ k 1))
    thm))

;;; An obligation is DISCHARGED when a theorem of the typing name is installed,
;;; PROVEN (a proof ran, or a valid certificate installed it), and states exactly
;;; the obligation up to bound-variable renaming -- the category rule.
(define (view--discharged? v)
  (let* ((ob (hash-table-ref/default *view-obligations* v #f))
         (f  (and ob (hash-table-ref/default *theorem-table* (car ob) #f))))
    (and f (memq (provenance-of (car ob)) '(proven certified))
         (alpha-equiv? f (cadr ob)) #t)))

(define (view-obligations-audit)
  (filter (lambda (v) (not (view--discharged? v)))
          (filter (lambda (v) (hash-table-ref/default *view-obligations* v #f)) *view-as-order*)))

;;; THE CIRCLE TEST.  A companion of view W is a transport THROUGH W's typing, so a
;;; proof of a typing that rests -- through any chain of citations -- on a
;;; companion of W depends on W's typing.  The views' dependency graph so read must
;;; be acyclic; a view on a cycle is reported.  Citations: *proof-all-citations*
;;; (proof-debt.scm, every name a proof cited, definitional ones included), a
;;; companion standing for its source.
(define (view--typing-deps v)
  (let ((seen (make-strong-eqv-hash-table)) (deps '()))
    (let walk ((n (view-typing-name v)))
      (if (not (hash-table-ref/default seen n #f))
          (begin
            (hash-table-set! seen n #t)
            (let ((w (hash-table-ref/default *view-companion-view* n #f)))
              (if (and w (not (memq w deps))) (set! deps (cons w deps))))
            (let ((src (hash-table-ref/default *view-specialized-source* n #f)))
              (if src (walk src)))
            (for-each walk (proof-all-citations-of n)))))
    deps))
(define (view-typing-circles)
  (let ((g (map (lambda (v) (cons v (view--typing-deps v)))
                (filter view--discharged? *view-as-order*))))
    (filter (lambda (v)
              (let ((seen '()))
                (let reach ((x v) (first #t))
                  (cond ((and (not first) (eq? x v)) #t)
                        ((memq x seen) #f)
                        (#t (set! seen (cons x seen))
                            (any (lambda (y) (reach y #f))
                                 (let ((e (assq x g))) (if e (cdr e) '()))))))))
            (map car g))))

(define (report-view-obligations! #!optional fatal?)
  (let ((owed (view-obligations-audit))
        (circ (view-typing-circles))
        (n    (length *view-as-order*))
        (fatal (and (not (default-object? fatal?)) fatal?)))
    (if (and (null? owed) (null? circ))
        (begin (display ";; view obligations: none outstanding (") (display n)
               (display " views, every typing proven)\n"))
        (begin
          (for-each (lambda (v)
                      (display ";; view obligation OUTSTANDING: ") (display (view-typing-name v))
                      (display "  -- (view-obligation '") (display v) (display ") for the goal\n"))
                    owed)
          (for-each (lambda (v)
                      (display ";; view typing CIRCULAR: ") (display (view-typing-name v))
                      (display " rests on a companion of a view that depends on it\n"))
                    circ)
          (if fatal
              (error "view-obligations-audit: unproven or circular view typings"
                     (append owed circ)))))
    (append owed circ)))

;;; -----------------------------------------------------------------------
;;; Definitional structures
;;;
;;; A *definitional structure* (a REFINEMENT) is one whose IS-X declares no
;;; shape of its own but is an IFF against its parent:
;;;
;;;   (FORALL s (IFF (IS-X s) (AND (IS-PARENT s) <extra laws>)))
;;;
;;; It is written with a `(same-shape-as PARENT)` clause and its laws:
;;;
;;;   (declare-structure INTEGRAL-DOMAIN
;;;     (same-shape-as COMMUTATIVE-RING)
;;;     (law "not(one(s) = zero(s))")
;;;     ...)
;;;
;;; and def-structure-from-clauses routes it to `def-substructure`, which
;;; GENERATES that IFF (parent conjunct first and literal), the class axiom,
;;; the `definitional' provenance, the operator-table entry and this
;;; registration.  Nobody hand-writes the axiom any more.  COMMUTATIVE-RING,
;;; INTEGRAL-DOMAIN, EUCLIDEAN-RING, PID, VECTOR-SPACE are refinements; FIELD
;;; and NORMED-FIELD are NOT -- they declare their own slots (MUL-INV, FNRM) and
;;; so are shape structures with laws.
;;;
;;; `register-definitional-structure!` records the parent chain: the navigation
;;; index (structure-index in interactive.scm) reads it, and so does the proof
;;; reader, which collapses a run of subtype-subsumption citations with it.
;;; `(current-load-pathname)` captures the source.

(define-record-type <definitional-structure>
  (%make-definitional-structure name parent source-file)
  definitional-structure?
  (name         definitional-structure-name)
  (parent       definitional-structure-parent)     ; e.g. 'RING for COMMUTATIVE-RING
  (source-file  definitional-structure-source-file))

(define *definitional-structure-table* (make-equal-hash-table))

(define (lookup-definitional-structure name)
  (hash-table-ref/default *definitional-structure-table* name #f))

(define (register-definitional-structure! name parent)
  (table-set! *definitional-structure-table* name
    (%make-definitional-structure name parent (safe-load-pathname)))
  name)

(define (specialize-structure instance-name struct-name is-thm-name)
  (let* ((is-pred    (symbol-append 'IS- struct-name))
         (is-formula (lookup-theorem is-thm-name)))
    (unless (and (pair? is-formula)
                 (= (length is-formula) 2)
                 (eq? (car is-formula) is-pred)
                 (eq? (cadr is-formula) instance-name))
      (error "specialize-structure: theorem does not prove (IS-STRUCT instance)"
             is-thm-name is-formula))
    (let* ((suffix (string->symbol
                    (string-append "-"
                     (string-downcase (symbol->string instance-name)))))
           (count  0)
           (new    (filter-map                      ; (name . statement), before anything is installed
                     (lambda (entry)
                       (let ((match (generic-for-struct? (cdr entry) is-pred)))
                         (and match (cons (symbol-append (car entry) suffix)
                                          (subst-free (car match) instance-name (cdr match))))))
                     (hash-table->alist *theorem-table*))))
      ;; a theorem is never replaced (2026-12-17): the same statement stays as it is, another one is refused
      (for-each (lambda (p)
                  (let ((old (hash-table-ref/default *theorem-table* (car p) #f)))
                    (if (and old (not (alpha-equiv? old (cdr p))))
                        (error "specialize-structure: another statement already has this name; nothing was installed" (car p)))))
                new)
      (for-each (lambda (p)
                  (if (not (hash-table-ref/default *theorem-table* (car p) #f))
                      (begin (install-theorem! (car p) (cdr p)) (set! count (+ count 1)))))
                new)
      (display (number->string count))
      (display " theorems specialized for ")
      (display instance-name)
      (newline)
      count)))

;;; -----------------------------------------------------------------------
;;; ACCESSOR-TYPE AUDIT -- "is this accessor a slot of THAT structure?"
;;;
;;; The companion to the one-name-one-slot rule (register-accessor-index!).  That
;;; rule keeps a single accessor NAME from denoting two different slots.  This
;;; audit catches the other half: an accessor applied to a structure that has no
;;; such slot -- (OPR ag) where ag is an ABELIAN-GROUP whose operation is OPR.
;;;
;;; Such a formula is WELL-FORMED and therefore silent: the head registry is
;;; scope-blind and happily reads MUL as the ring accessor.  The formula just
;;; means something else.  That is the whole disease of this codebase, so it gets
;;; a checker rather than a convention.
;;;
;;; Method, deliberately simple and conservative:
;;;   -- collect every guard (IS-X v) anywhere in the formula, giving v : X
;;;      (a variable with two guards is allowed to satisfy either);
;;;   -- for every application (ACC v) whose head is a registered accessor and
;;;      whose argument is a guarded variable, require ACC to be a slot of the
;;;      SHAPE of X (refinements share their parent's shape).
;;; Unguarded variables and non-variable arguments ((MUL (SCAL m))) are skipped:
;;; the audit reports only what it is sure of, so a hit is a real hit.
(define (structure-accessor-names name)
  (let ((sd (find-shape-structure name)))
    (and sd (structure-slot-names sd))))

(define (isx-predicate->structure p)
  (declared-structure-of-predicate p))

;;; ((ACC var STRUCT) ...) for every accessor application in E whose argument is
;;; a variable guarded by a structure predicate that has no such slot.
(define (formula-accessor-type-errors e0)
  (let ((e     (if (wff? e0) (wff-formula e0) e0))
        (types '())      ; (var . struct), from the guards
        (hits  '()))
    ;; pass 1 -- the guards
    (let collect ((x e))
      (when (pair? x)
        (let ((h (car x)))
          (if (and (symbol? h) (= (length x) 2) (symbol? (cadr x))
                   (isx-predicate->structure h))
              (set! types (cons (cons (cadr x) (isx-predicate->structure h)) types))))
        (for-each collect (cdr x))
        (if (pair? (car x)) (collect (car x)))))
    ;; pass 2 -- the accessor applications
    (let walk ((x e))
      (when (pair? x)
        (let ((h (car x)))
          (when (and (symbol? h) (= (length x) 2) (symbol? (cadr x))
                     (eq? (constant-head? h) 'accessor))
            (let ((guards (filter (lambda (p) (eq? (car p) (cadr x))) types)))
              (when (and (pair? guards)
                         ;; a hit only if NO guard on this variable admits the slot
                         (not (find-first (lambda (p)
                                            (let ((slots (structure-accessor-names (cdr p))))
                                              (and slots (memq h slots))))
                                          guards)))
                (set! hits (cons (list h (cadr x) (cdar guards)) hits))))))
        (for-each walk (cdr x))
        (if (pair? (car x)) (walk (car x)))))
    (reverse hits)))

;;; Sweep the whole installed library.  Empty => every accessor application whose
;;; argument is a guarded variable names a slot that structure actually has.
(define (accessor-type-audit)
  (let ((bad '()))
    (for-each
      (lambda (name)
        (let* ((f    (lookup-theorem name))
               (hits (and f (formula-accessor-type-errors f))))
          (if (pair? hits) (set! bad (cons (cons name hits) bad)))))
      (hash-table-keys *theorem-table*))
    (sort bad (lambda (a b) (string<? (symbol->string (car a))
                                      (symbol->string (car b)))))))

;;; -----------------------------------------------------------------------
;;; HOMOMORPHISMS, generated from the slot list.
;;;
;;; A structure species is a class of objects; a CATEGORY needs morphisms too.
;;; VNB had none: `def-functor' maps objects to objects, so calling it a functor
;;; was a promise the code did not keep.  A homomorphism, though, is completely
;;; determined by the slots -- so it is generated, once, for every species,
;;; present and future, exactly as build-is-axiom folds the slots into IS-X.
;;;
;;;   IS-HOM-X(a, b, f1, ..., fk)   -- k = the number of CARRIERS (many-sorted:
;;;                                     one map per carrier, so a Malcev-style
;;;                                     two-sorted structure just works)
;;;
;;; is defined to hold exactly when
;;;   IS-X(a), IS-X(b)                                   -- morphisms are between objects
;;;   fi in FUN(Ci(a), Ci(b))                            -- one map per carrier
;;;   S(a) = S(b)                for each SUBSTRUCTURE slot S
;;;   fi(c(a)) = c(b)            for each CONSTANT slot c landing in carrier i
;;;   fj(OP(a)(x...)) = OP(b)(f(x)...)   for each OP slot, argument by argument
;;;   forall u in F(b). fi^-1(u) in F(a)            for each FAMILY slot F over carrier i
;;;   forall u in F(b). M(b)(u) = M(a)(fi^-1(u))    for each FAMILY-FUN slot M on F
;;;   forall x1, x2 in Ci(a). (x1, x2) in R(a) => (fi x1, fi x2) in R(b)
;;;                                                 for each RELATION slot R on carrier i
;;;   forall x1 in C1(a) ... xn in Cn(a).
;;;     (x1, ..., xn) in R(a) => (f1 x1, ..., fn xn) in R(b)
;;;                                                 for each N-ARY RELATION slot
;;;                                                 (relation R C1 ... Cn)
;;;
;;; (the last two since batch 39, 2026-09-28: a sigma-algebra or a topology is
;;; pulled back, a measure transported; they were constant slots before and
;;; generated F(a) = F(b), the wrong arrows -- docs/categories-per-structure-2026-09-28.md.
;;; When a family slot is present the hom variables are s and t, not a and b.
;;; The RELATION kind since batch 40, 2026-09-28: SETOID's REL was a second
;;; carrier, so a setoid arrow was a PAIR of unrelated maps; now it is one map
;;; of points sending related points to related points.)
;;;
;;; Two conventions, both deliberate:
;;;
;;; SUBSTRUCTURE slots are required EQUAL (module homs are maps between modules
;;; OVER THE SAME RING -- standard practice; the general (ring hom, additive map)
;;; pair is a different category, and we are not building it).
;;;
;;; A sort that is NOT a carrier of this structure -- a norm's RR, the scalars
;;; (CARR SCAL) -- is mapped by the IDENTITY.  So a norm slot generates
;;; NRM(b)(f x) = NRM(a)(x): the algebraic default for a normed structure is the
;;; ISOMETRY.  (Metric spaces will want to OVERRIDE this: their interesting
;;; category is the continuous one, not the isometric one.  The override is not
;;; built yet; when it is, it belongs beside the declaration, like `notation!'.)

(define (structure-hom-name name) (symbol-append 'IS-HOM- name))

;;; The sorts of an op's domain: (CARTESIAN d1 d2) -> (d1 d2), nested to the
;;; left as the library writes it; a bare sort -> a one-argument op.
(define (hom--domain-sorts dom)
  (if (and (pair? dom) (eq? (car dom) 'CARTESIAN))
      (append-map hom--domain-sorts (cdr dom))
      (list dom)))

;;; The map that carries a value of SORT from `a' to `b'.
;;;   -- an independent carrier: its own fi;
;;;   -- a DERIVED carrier (FIELD's NON-ZERO = CARR \ {ZERO}): the map of the
;;;      carrier it was carved from, so MUL-INV's law reads
;;;        f(mul-inv(a)(x)) = mul-inv(b)(f(x))   for x in non-zero(a)
;;;      with ONE map, not a second, unrelated one;
;;;   -- anything else (a norm's RR, the scalars (CARR SCAL)): the identity.
(define (hom--map-for sort carriers fvars #!optional derived-base)
  (let ((base (if (default-object? derived-base) '() derived-base)))
    (let loop ((s sort))
      (let inner ((cs carriers) (fs fvars))
        (cond ((null? cs)
               (let ((d (assq s base)))          ; derived -> follow to its base
                 (and d (loop (cdr d)))))
              ((eq? s (car cs)) (car fs))
              (else (inner (cdr cs) (cdr fs))))))))

(define (hom--apply mapf x) (if mapf (list mapf x) x))

(define (build-hom-axiom name slots)
  (let* ((fam?     (any (lambda (s) (memq (cadr s) '(family family-fun))) slots))
         ;; `s' and `t' when a FAMILY slot is present, as TOP-SPACE's hand-written
         ;; hom always had them: the preimage clause names PREIMAGE, whose body is
         ;; (SEP a (PTS s) ...), and a hom variable spelled `a' would meet that
         ;; binder at every unfold.  Otherwise `a' and `b', as before.
         (avar     (if fam? 's 'a))
         (bvar     (if fam? 't 'b))
         (accs     (map car slots))
         ;; INDEPENDENT carriers only: a derived one is not a sort of its own.
         (carriers (map car (filter (lambda (s) (eq? (cadr s) 'carrier)) slots)))
         ;; derived carrier -> the carrier it is carved from
         (dbase    (map (lambda (s) (cons (car s) (caddr s)))
                        (filter (lambda (s) (eq? (cadr s) 'derived)) slots)))
         (k        (length carriers))
         ;; f, or f1 f2 ... when many-sorted.  Trailing digits, not underscores:
         ;; these are binders of the DEFINITION, not of a proof.
         (fvars    (if (= k 1)
                       '(f)
                       (map (lambda (i)
                              (symbol-append 'f (string->symbol (number->string i))))
                            (iota k 1))))
         (is-name  (symbol-append 'IS- name))
         (at       (lambda (e v) (expand-accessors e accs v))))
    (define (carrier-conjuncts)
      (map (lambda (c f) `(IN ,f (FUN (,c ,avar) (,c ,bvar))))
           carriers fvars))
    ;; The preimage of U under the map of carrier C, cut down to C(a).  Over PTS
    ;; it is the tree's PREIMAGE(s, f, U) (metric-open-sets.scm), the form
    ;; TOP-SPACE's continuity was always stated in; over any other carrier the
    ;; SEP that PREIMAGE abbreviates, with a binder nothing else uses.
    (define (hom--preimage c u)
      (let ((mapf (hom--map-for c carriers fvars dbase)))
        (or mapf (error "build-hom-axiom: a family over a non-carrier" c name))
        (if (eq? c 'PTS)
            `(PREIMAGE ,avar ,mapf ,u)
            `(SEP prmx_ (,c ,avar) (IN (,mapf prmx_) ,u)))))
    (define (slot-conjunct slot)
      (let ((nm (car slot)) (kind (cadr slot)))
        (case kind
          ((carrier) #f)                          ; handled above
          ;; A derived carrier is PINNED by IS-X (non-zero(a) = carr(a) \ {zero a}),
          ;; and rides its base carrier's map -- so it owes the hom nothing.
          ((derived) #f)
          ;; morphisms are between structures over the SAME base
          ((substructure) `(= (,nm ,avar) (,nm ,bvar)))
          ;; A FAMILY OF SUBSETS of carrier C (a sigma-algebra, a topology) is
          ;; pulled BACK, not preserved: the preimage of a member of F(b) is a
          ;; member of F(a).  Measurable maps; continuous maps.
          ((family)
           `(FORALL u (IMPLIES (IN u (,nm ,bvar))
                        (IN ,(hom--preimage (caddr slot) 'u) (,nm ,avar)))))
          ;; A FUNCTION ON A FAMILY (a measure) is TRANSPORTED along preimages:
          ;; M(b)(u) = M(a)(f^-1 u) for u in F(b).  Measure-preserving maps.
          ((family-fun)
           (let* ((fam  (or (assq (caddr slot) slots)
                            (error "build-hom-axiom: family-fun over an unknown family"
                                   slot)))
                  (rmap (hom--map-for (cadddr slot) carriers fvars dbase)))
             `(FORALL u (IMPLIES (IN u (,(caddr slot) ,bvar))
                          (= ((,nm ,bvar) u)
                             ,(hom--apply rmap
                                (list (list nm avar) (hom--preimage (caddr fam) 'u))))))))
          ;; A RELATION on carrier C is PRESERVED by C's map: related points go
          ;; to related points.  Pairs are (LIST x y), as is-equivalence spells
          ;; them; the binders are the op clause's.  An N-ARY relation
          ;; (2026-12-06, gap G1) is the same clause over n binders, the i-th
          ;; ranging over Ci(a) and mapped by Ci's map:
          ;;   forall x1_ in C1(a) ... xn_ in Cn(a).
          ;;     (x1_, ..., xn_) in R(a) => (f1 x1_, ..., fn xn_) in R(b)
          ;; For the binary slot (R relation C) this is the batch 40 text.
          ((relation)
           (let* ((cs   (structure--relation-carriers slot))
                  (maps (map (lambda (c)
                               (or (hom--map-for c carriers fvars dbase)
                                   (error "build-hom-axiom: a relation over a non-carrier" c name)))
                             cs))
                  (xs   (map (lambda (i)
                               (symbol-append 'x (string->symbol (number->string i)) '_))
                             (iota (length cs) 1)))
                  (body `(IMPLIES (IN (LIST ,@xs) (,nm ,avar))
                                  (IN (LIST ,@(map list maps xs)) (,nm ,bvar)))))
             (let loop ((vs (reverse xs)) (ss (reverse cs)) (acc body))
               (if (null? vs)
                   acc
                   (loop (cdr vs) (cdr ss)
                         `(FORALL ,(car vs)
                            (IMPLIES (IN ,(car vs) (,(car ss) ,avar)) ,acc)))))))
          ((constant)
           (let ((mapf (hom--map-for (caddr slot) carriers fvars dbase)))
             `(= ,(hom--apply mapf `(,nm ,avar)) (,nm ,bvar))))
          ((op)
           (let* ((sorts (hom--domain-sorts (caddr slot)))
                  (rng   (cadddr slot))
                  (xs    (map (lambda (i)
                                (symbol-append 'x (string->symbol (number->string i)) '_))
                              (iota (length sorts) 1)))
                  (rmap  (hom--map-for rng carriers fvars dbase))
                  (lhs   (hom--apply rmap (cons `(,nm ,avar) xs)))
                  (rhs   (cons `(,nm ,bvar)
                               (map (lambda (s x)
                                      (hom--apply (hom--map-for s carriers fvars dbase) x))
                                    sorts xs)))
                  (body  `(= ,lhs ,rhs)))
             ;; bind each argument in ITS OWN sort, taken in `a'
             (let loop ((vs (reverse xs)) (ss (reverse sorts)) (acc body))
               (if (null? vs)
                   acc
                   (loop (cdr vs) (cdr ss)
                         `(FORALL ,(car vs)
                            (IMPLIES (IN ,(car vs) ,(at (car ss) avar)) ,acc)))))))
          (else (error "build-hom-axiom: unknown slot kind" kind slot)))))
    (let* ((body (conjuncts->and
                   (append (list `(,is-name ,avar) `(,is-name ,bvar))
                           (carrier-conjuncts)
                           (filter (lambda (x) x) (map slot-conjunct slots)))))
           (hom  (structure-hom-name name))
           (args (append (list avar bvar) fvars)))
      (values hom args
              `(FORALL ,avar (FORALL ,bvar
                 ,(let loop ((fs fvars))
                    (if (null? fs)
                        `(IFF (,hom ,@args) ,body)
                        `(FORALL ,(car fs) ,(loop (cdr fs)))))))))))

;;; Install IS-HOM-NAME for a SHAPE structure.
;;; The English of a hom predicate.  IS-HOM-RING(a, b, f) reads "f is a
;;; homomorphism from a to b" -- derivable, because that is what the GENERATED hom
;;; means (preservation of the slots).  A species that OVERRIDES its morphisms
;;; means something else by them, and says so with `notation!' beside the
;;; declare-hom! (METRIC-SPACE: "f is continuous from a to b").  Only the
;;; single-map case gets a default; a many-sorted hom carries several maps and no
;;; one sentence fits.
(define (declare-hom-english! hom args)
  (let ((entry (operator-ref hom)))
    (when (and entry (= (length args) 3)
               (not (operator-english entry)) (not (operator-noun entry)))
      (notation! hom 'kind 'predicate 'arity 3
                 'english "$3 is a homomorphism from $1 to $2"))))

(define (install-hom-axiom! name slots)
  (call-with-values (lambda () (build-hom-axiom name slots))
    (lambda (hom args axiom)
      (fluid-let ((*current-provenance* 'definitional))
        (add-axiom! *library* (symbol-append hom '-def) axiom))
      (register-operator! hom 'predicate args)
      (declare-hom-english! hom args)
      hom)))

;;; --- the HOM-SET of a species (batch 33, 2026-09-25) ------------------------
;;;
;;; For a structure NAME with ONE independent carrier C, the functoid
;;;
;;;   HOM-NAME(a, b)  :=  SEP homf_ (FUN (C a) (C b)) (IS-HOM-NAME a b homf_)
;;;
;;; "the NAME morphisms from a to b": the hom-set of the category whose objects
;;; are the models of NAME and whose arrows are IS-HOM-NAME.  The SEP names the
;;; hom PREDICATE, never its body, so it is installed ONCE, right after the
;;; declaration installs IS-HOM-NAME (def-structure: the generated hom;
;;; def-substructure: the refinement form), and a later `declare-hom!' -- which
;;; REPLACES the predicate's definition (TOP-SPACE, METRIZABLE-TOP-SPACE,
;;; RINGOID) -- is seen through it with nothing reinstalled.  A structure with
;;; TWO carriers gets the set of PAIRS of maps (below); three or more get
;;; nothing yet (no SEP over triples).  (SETOID, the case that branch was
;;; written for, has ONE carrier since batch 40: its REL is a RELATION slot.)
;;; What the unfold cannot give -- a def-functoid unfolds only in a GOAL -- is
;;; the membership theorem hom-NAME-member-iff (f in HOM-NAME(a, b) iff f in
;;; FUN(C a, C b) and IS-HOM-NAME(a, b, f)); it is PROVEN, with the identity,
;;; composition and sethood laws, by the generic drivers of
;;; theorem-library/hom-laws.scm (sp/qed do not exist this early).
;;; The binder `homf_' is used by nothing else in the tree.  The English is a
;;; TEMPLATE string (the glossary and the copilot show only templates), built
;;; from the noun DERIVED from the name: a human's `notation!' of the noun
;;; ("Euclidean ring") comes after the declaration and is not seen here.
(define (structure-hom-set-name name) (symbol-append 'HOM- name))

(define (install-hom-set! name)
  (let* ((sd (find-shape-structure name))
         (cs (and sd (map car (filter (lambda (s) (eq? (cadr s) 'carrier))
                                      (structure-def-slots sd))))))
    (cond
      ((and cs (= (length cs) 1))
        (let ((hs (structure-hom-set-name name))
              (c  (car cs)))
          (def-functoid hs '(a b)
            `(SEP homf_ (FUN (,c a) (,c b)) (,(structure-hom-name name) a b homf_)))
          (notation! hs 'kind 'functoid 'arity 2
                     'english (string-append "the " (structure--noun-of name)
                                             " morphisms from $1 to $2"))
          hs))
      ;; TWO carriers (batch 39, 2026-09-28, for SETOID's old PTS, REL; no
      ;; structure of the tree has two since batch 40): an arrow is a
      ;; PAIR of maps, so the hom-set is a set of pairs -- the SEP of the binary
      ;; CARTESIAN of the two FUN sets by the hom predicate on the components.
      ;; k >= 3 waits for the tuple machinery (no SEP over triples; CLAUDE.md,
      ;; open foundational items).
      ((and cs (= (length cs) 2))
        (let ((hs (structure-hom-set-name name))
              (c1 (car cs)) (c2 (cadr cs)))
          (def-functoid hs '(a b)
            `(SEP homp_ (CARTESIAN (FUN (,c1 a) (,c1 b)) (FUN (,c2 a) (,c2 b)))
                  (,(structure-hom-name name) a b (NTH 1 homp_) (NTH 2 homp_))))
          (notation! hs 'kind 'functoid 'arity 2
                     'english (string-append "the " (structure--noun-of name)
                                             " morphisms from $1 to $2"))
          hs))
      (else #f))))

;;; A REFINEMENT shares its parent's shape, so a hom of X's is a hom of PARENTs
;;; between X's: IS-HOM-X(a,b,f...) <=> IS-X(a) and IS-X(b) and IS-HOM-PARENT(...).
(define (install-refinement-hom-axiom! name parent)
  (and (find-shape-structure parent)
       (call-with-values (lambda () (build-refinement-hom-axiom name parent))
         (lambda (hom args axiom)
           (fluid-let ((*current-provenance* 'definitional))
             (add-axiom! *library* (symbol-append hom '-def) axiom))
           (register-operator! hom 'predicate args)
           (declare-hom-english! hom args)   ; "f is a homomorphism from a to b"
           hom))))

(define (build-refinement-hom-axiom name parent)         ; -> hom, args, axiom
  (let* ((sd (find-shape-structure parent)))
         (let* ((carriers (map car (filter (lambda (s) (eq? (cadr s) 'carrier))
                                           (structure-def-slots sd))))
                (fvars    (if (= (length carriers) 1)
                              '(f)
                              (map (lambda (i)
                                     (symbol-append 'f (string->symbol (number->string i))))
                                   (iota (length carriers) 1))))
                (hom      (structure-hom-name name))
                (phom     (structure-hom-name parent))
                (is-name  (symbol-append 'IS- name))
                (args     (append '(a b) fvars))
                (body     (conjuncts->and
                            (list `(,is-name a) `(,is-name b) `(,phom ,@args)))))
           (values hom args
               `(FORALL a (FORALL b
                  ,(let loop ((fs fvars))
                     (if (null? fs)
                         `(IFF (,hom ,@args) ,body)
                         `(FORALL ,(car fs) ,(loop (cdr fs)))))))))))

;;; -----------------------------------------------------------------------
;;; TWO THINGS THE ALIST CANNOT DO
;;;
;;; def-functor's data is an accessor CORRESPONDENCE: select the source's slots,
;;; rename them into the target's.  That covers the forgetful functors and
;;; nothing else, and two gaps show up the moment TOP-SPACE (topological spaces)
;;; is on the table.
;;;
;;; (1) THE MORPHISMS OF A SPECIES MAY NOT BE ITS HOMOMORPHISMS.  build-hom-axiom
;;;     generates preservation-of-slots, which is right for algebra and right for
;;;     METRIC-SPACE (whose morphisms ARE the isometries).  It is WRONG for a
;;;     topological space: a topology slot would generate OPENS(a) = OPENS(b),
;;;     forcing the topologies literally equal.  Continuity is a PREIMAGE
;;;     condition, not a preservation law.  So a species may DECLARE its morphism
;;;     notion and override the generated one -- `declare-hom!', beside the
;;;     structure, like `notation!'.
;;;
;;; (2) A FUNCTOR'S OBJECT MAP MAY BE A CONSTRUCTION, NOT A SELECTION.  The
;;;     metric topology tau_d is not a SLOT of a metric space; it is COMPUTED
;;;     from DIST.  No correspondence of accessors yields it.  So the object map
;;;     may be an arbitrary TERM -- `def-constructed-functor'.
;;;
;;; And a constructed functor cannot have its typing and functoriality for free,
;;; the way an alist does: "an isometry is continuous" is a theorem with content.
;;; So the constructor ASSERTS NOTHING.  It records two OBLIGATIONS, and
;;; `functor-obligation-audit' reports any still undischarged.  A functor you
;;; have not proved is a functor you do not have.

;;; --- (1) a species may declare its morphisms ------------------------------
(define *hom-overrides* (make-equal-hash-table))   ; structure -> #t

(define (hom-overridden? name)
  (hash-table-ref/default *hom-overrides* name #f))

;;; (declare-hom! 'TOP-SPACE '(a b f) "forall([u in opens(b)], preimage(f, u) in opens(a))")
;;; The BODY says what it means for f to be a morphism a -> b, over and above
;;; a and b being objects and f being typed: IS-X(a), IS-X(b) and the carrier
;;; typing of each map are supplied here, so the body states only what is
;;; characteristic.  Replaces the generated IS-HOM-X definition.
(define (declare-hom! name args body)
  (let* ((sd       (declared-structure-shape name 'class))
         (_        (or sd (error "declare-hom!: unknown structure" name)))
         (carriers (map car (filter (lambda (s) (eq? (cadr s) 'carrier))
                                    (structure-def-slots sd))))
         (avar     (car args))
         (bvar     (cadr args))
         (fvars    (cddr args))
         (is-name  (symbol-append 'IS- name))
         (hom      (structure-hom-name name))
         (body*    (structure--law->formula body))
         (conjs    (append (list `(,is-name ,avar) `(,is-name ,bvar))
                           (map (lambda (c f) `(IN ,f (FUN (,c ,avar) (,c ,bvar))))
                                carriers fvars)
                           (list body*))))
    (unless (= (length fvars) (length carriers))
      (error "declare-hom!: one map per carrier expected" name carriers fvars))
    (if (not (structure-own-hom? name))
        (error (string-append "declare-hom!: the structure `" (symbol->string name) "' has the arrows its declaration"
                              " generated, and a definition is not replaced.  Put the clause (own-hom) in its"
                              " declare-structure.")))
    (check-definition! "declare-hom!" (list hom)
      (list (cons (symbol-append hom '-def)
                  (fold-right (lambda (v b) (list 'FORALL v b))
                              `(IFF (,hom ,avar ,bvar ,@fvars) ,(conjuncts->and conjs))
                              (cons* avar bvar fvars))))
      '() #f)
    (structure--check-hom-set! name)
    (fluid-let ((*current-provenance* 'definitional))
      (add-axiom! *library* (symbol-append hom '-def)
        `(FORALL ,avar (FORALL ,bvar
           ,(let loop ((fs fvars))
              (if (null? fs)
                  `(IFF (,hom ,avar ,bvar ,@fvars) ,(conjuncts->and conjs))
                  `(FORALL ,(car fs) ,(loop (cdr fs)))))))))
    (register-operator! hom 'predicate (append (list avar bvar) fvars))
    ;; An OVERRIDDEN hom is not preservation-of-slots, so "homomorphism" may be the
    ;; wrong word for it -- but it is not a WRONG default, and a `notation!' beside
    ;; the declare-hom! says the right one (METRIC-SPACE / TOP-SPACE: "continuous").
    (declare-hom-english! hom (append (list avar bvar) fvars))
    (table-set! *hom-overrides* name #t)
    (install-hom-set! name)
    hom))

;;; --- (1b) a species may carry SEVERAL categories: declare-category! -------
;;;
;;; (batch 39, 2026-09-28; docs/categories-per-structure-2026-09-28.md, the
;;; user's notes-43: "a DEFAULT category corresponding to a structure ... but it
;;; would allow us to define alternatives to the default, like the Lipschitz
;;; category or the continuous category".)
;;;
;;; The DEFAULT category of X is the generated IS-HOM-X / HOM-X (or its
;;; declare-hom! replacement), and declare-category! never touches it.  It ADDS
;;; a category on the same objects:
;;;
;;;   (declare-category! 'LIPSCHITZ 'METRIC-SPACE '(a b f) BODY)
;;;
;;; installs, `definitional' as the generated hom is (it DEFINES fresh symbols):
;;;
;;;   is-CAT-arrow-def   IS-CAT-ARROW(a, b, f1 .. fk) iff IS-X(a) and IS-X(b)
;;;                      and fi in FUN(Ci a, Ci b) and BODY
;;;   HOM-CAT(a, b)      the SEP of FUN(C a, C b) by the arrow predicate (one
;;;                      carrier), or of CARTESIAN(FUN(C1..), FUN(C2..)) on the
;;;                      components (two carriers), as install-hom-set! does
;;;
;;; and REGISTERS the category in *categories* with its three OBLIGATIONS --
;;; hom-CAT-id, hom-CAT-compose, hom-CAT-in-set -- as statements, NOT theorems.
;;; That the arrows of a declared category contain the identities and compose is
;;; where the mathematics is (Lipschitz constants multiply; an eps-delta chase),
;;; so the generator must not stamp it: category-obligations-audit lists every
;;; obligation not yet a PROVEN theorem of exactly that statement, and
;;; (category-obligation NAME) hands it over as a goal for `sp'.  The
;;; membership theorem hom-CAT-member-iff has a generic proof (it is the SEP's
;;; membership) and is supplied as a statement too, by category-member-iff.
;;; The one-map-per-carrier rule is the default hom's; the arrow variables are
;;; the caller's (BODY names them).
(define *categories* (make-equal-hash-table))     ; CAT -> (X k obligations source-file)

(define (category-arrow-name cat) (symbol-append 'IS- cat '-ARROW))
(define (category-arrow-def-name cat) (symbol-append 'is- cat '-arrow-def))
(define (category-hom-set-name cat) (symbol-append 'HOM- cat))
(define (category-structure cat) (let ((r (hash-table-ref/default *categories* cat #f))) (and r (car r))))
(define (category-arity cat) (let ((r (hash-table-ref/default *categories* cat #f))) (and r (cadr r))))
(define (category-obligations cat)
  (let ((r (hash-table-ref/default *categories* cat #f))) (if r (caddr r) '())))
;;; The file whose load declared the category (#f at the REPL), for CATEGORIES.md.
(define (category-source-file cat)
  (let ((r (hash-table-ref/default *categories* cat #f)))
    (and r (pair? (cdddr r)) (cadddr r))))
(define (known-categories)
  (sort (hash-table-keys *categories*)
        (lambda (a b) (string<? (symbol->string a) (symbol->string b)))))

(define (category--carriers x)
  (let ((sd (declared-structure-shape x 'class)))
    (or sd (error "declare-category!: unknown structure" x))
    (map car (filter (lambda (s) (eq? (cadr s) 'carrier)) (structure-def-slots sd)))))

(define (category--maps base k)
  (if (= k 1) (list base)
      (map (lambda (i) (symbol-append base (string->symbol (number->string i))))
           (iota k 1))))

;;; The three obligations and the membership statement, over the fixed variables
;;; a b c and f / g (k = 1) or f1 .. fk / g1 .. gk -- the spelling of the default
;;; category's laws in hom-laws.scm.
(define (category--statements cat x carriers)
  (let* ((k     (length carriers))
         (arrow (category-arrow-name cat))
         (hs    (category-hom-set-name cat))
         (isx   (symbol-append 'IS- x))
         (fs    (category--maps 'f k))
         (gs    (category--maps 'g k))
         (foralls (lambda (vs body) (fold-right (lambda (v b) `(FORALL ,v ,b)) body vs))))
    (list
      (cons (symbol-append 'hom- cat '-id)
            `(FORALL a (IMPLIES (,isx a)
                         (,arrow a a ,@(map (lambda (c) `(ID-FUN (,c a))) carriers)))))
      (cons (symbol-append 'hom- cat '-compose)
            (foralls (append '(a b c) fs gs)
              `(IMPLIES (,arrow a b ,@fs)
                 (IMPLIES (,arrow b c ,@gs)
                   (,arrow a c ,@(map (lambda (g f) `(COMPOSE ,g ,f)) gs fs))))))
      (cons (symbol-append 'hom- cat '-in-set)
            `(FORALL a (FORALL b (IMPLIES (,isx a) (IMPLIES (,isx b)
               (IN (,hs a b) SET))))))
      (cons (symbol-append 'hom- cat '-member-iff)
            (if (= k 1)
                `(FORALL a (FORALL b (FORALL f
                   (IFF (IN f (,hs a b))
                        (AND (IN f (FUN (,(car carriers) a) (,(car carriers) b)))
                             (,arrow a b f))))))
                `(FORALL a (FORALL b (FORALL p
                   (IFF (IN p (,hs a b))
                        (AND (IN p (CARTESIAN ,@(map (lambda (c) `(FUN (,c a) (,c b))) carriers)))
                             (,arrow a b ,@(map (lambda (i) `(NTH ,i p)) (iota k 1)))))))))))))

(define (declare-category! cat x args body)
  (let* ((carriers (category--carriers x))
         (k        (length carriers))
         (avar     (car args))
         (bvar     (cadr args))
         (fvars    (cddr args))
         (isx      (symbol-append 'IS- x))
         (arrow    (category-arrow-name cat))
         (hs       (category-hom-set-name cat))
         (body*    (structure--law->formula body))
         (conjs    (append (list `(,isx ,avar) `(,isx ,bvar))
                           (map (lambda (c f) `(IN ,f (FUN (,c ,avar) (,c ,bvar))))
                                carriers fvars)
                           (list body*))))
    (unless (= (length fvars) k)
      (error "declare-category!: one map per carrier expected" cat x carriers fvars))
    (unless (<= k 2)
      (error "declare-category!: more than two carriers (no SEP over triples yet)" cat x))
    ;; a definition like any other, checked before anything is written (2026-12-16)
    (let ((def (list (cons (category-arrow-def-name cat)
                           (fold-right (lambda (v b) (list 'FORALL v b))
                                       `(IFF (,arrow ,avar ,bvar ,@fvars) ,(conjuncts->and conjs))
                                       (cons* avar bvar fvars))))))
      (if (and (hash-table-ref/default *categories* cat #f) (not (installed-statement (category-arrow-def-name cat)))
               (not (returning-definition? (list arrow) def)))   ; its file is loaded again (extend-band.scm)
          (error "declare-category!: already declared" cat))
      (check-definition! "declare-category!" (list arrow) def '() #f))
    (let ((used (symbol-in-use hs)))
      (if (and used (not (hash-table-ref/default *functoid-registry* hs #f)))
          (definition-fault! "declare-category!" hs (string-append "is already in use, by `" (write-to-string used) "'"))))
    (fluid-let ((*current-provenance* 'definitional))
      (add-axiom! *library* (category-arrow-def-name cat)
        `(FORALL ,avar (FORALL ,bvar
           ,(let loop ((fs fvars))
              (if (null? fs)
                  `(IFF (,arrow ,avar ,bvar ,@fvars) ,(conjuncts->and conjs))
                  `(FORALL ,(car fs) ,(loop (cdr fs))))))))
      (register-operator! arrow 'predicate args)
      (if (= k 1)
          (def-functoid hs '(a b)
            `(SEP homf_ (FUN (,(car carriers) a) (,(car carriers) b)) (,arrow a b homf_)))
          (def-functoid hs '(a b)
            `(SEP homp_ (CARTESIAN ,@(map (lambda (c) `(FUN (,c a) (,c b))) carriers))
                  (,arrow a b (NTH 1 homp_) (NTH 2 homp_))))))
    (let ((noun (structure--noun-of cat)))
      (if (= k 1)
          (notation! arrow 'kind 'predicate 'arity 3
                     'english (string-append "$3 is a " noun " map from $1 to $2")))
      (notation! hs 'kind 'functoid 'arity 2
                 'english (string-append "the " noun " maps from $1 to $2")))
    (table-set! *categories* cat
      (list x k (list-head (category--statements cat x carriers) 3)
            (safe-load-pathname)))
    cat))

;;; The membership statement hom-CAT-member-iff (generic; not an obligation).
(define (category-member-iff cat)
  (let ((x (category-structure cat)))
    (and x (cdr (list-ref (category--statements cat x (category--carriers x)) 3)))))

;;; An obligation is DISCHARGED when a theorem of that name is installed, PROVEN
;;; (a proof ran, or a valid certificate installed it), and states exactly the
;;; obligation (up to bound-variable renaming).  An asserted or stamped fact of
;;; the right name does not discharge it.
(define (category--discharged? ob)
  (let ((f (hash-table-ref/default *theorem-table* (car ob) #f)))
    (and f
         (memq (provenance-of (car ob)) '(proven certified))
         (alpha-equiv? f (cdr ob))
         #t)))

;;; Every obligation of every declared category that is not yet discharged, as
;;; (name . statement), categories in alphabetical order.
(define (category-obligations-audit)
  (append-map
    (lambda (cat)
      (filter (lambda (ob) (not (category--discharged? ob)))
              (category-obligations cat)))
    (known-categories)))

(define (category-obligation name)
  (let loop ((cats (known-categories)))
    (cond ((null? cats) #f)
          ((assq name (category-obligations (car cats)))
           => (lambda (p) (make-wff (cdr p))))
          (else (loop (cdr cats))))))

;;; The load's gate (load.scm, end-of-load block).  Warn-only by default; with
;;; FATAL? true an outstanding obligation is an error -- the setting once the
;;; backlog is zero ("The gates on the install door", CLAUDE.md).
(define (report-category-obligations! #!optional fatal?)
  (let ((owed (category-obligations-audit))
        (n    (length (known-categories))))
    (if (null? owed)
        (begin (display ";; category obligations: none outstanding (")
               (display n) (display " declared categor")
               (display (if (= n 1) "y" "ies")) (display ")\n"))
        (begin
          (display ";; category obligations OUTSTANDING (the category is not yet a category):\n")
          (for-each (lambda (ob)
                      (display ";;   ") (display (car ob))
                      (display "  -- (category-obligation '") (display (car ob))
                      (display ") for the goal\n"))
                    owed)
          (if (and (not (default-object? fatal?)) fatal?)
              (error "category-obligations-audit: undischarged obligations"
                     (map car owed)))))
    owed))

;;; --- (2) a functor whose object map is a constructed term -----------------
;;;
;;; PROJECTIONS OF A CONSTRUCTION, precomputed -- declare-instance!'s trick, one
;;; level up.  METRIC-TOP(md) is the literal pair [PTS(md), {U in POWER(PTS md) :
;;; IS-OPEN(md,U)}], so PTS(METRIC-TOP md) = PTS(md) is settled the moment the
;;; functor is declared, and no proof should have to rediscover it.
;;;
;;; Without this it is not merely tedious, it is a TRAP.  Reaching the projection
;;; by hand means unfolding the functoid and firing the accessor macete -- and a
;;; macete rewrites EVERY occurrence, so the (PTS md) sitting INSIDE the tuple is
;;; rewritten too, and the goal collapses to NTH form: `nth(1, [nth(1, md), ...])'
;;; where the supports it must meet (empty-is-open, carrier-is-open, ...) all say
;;; PTS(md).  Nothing matches, and `=' being partial, rfl will not even close
;;; nth(1,md) = nth(1,md) for an untyped md.  functoriality.scm:90 records this
;;; as the reason the projection equations "are not proved as standalone lemmas".
;;; With the projections precomputed, the tuple never enters the goal at all.
;;;
;;; PROVENANCE: definitional -- the functoid's unfold is definitional, the
;;; accessor macete is definitional, and NTH-reduction is a kernel rule.  Nothing
;;; asserted is being laundered (contrast declare-instance!, which INHERITS its
;;; tuple equation's provenance because that equation may be an axiom).
(define *functor-projections* (make-equal-hash-table))  ; functor -> ((acc mname term) ...)
(define *projection-names* (make-equal-hash-table))     ; macete name -> (functor . accessor), read by the checker
(define *functor-info* (make-equal-hash-table))         ; functor -> (src tgt param)

(define (functor-info fn) (hash-table-ref/default *functor-info* fn #f))
(define (functor-names)
  (sort (hash-table-keys *functor-info*)
        (lambda (a b) (string<? (symbol->string a) (symbol->string b)))))

;;; The accessors this functor carries across ON THE NOSE: ACC(G r) = ACC(r), the
;;; projection being the SAME accessor of the parameter.  METRIC-TOP carries PTS
;;; (a metric space and its topology have the same points); it does NOT carry
;;; OPENS on the nose (a metric space has none -- the topology is CONSTRUCTED).
;;; NF-METRIC-SPACE carries nothing on the nose: its PTS is the source's CARR.
;;;
;;; This is the syntactic form of a strict commuting triangle: on these slots the
;;; functor is the identity, so anything defined THROUGH them alone cannot see it.
(define (functor-nose-accessors fn)
  (let ((info (functor-info fn)))
    (and info
         (let ((r (caddr info)))
           (map car
                (filter (lambda (p) (equal? (caddr p) (list (car p) r)))
                        (hash-table-ref/default *functor-projections* fn '())))))))

(define (functor-projection-macete fn acc)
  (let ((e (hash-table-ref/default *functor-projections* fn #f)))
    (and e (let ((hit (assq acc e))) (and hit (cadr hit))))))

(define (functor-projection-macete-name? name)
  (there-exists? (hash-table-values *functor-projections*)
    (lambda (e) (there-exists? e (lambda (p) (eq? (cadr p) name))))))

;;; ((FN (ACC . term) ...) ...) -- what each constructed functor's slots project to.
(define (functor-projection-audit)
  (map (lambda (fn)
         (cons fn (map (lambda (p) (cons (car p) (caddr p)))
                       (hash-table-ref/default *functor-projections* fn '()))))
       (sort (hash-table-keys *functor-projections*)
             (lambda (a b) (string<? (symbol->string a) (symbol->string b))))))

;;; TERM is the object map's body, in the parameter R.  If it is a literal LIST,
;;; install (ACC (NAME r)) -> component_k for each of the target's slots.  A
;;; non-LIST object map (none today) simply gets no projections: the proof can
;;; still unfold the functoid by hand.
(define (install-functor-projections! name tgt-sd r term)
  (when (and (pair? term) (eq? (car term) 'LIST))
    (let ((slots (structure-slot-names tgt-sd))
          (comps (cdr term)))
      (when (= (length slots) (length comps))
        (table-set! *functor-projections* name
          (let loop ((accs slots) (ts comps) (acc '()))
            (if (null? accs)
                (reverse acc)
                (let ((mname (symbol-append name '@ (car accs))))
                  (if (hash-table-ref/default *macete-table* mname #f)
                      (error "def-constructed-functor: macete name already taken" mname))
                  ;; The macete OWES the definedness of the whole instantiated LIST (FPROJ,
                  ;; 2026-10-23): ACC(NAME(t)) is NTH(k, [c1(t) .. cn(t)]), which denotes only when
                  ;; every component is a set, while ck(t) may denote alone.  Each firing whose list
                  ;; the certificate does not accept in the local context posts  L = L  as a minor
                  ;; premise (macetes.scm, *rewrite-owed-terms*); the checker demands the same
                  ;; (rule-checkers-rewrite.scm, rkw--functor-projection-def).  So the stamp below
                  ;; claims  forall r. [c1(r) .. cn(r)] = [c1(r) .. cn(r)] => ACC(NAME r) = ck(r),
                  ;; which the functoid unfold, the accessor's definition and NTH-reduction give.
                  (install-macete! mname
                    (make-elementary-macete
                      (list r) '()
                      `(,(car accs) (,name ,r))
                      (car ts)
                      mname
                      (list term)))
                  (table-set! *projection-names* mname (cons name (car accs)))
                  (license-mark! mname 'definitional #f)
                  (register-provenance! mname 'definitional)
                  (loop (cdr accs) (cdr ts)
                        (cons (list (car accs) mname (car ts)) acc)))))))))
  name)

(define *functor-obligations* (make-equal-hash-table))  ; functor -> (name ...)

(define (functor-obligations name)
  (hash-table-ref/default *functor-obligations* name '()))

;;; (def-constructed-functor NAME SRC TGT (r) TERM)
;;;   -- the object map is the FUNCTOID (NAME r) = TERM, an arbitrary construction
;;;      (NF-METRIC-SPACE(nf) = [CARR(nf), vnb-lambda([x,y], FNRM(nf)(x - y))]);
;;;   -- the morphism action is the identity on the underlying maps, which is
;;;      what every construction of this kind does (it re-tops the same carrier).
;;; It installs the functoid and OWES two theorems.  Neither is asserted:
;;;      NAME-is-TGT     : IS-SRC(r) => IS-TGT(NAME r)
;;;      NAME-functorial : IS-HOM-SRC(a,b,f) => IS-HOM-TGT(NAME a, NAME b, f)
(define (def-constructed-functor name src tgt params term)
  (set! term (surface->expression "def-constructed-functor" name term))
  (let* ((src-sd (declared-structure-shape src 'class))
         (tgt-sd (declared-structure-shape tgt 'class)))
    (unless src-sd (error "def-constructed-functor: unknown source" src))
    (unless tgt-sd (error "def-constructed-functor: unknown target" tgt))
    (let* ((ps       (if (pair? params) params (list params)))
           (r        (car ps))
           (is-src   (symbol-append 'IS- src))
           (is-tgt   (symbol-append 'IS- tgt))
           (hom-src  (structure-hom-name src))
           (hom-tgt  (structure-hom-name tgt))
           (carriers (lambda (sd) (map car (filter (lambda (s) (eq? (cadr s) 'carrier))
                                                   (structure-def-slots sd)))))
           (k        (length (carriers src-sd)))
           (fvars    (if (= k 1)
                         '(f)
                         (map (lambda (i)
                                (symbol-append 'f (string->symbol (number->string i))))
                              (iota k 1))))
           (typing   (symbol-append name '-is- tgt))
           (functl   (symbol-append name '-functorial)))
      (unless (= k (length (carriers tgt-sd)))
        (error "def-constructed-functor: source and target have different carrier counts"
               name src tgt))
      (def-functoid name ps term)
      (table-set! *functor-info* name (list src tgt r))
      (install-functor-projections! name tgt-sd r term)
      (table-set! *functor-obligations* name
        (list (cons typing
                    `(FORALL ,r (IMPLIES (,is-src ,r) (,is-tgt (,name ,r)))))
              (cons functl
                    `(FORALL a (FORALL b
                       ,(let loop ((fs fvars))
                          (if (null? fs)
                              `(IMPLIES (,hom-src a b ,@fvars)
                                        (,hom-tgt (,name a) (,name b) ,@fvars))
                              `(FORALL ,(car fs) ,(loop (cdr fs)))))))))) 
      name)))

;;; Every obligation of every constructed functor that is not yet a theorem.
;;; A functor you have not proved is a functor you do not have -- so this is
;;; reported at load, and the obligations are AVAILABLE as goals (the cdr is the
;;; statement, ready for `sp').
(define (functor-obligation-audit)
  (append-map
    (lambda (fn)
      (filter (lambda (ob) (not (category--discharged? ob)))     ; proven, and of that statement (2026-12-16)
              (functor-obligations fn)))
    (sort (hash-table-keys *functor-obligations*)
          (lambda (a b) (string<? (symbol->string a) (symbol->string b))))))

(define (functor-obligation name)
  (let loop ((fns (hash-table-keys *functor-obligations*)))
    (cond ((null? fns) #f)
          ((assq name (functor-obligations (car fns)))
           => (lambda (p) (make-wff (cdr p))))
          (else (loop (cdr fns))))))

;;; ALL OR NOTHING (expressions.scm): a refused command leaves nothing behind.
(undoable-variable! (lambda () *derived-structure-nouns*) (lambda (v) (set! *derived-structure-nouns* v)))
(undoable-variable! (lambda () *isx-set-pending*) (lambda (v) (set! *isx-set-pending* v)))
(undoable-variable! (lambda () *view-as-order*) (lambda (v) (set! *view-as-order* v)))
(undoable-variable! (lambda () *view-typing-pending*) (lambda (v) (set! *view-typing-pending* v)))
(undoable-variable! (lambda () *view-as-last-minted*) (lambda (v) (set! *view-as-last-minted* v)))
(set! def-functoid (atomic def-functoid))
(set! def-predicate (atomic def-predicate))
(set! def-structure (atomic def-structure))
(set! def-substructure (atomic def-substructure))
(set! def-structure-from-clauses (atomic def-structure-from-clauses))
(set! declare-instance! (atomic declare-instance!))
(set! declare-hom! (atomic declare-hom!))
(set! declare-category! (atomic declare-category!))
(set! def-functor (atomic def-functor))
(set! def-constructed-functor (atomic def-constructed-functor))
(set! specialize-structure (atomic specialize-structure))
(set! view-as-auto-specialize! (atomic view-as-auto-specialize!))
(set! view-typing-installed! (atomic view-typing-installed!))
