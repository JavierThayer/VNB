;;; operators.scm -- ONE table, keyed by head symbol.
;;;
;;;   head -> (kind arity params tex english noun article prec infix? file)
;;;
;;; WHY THIS FILE EXISTS.  Everything a renderer needs to know about a head
;;; symbol was, until now, in four places and known at none of them:
;;;
;;;   *english-sort* / *english-pred*  (wff-english.scm)  -- 29 entries, by hand
;;;   *tex-binop-table* / *tex-special-table* / ...       -- four alists, by hand
;;;   *constant-registry*              (expressions.scm)  -- kind tag only, no arity
;;;   op-defn-class                    (interactive.scm)  -- RE-DERIVES the kind by
;;;       pattern-matching the shape of the defining axiom, because the kind was
;;;       known at `def-predicate' time and thrown away.
;;;
;;; `def-predicate' and `def-functoid' know the name, the kind, the parameters
;;; (hence the arity) and the file.  They now say so, here, at definition time.
;;; What they cannot know is the NOTATION -- how a human writes and reads the
;;; thing -- so that is declared next to the definition with `notation!':
;;;
;;;   (def-predicate 'IS-EUCLIDEAN-RING '(a) '(AND ...))
;;;   (notation! 'IS-EUCLIDEAN-RING 'noun "Euclidean ring" 'article "a")
;;;
;;; and `IS-EUCLIDEAN-RING(a)' then reads as "a is a Euclidean ring" in the
;;; proof reader, as a qualifier ("for every Euclidean ring a") under a
;;; quantifier, and as \operatorname{is-euclidean-ring}(a) in TeX.
;;;
;;; Read by expr->tex (tex-output), wff->english (wff-english),
;;; describe-structure and write-operators-md (interactive).
;;;
;;; Loads after `expressions' (for register-constant!) and before `theory',
;;; `structures' and the structure library, which populate it.

;;; -----------------------------------------------------------------------
;;; The table.  Like *pss-topics* and *tactic-help*: a hash table, keyed by
;;; the LOWERCASE symbol (the reader and MIT Scheme both fold -- see CLAUDE.md).

(define *operators* (make-equal-hash-table))

;;; A head need not be a symbol: `((MUL s) x y)' applies a COMPOUND head (a
;;; structure accessor applied to the structure).  Those have no table entry --
;;; return #f rather than dying in symbol->string.
(define (op-key s)
  (and (symbol? s) (string->symbol (string-downcase (symbol->string s)))))

;;; slots: kind arity params tex english noun article prec infix? file
(define-record-type operator
  (make-operator kind arity params tex english noun article prec infix? file)
  operator?
  (kind    operator-kind    set-operator-kind!)      ; predicate|functoid|function|primitive
  (arity   operator-arity   set-operator-arity!)     ; integer, or #f if variadic
  (params  operator-params  set-operator-params!)    ; the definition's parameter names
  (tex     operator-tex     set-operator-tex!)       ; template string, or #f
  (english operator-english set-operator-english!)   ; template string / procedure / #f
  (noun    operator-noun    set-operator-noun!)      ; unary sorts: "Euclidean ring"
  (article operator-article set-operator-article!)   ; "a" / "an" / "" (reads as adjective)
  (prec    operator-prec    set-operator-prec!)      ; binding power, #f = application
  (infix?  operator-infix?  set-operator-infix?!)
  (file    operator-file    set-operator-file!))

(define (operator-ref name)
  (let ((k (op-key name)))
    (and k (hash-table-ref/default *operators* k #f))))

(define (operator-names)
  (sort (hash-table-keys *operators*)
        (lambda (a b) (string<? (symbol->string a) (symbol->string b)))))

;;; Called BY THE DEFINITION POINT (def-predicate, def-functoid, ...).  Records
;;; what it knows; leaves the notation slots empty for `notation!'.  Re-declaring
;;; a head updates the structural slots and KEEPS any notation already declared.
;;;
;;; It ALSO registers the head in the constant registry (expressions.scm).  The
;;; two tables answer different questions -- this one "how does this head read?",
;;; the registry "is this symbol a constant or an applied function variable?" --
;;; but a head declared to one and not the other is a defect every time, and
;;; before 2026-08-04 they drifted apart in silence: 56 declared operators,
;;; including EVERY def-predicate name (IS-RING, IS-METRIC-SPACE, ...) and the
;;; kernel relations <=, subset, =, in, were absent from the registry, so
;;; free-vars reported the head itself as a FREE VARIABLE:
;;;     (free-vars '(IN phi (BIJECTION X Y)))  =>  (phi bijection x y)
;;; and subst-free would rewrite that head for a caller who happened to bind a
;;; variable of the same (case-folded) name.  `head-registry-sweep' (audit.scm)
;;; enumerates the leaks; this line is what keeps the count at what it is.
(define (register-operator! name kind params)
  (refuse-bound-name! (op-key name))                 ; before anything is written (2026-12-15)
  (refuse-constant-kind! name kind)                  ; the name as given: op-key folds its case (2026-12-16)
  (let* ((k   (or (op-key name) (error "register-operator!: not a symbol" name)))
         (ps  (cond ((not params) '()) ((pair? params) params) (else (list params))))
         (old (hash-table-ref/default *operators* k #f)))
    (if old
        (begin (log-undo! (operator-restorer old))
               (set-operator-kind! old kind)
               (set-operator-arity! old (length ps))
               (set-operator-params! old ps)
               (if (not (operator-file old)) (set-operator-file! old (safe-load-pathname))))
        (table-set! *operators* k
          (make-operator kind (length ps) ps #f #f #f #f #f #f (safe-load-pathname))))
    (register-constant! k kind)
    name))

;;; How to put an entry back as it is now (all-or-nothing, expressions.scm).
(define (operator-restorer e)
  (let ((old (map (lambda (get) (get e)) (list operator-kind operator-arity operator-params operator-tex operator-english
                                               operator-noun operator-article operator-prec operator-infix? operator-file))))
    (lambda ()
      (for-each (lambda (set v) (set e v))
                (list set-operator-kind! set-operator-arity! set-operator-params! set-operator-tex! set-operator-english!
                      set-operator-noun! set-operator-article! set-operator-prec! set-operator-infix?! set-operator-file!)
                old))))

;;; Declare the NOTATION of a head.  Keyword-style, so a call names only what it
;;; has to say:
;;;   (notation! 'IS-EUCLIDEAN-RING 'noun "Euclidean ring" 'article "a")
;;;   (notation! '+ 'tex "$1 + $2" 'english "$1 plus $2" 'prec 60 'infix? #t)
;;; Templates are strings with $1 .. $9 placeholders for the arguments; `english'
;;; may instead be a procedure (list of argument strings -> string) for the cases
;;; a template cannot reach.  Declaring notation for an unregistered head (a
;;; primitive like `=' or `IN', which no def-* introduces) registers it as such.
(define (notation! name . kvs)
  (let ((entry (or (operator-ref name)
                   (begin (register-operator! name 'primitive #f)
                          (operator-ref name)))))
    (log-undo! (operator-restorer entry))
    (let loop ((kvs kvs))
      (cond
        ((null? kvs) name)
        ((null? (cdr kvs)) (error "notation!: odd keyword list for" name))
        (else
         (let ((key (car kvs)) (val (cadr kvs)))
           (case key
             ((tex)     (set-operator-tex! entry val))
             ((english) (set-operator-english! entry val))
             ((noun)    (set-operator-noun! entry val))
             ((article) (set-operator-article! entry val))
             ((prec)    (set-operator-prec! entry val))
             ((infix?)  (set-operator-infix?! entry val))
             ((arity)   (set-operator-arity! entry val))
             ((kind)    (set-operator-kind! entry val))
             (else (error "notation!: unknown key" key "for" name)))
           (loop (cddr kvs))))))))

;;; -----------------------------------------------------------------------
(set! register-operator! (atomic register-operator!))
(set! notation! (atomic notation!))

;;; COMMENTS ON A DEFINITION (the user, notes-64, 2026-10-12).  A separate form beside
;;; the definition, never an argument of the def-* form, so it serves every way a name
;;; is defined -- def-predicate, def-constant, def-functoid, a definitional add-axiom!
;;; (magnitude-def), a declared structure:
;;;   (def-comments! 'magnitude-def "The right-hand side is defined iff z is a complex"
;;;                  "number, so magnitude(z) is defined iff z is a complex number.")
;;; The strings are one paragraph of LaTeX text (math in $...$), joined by spaces; the
;;; reader's Definitions block and the library book print it under the entry.  A second
;;; call for the same name replaces the first (a user's comment replaces Claude's).
;;; Typical content: what the arguments are, and when the defined term is defined.
;;;
;;; (structure-doc! 'METRIC-SPACE "...") replaces the LEAD sentence of a structure's
;;; entry ("A metric space $s$ is a 2-tuple whose components are listed below.").
(define *definition-comments* (make-strong-eqv-hash-table))
(define *structure-docs* (make-strong-eqv-hash-table))

(define (def-comments! name . strings)
  (if (not (and (symbol? name) (pair? strings) (every string? strings)))
      (error "def-comments!: wants a name and one or more strings:" name))
  (hash-table-set! *definition-comments* name strings)
  name)

(define (definition-comments name)
  (hash-table-ref/default *definition-comments* name #f))

(define (structure-doc! name string)
  (if (not (and (symbol? name) (string? string)))
      (error "structure-doc!: wants a structure name and a string:" name))
  (hash-table-set! *structure-docs* name string)
  name)

(define (structure-doc name)
  (hash-table-ref/default *structure-docs* name #f))

;;; -----------------------------------------------------------------------
;;; Templates.  "$1 is at most $2" + ("x" "y") -> "x is at most y".
;;; Returns #f when the head has no template of that kind, so every caller can
;;; fall back to its own default (prefix application) unchanged.

(define (op--fill template args)
  (let ((n (string-length template)))
    (let loop ((i 0) (acc '()))
      (cond
        ((>= i n) (apply string-append (reverse acc)))
        ((and (char=? (string-ref template i) #\$)
              (< (+ i 1) n)
              (char-numeric? (string-ref template (+ i 1))))
         (let ((k (- (char->digit (string-ref template (+ i 1)) 10) 1)))
           (loop (+ i 2)
                 (cons (if (and (>= k 0) (< k (length args))) (list-ref args k) "?")
                       acc))))
        (else (loop (+ i 1) (cons (string (string-ref template i)) acc)))))))

;;; Render (head a1 ... an) given the already-rendered ARGS.  #f if the head has
;;; no such notation.
(define (operator-render-tex head args)
  (let ((e (operator-ref head)))
    (and e (operator-tex e) (op--fill (operator-tex e) args))))

(define (operator-render-english head args)
  (let* ((e (operator-ref head))
         (t (and e (operator-english e))))
    (cond ((not t) #f)
          ((procedure? t) (t args))
          ((string? t) (op--fill t args))
          (else #f))))

;;; Unary SORT: a head that reads as "x is a <noun>", and folds into a
;;; quantifier as "<noun> x".  (The English of IS-EUCLIDEAN-RING.)
(define (operator-sort head)
  (let ((e (operator-ref head)))
    (and e (operator-noun e)
         (cons (operator-noun e) (or (operator-article e) "a")))))

;;; -----------------------------------------------------------------------
;;; REPL surface.  Prints AND returns (the house rule).

(define (operators #!optional kind)
  (let* ((all (map (lambda (n) (cons n (operator-ref n))) (operator-names)))
         (sel (if (default-object? kind)
                  all
                  (filter (lambda (p) (eq? (operator-kind (cdr p)) kind)) all))))
    (display ";; ") (display (length sel)) (display " operator(s)")
    (if (not (default-object? kind)) (begin (display " of kind ") (display kind)))
    (display ":\n")
    (for-each
      (lambda (p)
        (let ((n (car p)) (e (cdr p)))
          (display "  ") (display n)
          (display "/") (display (or (operator-arity e) '?))
          (display "  ") (display (operator-kind e))
          (if (operator-noun e)
              (begin (display "  \"is ")
                     (if (not (string=? (or (operator-article e) "") ""))
                         (begin (display (operator-article e)) (display " ")))
                     (display (operator-noun e)) (display "\"")))
          (if (operator-english e)
              (if (string? (operator-english e))
                  (begin (display "  english=") (write (operator-english e)))
                  (display "  english=<proc>")))
          (if (operator-tex e) (begin (display "  tex=") (write (operator-tex e))))
          (newline)))
      sel)
    sel))

(define (op--file-string e)
  (let ((f (operator-file e)))
    (and f (let ((str (if (string? f) f (->namestring f))))
             ;; show it relative to the prover dir -- the absolute path is noise
             (let ((i (string-search-forward "prover/" str 0)))
               (if i (string-tail str (+ i 7)) str))))))

;;; Where an ACCESSOR lives: which structure declares it, at which slot, and so
;;; what (ACC s) unfolds to.  The accessor macete is literally (ACC s) -> (NTH k s).
(define (op--accessor-sites name)
  (let ((k (op-key name)) (hits '()))
    (hash-table-walk *structure-table*
      (lambda (sname sd)
        (let loop ((slots (structure-def-slots sd)) (i 1))
          (cond ((null? slots) #t)
                ((eq? (op-key (caar slots)) k)
                 (set! hits (cons (list sname i (car slots)) hits)))
                (else (loop (cdr slots) (+ i 1)))))))
    (sort hits (lambda (a b) (string<? (symbol->string (car a)) (symbol->string (car b)))))))

;;; The formula a PREDICATE is defined by: its own axiom, or its -def axiom
;;; (the (same-shape-as ...) refinements install is-NAME-def).
(define (op--theorem-opt name)
  ;; lookup-theorem ERRORS on an unknown name; the table lookup does not.
  (hash-table-ref/default *theorem-table* name #f))

(define (op--predicate-definition name)
  (or (op--theorem-opt (op-key name))
      (op--theorem-opt (symbol-append (op-key name) '-def))))

(define (op--line label str)
  (display ";;   ") (display label) (display str) (newline))

(define (describe-operator name)
  (let ((e (operator-ref name)))
    (cond
      ((not e)
       (display ";; no operator named ") (display name)
       (display " -- (operators) lists them all") (newline)
       #f)
      (else
       (let* ((k    (op-key name))
              (kind (operator-kind e)))
         (display ";; ") (display k)
         (display " : ") (display kind)
         (display ", arity ") (display (or (operator-arity e) '?))
         (newline)
         (if (pair? (operator-params e))
             (op--line "params:   " (with-output-to-string
                                      (lambda () (write (operator-params e))))))

         ;; --- what it MEANS ---------------------------------------------
         (case kind
           ((accessor)
            (for-each
              (lambda (site)
                (let* ((sname (car site)) (idx (cadr site)) (slot (caddr site))
                       (skind (cadr slot)))
                  (op--line "slot:     "
                            (string-append (number->string idx) " of "
                                           (symbol->string sname)
                                           " (" (symbol->string skind)
                                           (if (eq? skind 'op)
                                               (string-append " "
                                                 (expression->string (caddr slot))
                                                 " -> "
                                                 (expression->string (cadddr slot)))
                                               "")
                                           ")"))
                  (op--line "unfolds:  "
                            (string-append (symbol->string k) "(s) = nth("
                                           (number->string idx) ", s)"))))
              (op--accessor-sites k)))
           ((functoid)
            (let ((reg (hash-table-ref/default *functoid-registry* k #f)))
              (if reg
                  (op--line "unfolds:  "
                            (string-append
                              (expression->string (cons k (car reg)))
                              " = " (expression->string (cadr reg)))))))
           ((predicate)
            (let ((f (op--predicate-definition k)))
              (if f (op--line "defn:     " (expression->string f)))))
           (else #f))

         ;; --- how it READS ----------------------------------------------
         (if (operator-noun e)
             (op--line "reads:    "
                       (string-append "x is "
                                      (if (string=? (or (operator-article e) "") "")
                                          "" (string-append (operator-article e) " "))
                                      (operator-noun e))))
         (if (operator-english e)
             (op--line "english:  " (if (string? (operator-english e))
                                        (operator-english e)
                                        "<procedure>")))
         (if (operator-tex e) (op--line "tex:      " (operator-tex e)))
         (if (not (or (operator-noun e) (operator-english e) (operator-tex e)))
             (op--line "notation: "
                       (string-append "none declared -- (notation! '"
                                      (symbol->string k)
                                      " 'english \"...\") beside its definition")))
         (let ((f (op--file-string e)))
           (if f (op--line "defined:  " f)))
         e)))))

;;; The worklist: every head with no notation declared, so filling the table in
;;; is a checklist and not a scan.  Prints AND returns.
(define (operators-undeclared #!optional kind)
  (let* ((bare (filter (lambda (n)
                         (let ((e (operator-ref n)))
                           (and (not (operator-noun e))
                                (not (operator-english e))
                                (not (operator-tex e))
                                (or (default-object? kind)
                                    (eq? (operator-kind e) kind)))))
                       (operator-names)))
         (of (lambda (kd) (filter (lambda (n) (eq? (operator-kind (operator-ref n)) kd))
                                  bare))))
    (display ";; ") (display (length bare))
    (display " head(s) with no notation declared")
    (if (not (default-object? kind)) (begin (display " of kind ") (display kind)))
    (display ":\n")
    (for-each
      (lambda (kd)
        (let ((ns (if (default-object? kind) (of kd) (if (eq? kd kind) bare '()))))
          (when (pair? ns)
            (display ";;   ") (display kd) (display " (") (display (length ns)) (display "):")
            (for-each (lambda (n) (display " ") (display n)) ns)
            (newline))))
      '(predicate functoid accessor function primitive))
    bare))

;;; Print the record as something a human can read -- it is a REPL return value.
(define-print-method operator?
  (standard-print-method
    (lambda (e) (string-append "operator " (symbol->string (operator-kind e))))
    (lambda (e) (list (or (operator-arity e) '?)))))   ; get-parts returns a LIST

;;; -----------------------------------------------------------------------
;;; PRIMITIVE VOCABULARY.
;;;
;;; The heads no `def-*' introduces: the logical and set-theoretic primitives,
;;; and the order relations.  Everything else declares its notation beside its
;;; own definition -- that is the point of the table.  (These were
;;; `def-english-pred!' calls buried in wff-english.scm.)

(notation! 'in       'kind 'primitive 'arity 2 'english "$1 is in $2")
(notation! 'subset   'kind 'primitive 'arity 2 'english "$1 is a subset of $2")
(notation! '=        'kind 'primitive 'arity 2 'english "$1 equals $2")
;; `==' is the only one of these with no built-in TeX rule in tex-output.scm, so
;; it used to fall all the way through to prefix application -- \operatorname{==}
;; (visible on the rr-ms-dist slide).  \simeq is the manual's own reading of
;; quasi-equality (docs/ch-defs.tex).  This is the first head to use the `tex'
;; key at all: the hook has been in expr->tex since the table was built, and
;; nothing had declared a template for it to find.
(notation! '==       'kind 'primitive 'arity 2 'english "$1 is identical to $2"
                                               'tex     "($1 \\simeq $2)")
(notation! '<=       'kind 'primitive 'arity 2 'english "$1 is at most $2")
(notation! '<        'kind 'primitive 'arity 2 'english "$1 is less than $2")
(notation! '>=       'kind 'primitive 'arity 2 'english "$1 is at least $2")
(notation! '>        'kind 'primitive 'arity 2 'english "$1 is greater than $2")

;;; -----------------------------------------------------------------------
;;; READINGS FOR THE HEADS A READER MEETS MOST, hand-written because they need
;;; judgement.  The 28 ACCESSORS are generated instead, at
;;; `register-accessor-index!' (structures.scm) -- see the note there.
;;;
;;; Ranked by occurrences in installed formulas, one pass over the theorem
;;; table (2026-09-11).  These are the top of the undeclared list; the counts
;;; are in the comments so a later pass can see where the line was drawn.
(notation! 'INTERVAL 'kind 'functoid 'arity 2
           'english "the natural numbers from $1 to $2 inclusive")      ; 634
(notation! 'CCINT 'kind 'functoid 'arity 2
           'english "the closed real interval [$1, $2]")                ; 155
(notation! 'MAT 'kind 'functoid 'arity 3
           'english "the $1-by-$2 matrices over $3")                    ; 364
(notation! 'ENTRY 'kind 'functoid 'arity 3
           'english "the entry of $1 at row $2, column $3")             ; 474
(notation! 'FINSUM 'kind 'functoid 'arity 2
           'english "the sum of $1 over the first $2 indices")          ; 280
(notation! 'SERIES-PARTIAL-SUM 'kind 'functoid 'arity 2
           'english "the sum of the first $2 terms of the series $1")   ; 113
(notation! 'RING-ADDITIVE-AG 'kind 'functoid 'arity 1
           'english "the additive abelian group of the ring $1")        ; 274
(notation! 'IS-RING 'kind 'predicate 'arity 1
           'english "$1 is a ring")                                     ; 413
(notation! 'IS-MODULE 'kind 'predicate 'arity 1
           'english "$1 is a module")                                   ; 150
(notation! 'IS-METRIC-SPACE 'kind 'predicate 'arity 1
           'english "$1 is a metric space")                             ; 172
(notation! 'IS-NORMED-VECTOR-SPACE 'kind 'predicate 'arity 1
           'english "$1 is a normed vector space")                      ; 236
(notation! 'IS-NORMED-FIELD 'kind 'predicate 'arity 1
           'english "$1 is a normed field")                             ; 145
(notation! 'IS-COMPLEX-INNER-PRODUCT-SPACE 'kind 'predicate 'arity 1
           'english "$1 is a complex inner product space")              ; 139
