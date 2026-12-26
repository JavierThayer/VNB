;;; tex-output.scm -- render VNB s-expression formulas as LaTeX math.
;;;
;;; Public entry points:
;;;   (expr->tex sexpr)            -> string of LaTeX math
;;;   (formula-tex name)           -> standalone TeX document for theorem NAME
;;;   (write-formula-tex name path) -> writes a .tex file at PATH
;;;
;;; Used by Emacs' vnb-view-as-pdf to render a single PSS / library entry
;;; as an inline PDF via pdflatex + doc-view.

;;; --- string helpers --------------------------------------------------

(define (tex--string-join strs sep)
  (cond ((null? strs) "")
        ((null? (cdr strs)) (car strs))
        (else (string-append (car strs) sep
                             (tex--string-join (cdr strs) sep)))))

;;; Escape characters that are special inside \mathsf{...} / \mathit{...}.
;;; Identifiers in VNB are letters/digits/hyphen/underscore; underscore
;;; would be parsed as subscript-marker in math mode, hyphen would render
;;; as a wide minus.  We escape both.
(define (tex--escape-ident s)
  (let loop ((chars (string->list s)) (acc '()))
    (cond ((null? chars) (list->string (reverse acc)))
          ((char=? (car chars) #\_)
           (loop (cdr chars) (cons #\_ (cons #\\ acc))))
          ((char=? (car chars) #\-)
           ;; render hyphen as a tight "-" via {-} so it's not stretched
           (loop (cdr chars) (append '(#\} #\- #\{) acc)))
          (else
           (loop (cdr chars) (cons (car chars) acc))))))

;;; Operator identifiers render via \operatorname (upright, correctly spaced).
;;; Inside \operatorname a bare `-' is a minus sign and `_' a subscript marker,
;;; so a hyphenated name like comb-kk needs \text{-} to keep a real hyphen.
(define (tex--escape-op-ident s)
  (apply string-append
         (map (lambda (c)
                (cond ((char=? c #\_) "\\_")
                      ((char=? c #\-) "\\text{-}")
                      ((char=? c #\#) "\\#")
                      (else (string c))))
              (string->list s))))

(define (tex--operatorname name)
  (string-append "\\operatorname{" (tex--escape-op-ident name) "}"))

;;; --- symbol tables ---------------------------------------------------
;;;
;;; All keys are stored in case-folded (lower-case) form because MIT
;;; Scheme's reader case-folds at read time.  So `'NN' here is really
;;; the symbol nn, which matches what appears in stored formulas.

(define *tex-atom-table*
  '((nn        . "\\mathbb{N}")
    (rr        . "\\mathbb{R}")
    (qq        . "\\mathbb{Q}")
    (zz        . "\\mathbb{Z}")
    (cc        . "\\mathbb{C}")
    ;; the number types in the blackboard font, as N, R, Q, Z, C (the user, 2026-12-08):
    ;; the ordinals O; the extended reals [-inf, +inf]; RR-POS-STAR = [0, +inf], the
    ;; nonnegative extended reals (0 belongs to it, hence ">= 0" and not "+")
    (ord       . "\\mathbb{O}")
    (rr-star   . "\\overline{\\mathbb{R}}")
    (rr-pos-star . "\\overline{\\mathbb{R}}_{\\geq 0}")
    (set       . "\\mathbf{Set}")
    (empty-set . "\\emptyset")
    (true      . "\\top")
    (false     . "\\bot")))

;;; --- number SETS and the STRUCTURES over them ---------------------------
;;;
;;; Blackboard bold is for SETS only (the user, 2026-12-08): \mathbb{C} is the set
;;; of complex numbers.  A STRUCTURE over a number set -- a tuple whose carrier slot
;;; is that set -- prints as the set's letter with a ROMAN subscript tag saying what
;;; kind of structure it is: cc-ms is \mathbb{C}_{\mathrm{ms}}, cc-normed-field
;;; \mathbb{C}_{\mathrm{nf}}, rr-field \mathbb{R}_{\mathrm{f}}.  An indexed family
;;; puts the index first: QP(p) is \mathbb{Q}_{p,\mathrm{ms}}.
;;;
;;; THE RULE, decided once per name: a constant SET-KIND (SET one of the sets below,
;;; the longest that is a prefix of the name; KIND a row of the tag table) is tagged
;;; when its defining axiom (the definitions registry, else the theorem SET-KIND-def)
;;; reads SET-KIND = [SET, ...] (the carrier first: metric spaces, rings, fields,
;;; monoids) or SET-KIND = [R, SET, ...] with R a compound term (the scalar ring
;;; first, then the carrier: modules, normed vector spaces, algebras).  Any other
;;; name of that form (a function, a predicate, a set of functions, a structure
;;; built some other way) prints as before.  The tags are the ONE table below.

;;; set symbol -> (the set's TeX . a subscript it already carries, or #f).
;;; Longest names first: rr-pos-star-add-monoid is over rr-pos-star, not rr.
(define *tex-number-sets*
  '((rr-pos-star "\\overline{\\mathbb{R}}" . "\\geq 0")
    (rr-star     "\\overline{\\mathbb{R}}" . #f)
    (nn          "\\mathbb{N}" . #f)
    (zz          "\\mathbb{Z}" . #f)
    (qq          "\\mathbb{Q}" . #f)
    (rr          "\\mathbb{R}" . #f)
    (cc          "\\mathbb{C}" . #f)))

;;; THE TAG LIST: name suffix (KIND) -> (tag . what the tag says, with its article).  The rows are the
;;; kinds of the structures the library defines over the number sets.
(define *tex-structure-tags*
  '(("ms"           "ms"   . "a metric space")
    ("normed-field" "nf"   . "a normed field")
    ("field"        "f"    . "a field")
    ("ring"         "r"    . "a ring")
    ("nvs"          "nvs"  . "a normed vector space")
    ("algebra"      "alg"  . "an algebra")
    ("add-monoid"   "am"   . "an additive monoid")
    ("nag"          "nag"  . "a normed abelian group")
    ("line"         "line" . "a line (a vector space of dimension one over its own field)")
    ("directed"     "dir"  . "a directed set")))

;;; The indexed families (number-type constructors of one index) that are
;;; structures: head -> (set letter . KIND).  FP(p) = Z/pZ is a ring (a
;;; ringoid-quotient-ring), QP(p) the p-adic numbers as a metric space (a
;;; completion), QP-FIELD(p) the p-adic numbers as a normed field, its tuple laid
;;; out as cc-normed-field's, the absolute value last (structure-library/qp-vocab.scm;
;;; the user, 2026-12-09: tag nf, no longer f).  QQ-PADIC(p) and QQ-NV(f) are normed
;;; fields on Q itself, [qq, +, *, -, 0, 1, |.|] (structure-library/padic-vocab.scm):
;;; Q with the p-adic norm and Q with the norm f.  They are not complete, so they
;;; must not look like the completion Q_p: their index is a SUPERSCRIPT,
;;; \mathbb{Q}^{(p)}_{\mathrm{nf}} (the user, 2026-12-09; *tex-indexed-superscript*).
(define *tex-indexed-structures*
  '((fp       "F" . "ring")
    (qp       "Q" . "ms")
    (qp-field "Q" . "normed-field")
    (qq-padic "Q" . "normed-field")
    (qq-nv    "Q" . "normed-field")))
;;; the families above whose index is written as a superscript in parentheses
(define *tex-indexed-superscript* '(qq-padic qq-nv))

;;; BASE (the set's TeX), SUB (a subscript already there, or #f), TAG -> the tagged form.
(define (tex--tagged base sub tag)
  (string-append base "_{" (if sub (string-append sub ",") "")
                 "\\mathrm{" tag "}}"))

;;; The definiens of the nullary constant SYM, or #f.
(define (tex--constant-definiens sym)
  (let ((read (lambda (f)
                (and (pair? f) (memq (car f) '(= ==)) (= (length f) 3)
                     (eq? (cadr f) sym) (caddr f))))
        (reg (assq sym (library-definitions *library*))))
    (or (and reg
             (let loop ((axs (cdr reg)))
               (and (pair? axs)
                    (or (and (pair? (car axs)) (read (cdar axs)))
                        (loop (cdr axs))))))
        (read (hash-table-ref/default
               *theorem-table*
               (string->symbol (string-append (symbol->string sym) "-def")) #f)))))

;;; Is DEF the tuple [SET, ...] or [R, SET, ...] with R compound?
(define (tex--tuple-over? def set)
  (and (pair? def) (eq? (car def) 'list) (pair? (cdr def))
       (or (eq? (cadr def) set)
           (and (pair? (cadr def)) (pair? (cddr def)) (eq? (caddr def) set)))))

;;; positive decisions, once per name
(define *tex-structure-cache* (make-strong-eqv-hash-table))

;;; SYM -> (TeX tag kind-words set) when SYM is a structure over a number set by the
;;; rule above, else #f.
(define (tex-structure-reading sym)
  (or (hash-table-ref/default *tex-structure-cache* sym #f)
      (let ((name (symbol->string sym)))
        (let loop ((sets *tex-number-sets*))
          (and (pair? sets)
               (let* ((set (caar sets))
                      (pre (string-append (symbol->string set) "-"))
                      (row (and (string-prefix? pre name)
                                (assoc (string-tail name (string-length pre))
                                       *tex-structure-tags*))))
                 (if row
                     (and (tex--tuple-over? (tex--constant-definiens sym) set)
                          (let ((r (list (tex--tagged (cadr (car sets)) (cddr (car sets)) (cadr row))
                                         (cadr row) (cddr row) set)))
                            (hash-table-set! *tex-structure-cache* sym r)
                            r))
                     (loop (cdr sets)))))))))

;;; The tag row of an indexed family head: (tag . words), or #f.
(define (tex-indexed-structure-tag head)
  (let ((e (assq head *tex-indexed-structures*)))
    (and e (cdr (assoc (cddr e) *tex-structure-tags*)))))

;;; Multi-character symbols that should render as their Greek letter.
(define *tex-greek-table*
  '((alpha . "\\alpha") (beta . "\\beta") (gamma . "\\gamma")
    (delta . "\\delta") (epsilon . "\\varepsilon") (eta . "\\eta")
    (theta . "\\theta") (iota . "\\iota") (kappa . "\\kappa")
    (lambda . "\\lambda") (mu . "\\mu") (nu . "\\nu") (xi . "\\xi")
    (pi . "\\pi") (rho . "\\rho") (sigma . "\\sigma") (tau . "\\tau")
    (phi . "\\varphi") (psi . "\\psi") (chi . "\\chi") (omega . "\\omega")
    (ell . "\\ell")
    (omicron . "o")
    (gamma . "\\gamma") (delta . "\\delta")))

(define *tex-binop-table*
  '((=       . " = ")
    (in      . " \\in ")
    (subset  . " \\subseteq ")
    (<       . " < ")
    (<=      . " \\leq ")
    (>       . " > ")
    (>=      . " \\geq ")
    (+        . " + ")
    (binplus  . " + ")
    (*        . " \\cdot ")
    (bintimes . " \\cdot ")
    (and     . " \\wedge ")
    (or      . " \\vee ")
    (implies . " \\Rightarrow ")
    (iff     . " \\Leftrightarrow ")))

;;; Arithmetic-prefix mode (used only when rendering a PROPOSITION statement):
;;; render the arithmetic operators PREFIX -- +(n, 1), \cdot(a, b) -- rather than
;;; infix, so the statement's arithmetic never competes with / is confused for the
;;; ring operations (which are already prefix, add(r)(x,y)).  A fluid flag so it
;;; scopes to the statement and leaves the proof steps' infix arithmetic alone.
(define *tex-arith-prefix?* #f)
(define *tex-arith-prefix-head*
  '((+ . "+") (binplus . "+") (* . "\\cdot") (bintimes . "\\cdot")
    (- . "-") (binminus . "-")))

;;; Per-operator render rules.  Each entry is (op-name args -> string).
;;; Defined after expr->tex below via a setter so they can call expr->tex
;;; mutually-recursively without forward-reference pain.

(define *tex-special-table* '())

(define (tex--register-special! name fn)
  (set! *tex-special-table*
        (cons (cons name fn) *tex-special-table*)))

;;; --- variable vs operator heuristic ----------------------------------

(define (tex--all-lower-letters? s)
  (let loop ((cs (string->list s)))
    (cond ((null? cs) #t)
          ((or (char-lower-case? (car cs)) (char-numeric? (car cs)))
           (loop (cdr cs)))
          (else #f))))

(define (tex--has-hyphen? s)
  (let loop ((cs (string->list s)))
    (cond ((null? cs) #f)
          ((char=? (car cs) #\-) #t)
          (else (loop (cdr cs))))))

;;; "lm12" -> ("lm" . "12"); #f unless the name is one or more LETTERS followed by
;;; one or more DIGITS and nothing else.
(define (tex--split-trailing-digits name)
  (let* ((n (string-length name))
         (k (let loop ((i n))
              (if (and (> i 0) (char-numeric? (string-ref name (- i 1))))
                  (loop (- i 1))
                  i))))
    (and (> k 0) (< k n)
         (let check ((i 0))
           (cond ((= i k) (cons (string-head name k) (string-tail name k)))
                 ((char-alphabetic? (string-ref name i)) (check (+ i 1)))
                 (else #f))))))

;;; DISPLAY NAMES FOR VARIABLES (notes-59, 2026-10-05): an alist symbol -> TeX
;;; string bound by the proof reader around one proposition and its proof.  The
;;; renaming lives here, at the TeX level, because `u' and `U' are ONE folded
;;; symbol in VNB: a set variable can be printed as U only by the printer.
(define *tex-variable-names* '())

;;; The declared TeX reading of a CONSTANT symbol, when its template has no
;;; argument hole ($1, $2, ...); else #f.
(define (tex--atom-template s)
  (let ((e (operator-ref s)))
    (and e
         (let ((t (operator-tex e)))
           (and (string? t)
                (not (string-search-forward "$" t 0))
                t)))))

(define (tex--symbol->string s)
  (let* ((name (symbol->string s))
         (named (assq s *tex-variable-names*))
         (atom (assq s *tex-atom-table*))
         (greek (assq s *tex-greek-table*)))
    (cond
      (named (cdr named))
      ;; A constant standing alone with a TeX reading declared by `notation!'
      ;; (a template with no argument holes): that reading.  Until 2026-12-12
      ;; such templates were read only for APPLIED heads, so THETA-RHO printed
      ;; as "theta-rho" and RIGHT-HALF-PLANE as "right-half-plane".
      ((tex--atom-template s) => (lambda (t) t))
      (atom  (cdr atom))
      (greek (cdr greek))
      ;; A structure over a number set: the set's letter with its roman tag.
      ((tex-structure-reading s) => car)
      ;; Hyphenated identifier -> operator (\operatorname).
      ((tex--has-hyphen? name)
       (tex--operatorname name))
      ;; Single character -> bare math identifier (italic by default).
      ((= (string-length name) 1) name)
      ;; LETTERS followed by DIGITS -> the letters with the digits as a SUBSCRIPT
      ;; (2026-09-22, the user: `lm1', `lm2' were set upright as words).  The base
      ;; is rendered by this same procedure, so `x1' is x_1 and `theta2' is
      ;; \theta_2.
      ((tex--split-trailing-digits name)
       => (lambda (parts)
            (string-append (tex--symbol->string (string->symbol (car parts)))
                           "_{" (cdr parts) "}")))
      ;; All lowercase letters + digits -> italic variable identifier.
      ((tex--all-lower-letters? name)
       (string-append "\\mathit{" (tex--escape-ident name) "}"))
      ;; Anything else (mixed case, etc.) -> upright operator.
      (else
       (tex--operatorname name)))))

;;; Render the HEAD of a function application.  A multi-character symbol in
;;; head position is an operator (\operatorname); single-char heads (function
;;; variables) stay italic, and compound heads like (add r) recurse.
(define (tex--head->tex op)
  (if (and (symbol? op)
           (> (string-length (symbol->string op)) 1)
           (not (assq op *tex-variable-names*))      ; a renamed function variable
           (not (assq op *tex-atom-table*))
           (not (assq op *tex-greek-table*)))
      (tex--operatorname (symbol->string op))
      (expr->tex op)))

;;; --- typed quantifier sugar ------------------------------------------

;;; (FORALL x (IMPLIES (IN x S) body))  -- typed forall sugar.
(define (tex--typed-forall-parts e)
  (and (pair? e) (eq? (car e) 'forall) (= (length e) 3)
       (let ((var (cadr e)) (sub (caddr e)))
         (and (pair? sub) (eq? (car sub) 'implies) (= (length sub) 3)
              (let ((cnd (cadr sub)) (body (caddr sub)))
                (and (pair? cnd) (eq? (car cnd) 'in) (= (length cnd) 3)
                     (eq? (cadr cnd) var)
                     (list var (caddr cnd) body)))))))

;;; (FORSOME x (AND (IN x S) body))  -- typed exists sugar.
(define (tex--typed-exists-parts e)
  (and (pair? e) (eq? (car e) 'forsome) (= (length e) 3)
       (let ((var (cadr e)) (sub (caddr e)))
         (and (pair? sub) (eq? (car sub) 'and) (= (length sub) 3)
              (let ((cnd (cadr sub)) (body (caddr sub)))
                (and (pair? cnd) (eq? (car cnd) 'in) (= (length cnd) 3)
                     (eq? (cadr cnd) var)
                     (list var (caddr cnd) body)))))))

;;; A maximal run of quantifiers of ONE connective, printed as ONE prefix
;;; (2026-09-23, notes-36 item 1 and the user's follow-up on Prop 1.1):
;;;   forall a. forall b. forall c. B              -> \forall a, b, c.\; B
;;;   forall a in X. forall b in Y. B              -> \forall a \in X, b \in Y.\; B
;;;   forall a in X. forall b in X. B              -> \forall a, b \in X.\; B
;;;   forall x. forall y. x in R => y in R => B    -> \forall x, y \in R.\; B
;;; The last line is the shape every `forall-guarded' statement has (binders
;;; first, the guards as a chain of antecedents), and it reads as the typed
;;; binder list it means.  A guard is ABSORBED into its binder only when it is
;;; literally (IN v S) for a still-unguarded binder v of this run and S mentions
;;; no binder of the run at or after v: the printed binder list scopes left to
;;; right (CLAUDE.md, "Case folding" 4), so `x in seg(n)' with n bound LATER
;;; must stay an antecedent.  A predicate guard (IS-RING(r)) is never absorbed.
;;; Existentials absorb from (AND (IN v S) rest) the same way.  Both printers
;;; (the one-row expr->tex and the row-splitting tex--quant-step) read the run
;;; from here, so they cannot disagree.
(define (tex--quant-kind e)
  (cond ((tex--typed-forall-parts e)
         => (lambda (vsb) (list 'forall (car vsb) (cadr vsb) (caddr vsb))))
        ((tex--typed-exists-parts e)
         => (lambda (vsb) (list 'exists (car vsb) (cadr vsb) (caddr vsb))))
        ((and (pair? e) (eq? (car e) 'forall) (= (length e) 3))
         (list 'forall (cadr e) #f (caddr e)))
        ((and (pair? e) (eq? (car e) 'forsome) (= (length e) 3))
         (list 'exists (cadr e) #f (caddr e)))
        (else #f)))

;;; (IN v S) at the head of BODY's antecedent chain (forall) or conjunction
;;; (exists): (list v S rest), else #f.
(define (tex--guard-of body conn)
  (let ((head (if (eq? conn 'forall) 'implies 'and)))
    (and (pair? body) (eq? (car body) head) (= (length body) 3)
         (let ((g (cadr body)))
           (and (pair? g) (eq? (car g) 'in) (= (length g) 3) (symbol? (cadr g))
                (list (cadr g) (caddr g) (caddr body)))))))

(define (tex--mentions? e sym)
  (cond ((eq? e sym) #t)
        ((pair? e) (or (tex--mentions? (car e) sym) (tex--mentions? (cdr e) sym)))
        (else #f)))

;;; BS is the run's binders, ((var . dom-or-#f) ...) in order.  May guard G's
;;; variable be absorbed?  It must be an unguarded binder of the run, and the
;;; domain must not mention it or any later binder.
(define (tex--absorbable? bs g)
  (let scan ((bs bs))
    (cond ((null? bs) #f)
          ((eq? (car (car bs)) (car g))
           (and (not (cdr (car bs)))
                (let none ((later bs))
                  (or (null? later)
                      (and (not (tex--mentions? (cadr g) (car (car later))))
                           (none (cdr later)))))))
          (else (scan (cdr bs))))))

(define (tex--set-dom bs v dom)
  (map (lambda (b) (if (eq? (car b) v) (cons v dom) b)) bs))

;;; Consecutive binders with the same domain print as one group: "x, y \in S";
;;; an unguarded binder prints bare.  A BARE group followed by a TYPED one is
;;; closed and the quantifier reopened -- "u, f, x.\; \forall a, b, c \in u" --
;;; since "u, f, x, a, b, c \in u" reads as six variables in u (2026-10-03, met
;;; when the major-theorems page began hoisting typed universals over
;;; antecedents).  HEAD is the quantifier to reopen with.
(define (tex--binder-groups bs #!optional head)
  (let ((head (if (default-object? head) "\\forall " head)))
    (let loop ((bs bs) (acc '()))
      (if (null? bs)
          (let merge ((gs (reverse acc)) (out '()))
            (cond ((null? gs) (reverse out))
                  ((and (not (cdr (car gs))) (pair? (cdr gs)) (cdr (cadr gs)))
                   ;; bare group, typed group next: one string, the quantifier reopened
                   (merge (cddr gs)
                          (cons (string-append (car (car gs)) ".\\; " head (car (cadr gs))) out)))
                  (#t (merge (cdr gs) (cons (car (car gs)) out)))))
          (let* ((dom (cdr (car bs)))
                 (take (let grab ((rest bs) (vars '()))
                         (if (and (pair? rest) (equal? (cdr (car rest)) dom))
                             (grab (cdr rest) (cons (car (car rest)) vars))
                             (cons (reverse vars) rest))))
                 (vars (car take))
                 (rest (cdr take))
                 (names (tex--string-join (map expr->tex vars) ", ")))
            (loop rest
                  (cons (cons (if dom (string-append names " \\in " (tex--set->tex dom)) names)
                              (and dom #t))
                        acc)))))))

;;; Returns (list HEAD-TEX GROUP-TEXS BODY), or #f when E has no quantifier.
(define (tex--quant-run e)
  (let ((first (tex--quant-kind e)))
    (and first
         (let ((conn (car first)))
           (let loop ((k first) (bs '()))
             (let ((bs   (cons (cons (cadr k) (caddr k)) bs))
                   (body (cadddr k))
                   (next (tex--quant-kind (cadddr k))))
               (if (and next (eq? (car next) conn))
                   (loop next bs)
                   (let absorb ((bs (reverse bs)) (body body))
                     (let ((g (tex--guard-of body conn)))
                       (if (and g (tex--absorbable? bs g))
                           (absorb (tex--set-dom bs (car g) (cadr g)) (caddr g))
                           (let ((head (if (eq? conn 'forall) "\\forall " "\\exists ")))
                             (list head (tex--binder-groups bs head) body))))))))))))

;;; --- main render -----------------------------------------------------

;; DISPLAY-TIME FOLDING of numeral arithmetic (2026-10-04, the readability arc): the
;; kernel writes succ(0) as 0 + 1 and a sum's upper bound as n + 0; the page shows
;; 1 and n.  Only exact numerals are combined and only the identities 0 + x, x + 0,
;; 1 * x, x * 1, x - 0 are dropped: the meaning is untouched, the term is not
;; re-associated, and nothing with a variable is computed.
(define (tex--fold e)
  (if (not (pair? e)) e
      (let ((f (map tex--fold e)))
        ;; TEX-I (2026-12-12): REAL exact numerals only; +i is exact but not real, and i.i must not print -1
        (define (num? x) (and (number? x) (real? x) (exact? x)))
        (cond
          ((and (eq? (car f) '+) (= (length f) 3))
           (let ((a (cadr f)) (b (caddr f)))
             (cond ((and (num? a) (num? b)) (+ a b))
                   ((eqv? a 0) b) ((eqv? b 0) a)
                   (else f))))
          ((and (eq? (car f) '*) (= (length f) 3))
           (let ((a (cadr f)) (b (caddr f)))
             (cond ((and (num? a) (num? b)) (* a b))
                   ((eqv? a 1) b) ((eqv? b 1) a)
                   (else f))))
          ((and (eq? (car f) '-) (= (length f) 3))
           (let ((a (cadr f)) (b (caddr f)))
             (cond ((and (num? a) (num? b)) (- a b))
                   ((eqv? b 0) a)
                   (else f))))
          ((and (eq? (car f) 'succ) (= (length f) 2) (num? (cadr f)))   ; succ(0) reads 1
           (+ 1 (cadr f)))
          (else f)))))

;; An equation whose two sides the fold would make IDENTICAL is rendered with the
;; fold OFF, sides included: the cut `k = k + 0' of nn-lt-double read "Claim: k = k"
;; (2026-10-05).  The sides are rendered by separate calls, hence the fluid.
(define *tex-fold?* #t)
(define (tex--fold-collapses? e)
  (and (pair? e) (memq (car e) '(= ==)) (= (length e) 3)
       (not (equal? (cadr e) (caddr e)))
       (equal? (tex--fold (cadr e)) (tex--fold (caddr e)))))

;; FNSPACE-2 (2026-12-11): whether the measure of an L^p-type space prints, decided ONCE per
;; printed term by the outermost call (the measure-space specials are beside the FNSPACE section).
(define *tex-measure-shown?* 'unset)
(define (expr->tex e0)
  (cond
   ((eq? *tex-measure-shown?* 'unset)
    (fluid-let ((*tex-measure-shown?* (tex--measure-clash? e0))) (expr->tex e0)))
   ;; which space terms keep a distinguishing form, decided once per printed term (BOLDSPACE)
   ((eq? *tex-space-explicit* 'unset)
    (tex--with-space-forms e0 (lambda () (expr->tex e0))))
   ;; a matrix position (MATNOT, 2026-12-10; the tables are beside the MAT special): a
   ;; matrix written out prints as a pmatrix, and the position ends here either way
   (*tex-matrix-position?*
    (fluid-let ((*tex-matrix-position?* #f))
      (if (tex--matrix-literal? e0) (tex--pmatrix e0) (expr->tex e0))))
   ((and *tex-fold?* (tex--fold-collapses? e0))
    (fluid-let ((*tex-fold?* #f)) (tex--expr->tex-1 e0)))
   ((tex--flat-collapses? e0)
    (fluid-let ((*tex-arith-flat?* #f)) (tex--expr->tex-1 e0)))
   (else (tex--expr->tex-1 e0))))

;;; --- TEX-WIDTH (2026-12-12; the user: "yes to the printer fix of long displayed lines") ---
;;; FLAT ARITHMETIC.  While `*tex-arith-flat?*' is true (bound by the proof reader's
;;; printouts only: display-proof, display-proofs, proof-reader; the library book, the
;;; Focus panel and proof-tex print as before) the arithmetic heads + . - print with the
;;; parentheses precedence needs and no others:
;;;   a.(b.c) and (a.b).c read a.b.c;  a+(b+c) and (a+b)+c read a+b+c;  a+(b-c) reads a+b-c;
;;;   a run of k equal factors x.x reads x^k ((-m).(-m) reads (-m)^2, (a+b).(a+b) (a+b)^2);
;;;   a negated factor after the first is parenthesised: a.(-m), never a.-m.
;;; No term is rewritten: every operand the plain printer shows is still there, in order.
;;; The TeX printout is not read back (the re-parse promise of CLAUDE.md is the ASCII
;;; printer's).  An equation whose two sides would then print ALIKE (an associativity law,
;;; x.x = x^2) prints with the flattening OFF, as the numeral fold does (`tex--fold-collapses?').
(define *tex-arith-flat?* #f)
;; a side of a relation: arithmetic binds tighter, so a flat sum or product needs no parentheses
(define (tex--side->tex a)
  (let ((str (expr->tex a)))
    (if (or (tex--sumlike? a) (tex--prodlike? a)) (tex--strip-outer-parens str) str)))
(define (tex--sum-head? h) (memq h '(+ binplus)))
(define (tex--prod-head? h) (memq h '(* bintimes)))
(define (tex--unary-minus? e) (and (pair? e) (eq? (car e) '-) (= (length e) 2)))
(define (tex--sumlike? e)
  (and (pair? e) (or (and (tex--sum-head? (car e)) (>= (length e) 3))
                     (and (eq? (car e) '-) (= (length e) 3)))))
(define (tex--prodlike? e) (and (pair? e) (tex--prod-head? (car e)) (>= (length e) 3)))
(define (tex--arith-node? e) (or (tex--sumlike? e) (tex--prodlike? e) (tex--unary-minus? e)))
(define (tex--flat-fold e) (if *tex-fold?* (tex--fold e) e))
;; the signed terms of a sum: ((+ . t1) (- . t2) ...), t a non-sum
(define (tex--sum-terms e)
  (cond ((and (pair? e) (tex--sum-head? (car e)) (>= (length e) 3))
         (apply append (map tex--sum-terms (cdr e))))
        ((and (pair? e) (eq? (car e) '-) (= (length e) 3))
         (append (tex--sum-terms (cadr e)) (list (cons '- (caddr e)))))
        (else (list (cons '+ e)))))
;; the factors of a product, runs of equal factors counted: ((f1 . k1) (f2 . k2) ...)
(define (tex--prod-factors e)
  (let ((fs (let walk ((x e))
              (if (tex--prodlike? x) (apply append (map walk (cdr x))) (list x)))))
    (let loop ((fs fs) (acc '()))
      (cond ((null? fs) (reverse acc))
            ((and (pair? acc) (equal? (caar acc) (car fs)) (tex--powerable? (car fs)))
             (set-cdr! (car acc) (+ 1 (cdar acc))) (loop (cdr fs) acc))
            (else (loop (cdr fs) (cons (cons (car fs) 1) acc)))))))
;; a factor a power may stand on: a letter or numeral, a negated one, a sum
(define (tex--powerable? f)
  (or (symbol? f) (number? f)
      (and (tex--unary-minus? f) (or (symbol? (cadr f)) (number? (cadr f))))
      (tex--sumlike? f)))
;; NORMAL FORM for the collapse test: sums and products flattened, runs counted
(define (tex--arith-norm e)
  (cond ((tex--sumlike? e)
         (cons 'sum (map (lambda (t) (cons (car t) (tex--arith-norm (cdr t)))) (tex--sum-terms e))))
        ((tex--prodlike? e)
         (cons 'prod (map (lambda (f) (cons (tex--arith-norm (car f)) (cdr f))) (tex--prod-factors e))))
        ((pair? e) (map tex--arith-norm e))
        (else e)))
(define tex--flat-collapse-cache (make-key-weak-eqv-hash-table))   ; formula -> (fold? . answer)
(define (tex--flat-collapses? e)
  (and *tex-arith-flat?* (pair? e) (memq (car e) '(= == iff)) (= (length e) 3)
       ;; asked at every expr->tex of the formula: answered once per formula and fold mode
       (let ((hit (hash-table-ref/default tex--flat-collapse-cache e #f)))
         (if (and hit (eq? (car hit) *tex-fold?*))
             (cdr hit)
             (let ((ans (tex--flat-collapses-1? e)))
               (hash-table-set! tex--flat-collapse-cache e (cons *tex-fold?* ans))
               ans)))))
(define (tex--flat-collapses-1? e)
  (and #t
       (let ((a (tex--flat-fold (cadr e))) (b (tex--flat-fold (caddr e))))
         (and (not (equal? a b))
              (or (equal? (tex--arith-norm a) (tex--arith-norm b))
                  ;; x.x = x^2 with a power HEAD: the sides compared as printed (only when a
                  ;; run of equal factors was folded, the one way two different terms can)
                  (and (or (tex--has-run? a) (tex--has-run? b))
                       (string=? (expr->tex a) (expr->tex b))))))))
;; does E hold a product with two equal adjacent factors (printed as a power)?
(define (tex--has-run? e)
  (and (pair? e)
       (or (and (tex--prodlike? e)
                (let loop ((fs (tex--prod-factors e)))
                  (and (pair? fs) (or (> (cdar fs) 1) (loop (cdr fs))))))
           (let loop ((xs (cdr e)))
             (and (pair? xs) (or (tex--has-run? (car xs)) (loop (cdr xs))))))))
;; a sum or product without its outer parentheses (E already folded)
(define (tex--arith-bare e)
  (cond ((tex--sumlike? e) (tex--sum-bare e))
        ((tex--prodlike? e) (tex--prod-bare e))
        ((tex--unary-minus? e) (tex--neg-bare e))
        (else (expr->tex e))))
(define (tex--sum-bare e)
  (let loop ((ts (tex--sum-terms e)) (first? #t) (acc '()))
    (if (null? ts)
        (apply string-append (reverse acc))
        (loop (cdr ts) #f (cons (tex--signed-term-tex (car ts) first?) acc)))))
;; one signed term of a sum, with its sign (none for a leading +)
(define (tex--signed-term-tex st first?)
  (let* ((sign (car st)) (t (cdr st))
         (body (cond ((tex--sumlike? t) (string-append "(" (tex--sum-bare t) ")"))
                     ((and (tex--unary-minus? t) (not (and first? (eq? sign '+))))
                      (string-append "(" (tex--neg-bare t) ")"))
                     (else (tex--term-tex t)))))
    (cond ((and first? (eq? sign '+)) body)
          ((eq? sign '+) (string-append " + " body))
          (first? (string-append "-" body))
          (else (string-append " - " body)))))
;; a term at product level: a product bare, anything else as expr->tex prints it
(define (tex--term-tex t)
  (cond ((tex--prodlike? t) (tex--prod-bare t))
        ((tex--unary-minus? t) (tex--neg-bare t))
        (else (expr->tex t))))
(define (tex--neg-bare e)
  (let ((x (cadr e)))
    (string-append "-" (cond ((tex--sumlike? x) (string-append "(" (tex--sum-bare x) ")"))
                             ((tex--unary-minus? x) (string-append "(" (tex--neg-bare x) ")"))
                             (else (tex--term-tex x))))))
(define (tex--factor-tex f first?)
  (cond ((tex--sumlike? f) (string-append "(" (tex--sum-bare f) ")"))
        ((tex--unary-minus? f)
         (if first? (tex--neg-bare f) (string-append "(" (tex--neg-bare f) ")")))
        (else (expr->tex f))))
(define (tex--power-tex f k first?)
  (if (= k 1)
      (tex--factor-tex f first?)
      (string-append (if (or (symbol? f) (number? f))
                         (tex--factor-tex f first?)
                         (string-append "(" (tex--arith-bare f) ")"))
                     "^{" (number->string k) "}")))
(define (tex--prod-bare e)
  (let loop ((fs (tex--prod-factors e)) (first? #t) (acc '()))
    (if (null? fs)
        (tex--string-join (reverse acc) " \\cdot ")
        (loop (cdr fs) #f (cons (tex--power-tex (caar fs) (cdar fs) first?) acc)))))
;;; THE OPTIONAL INFIX LAYER (tex-infix.scm; the user, 2026-11-12/14).  OFF by default, and
;;; while it is off nothing below changes: `tex--expr->tex-1' is the plain printer and an
;;; application's arguments are rendered by `expr->tex' as before.  When it is ON,
;;; `tex--infix-render' (installed by tex-infix.scm) sees every term first and declines
;;; (handing it to the plain printer) unless the term is an applied structure operation or a
;;; relation with one on a side.  `*tex-infix-bare?*' says the term stands where it needs no
;;; parentheses of its own: an argument of an application, the top of a formula.
(define *tex-infix?* #f)
(define *tex-infix-bare?* #f)
(define tex--infix-render #f)
;; the \providecommand lines of the infix table's TeX macros (tex-infix.scm sets it), written
;; into every preamble whether the layer is on or not
(define tex--preamble-macros (lambda () ""))
(define (tex--expr->tex-1 e0)
  (if (and *tex-infix?* tex--infix-render)
      (tex--infix-render e0 tex--expr->tex-plain)
      (tex--expr->tex-plain e0)))
;;; --- R^n AS THE SET OF A FUNCTION SPACE (LP-RN, the user, 2026-12-11) -----------------
;;; FUN(INTERVAL(1, n), RR) is R^n.  The eight measure heads below print it so; the heads
;;; here do too, by the same rule (tex--rn-set->tex), so that L^2(U), L^p(U), C_c^\infty(U)
;;; read R^n where U is the whole space.  Row: (head slot) -- the $k of the template that
;;; holds the set.  A new function-space head whose set can be R^n is added HERE.
(define *tex-rn-set-slots*
  '((l2-omega 2) (lp-fns 2) (l1-loc 2) (lp-loc 2) (sobolev-w 2)
    (test-fns 2) (test-fns-rn 2) (ck-fns 2)))
;; X = FUN(INTERVAL(1, n), RR) -> "\\mathbb{R}^{n}", FUN(INTERVAL(1, n), CC) -> "\\mathbb{C}^{n}", any
;; other X -> #f.  Since BOLDSPACE (2026-12-15, the user) the FUN special prints every such set so.
(define (tex--rn-set->tex x)
  (and (list? x) (= (length x) 3) (eq? (car x) 'fun) (memq (caddr x) '(rr cc))
       (list? (cadr x)) (= (length (cadr x)) 3) (eq? (car (cadr x)) 'interval) (eqv? (cadr (cadr x)) 1)
       (string-append "\\mathbb{" (if (eq? (caddr x) 'rr) "R" "C") "}^{"
                      (tex--app-arg->tex (caddr (cadr x))) "}")))
;; A notation template ("\\operatorname{magnitude}($1)") filled with the rendered
;; arguments.  A slot that the template itself brackets -- "(" or "," before it, ")"
;; or "," after -- takes the argument without parentheses of its own, as an
;; application's argument does; any other slot ("$1 + $2") keeps them (r81).
(define (tex--template-fill tmpl args . head)
  (let ((n (string-length tmpl))
        ;; the slot ($k) that holds the SET of a function space, 0 for none (LP-RN)
        (rn-slot (let ((r (and (pair? head) (assq (car head) *tex-rn-set-slots*)))) (if r (cadr r) 0))))
    (let loop ((i 0) (acc '()))
      (cond
       ((>= i n) (apply string-append (reverse acc)))
       ((and (char=? (string-ref tmpl i) #\$) (< (+ i 1) n) (char-numeric? (string-ref tmpl (+ i 1))))
        (let* ((k (- (char->digit (string-ref tmpl (+ i 1)) 10) 1))
               (before (let back ((j (- i 1))) (cond ((< j 0) #f) ((char=? (string-ref tmpl j) #\space) (back (- j 1)))
                                                     ;; TEX-WIDTH: ({$1}, ...) is an argument slot too
                                                     ((and *tex-arith-flat?* (char=? (string-ref tmpl j) #\{)) (back (- j 1)))
                                                     (else (string-ref tmpl j)))))
               (after (let fwd ((j (+ i 2))) (cond ((>= j n) #f) ((char=? (string-ref tmpl j) #\space) (fwd (+ j 1)))
                                                  ((and *tex-arith-flat?* (char=? (string-ref tmpl j) #\})) (fwd (+ j 1)))
                                                  (else (string-ref tmpl j)))))
               (bare? (or (and (memv before '(#\( #\,)) (memv after '(#\) #\,)))
                          ;; the n of a template's own \mathbb{R}^{$1}, as in tex--rn-set->tex
                          (and (>= i 11) (member (substring tmpl (- i 11) i) '("\\mathbb{R}^{" "\\mathbb{C}^{")))))
               (a (and (>= k 0) (< k (length args)) (list-ref args k))))
          (loop (+ i 2) (cons (cond ((not a) "?")
                                    ((and (= (+ k 1) rn-slot) (tex--rn-set->tex a)) => (lambda (s) s))
                                    (bare? (tex--app-arg->tex a)) (else (expr->tex a))) acc))))
       (else (loop (+ i 1) (cons (string (string-ref tmpl i)) acc)))))))
;; An argument sits between commas, so a binary operation there needs no parentheses
;; of its own: magnitude(z - 0), not magnitude((z - 0)) (2026-12-04, r81).
;; The outer pair goes when it encloses the whole argument and holds no comma at its
;; own level (a pair or an interval written "(a, b)" keeps it).
(define (tex--app-arg->tex a)
  (if *tex-infix?*
      (let ((str (fluid-let ((*tex-infix-bare?* #t)) (expr->tex a))))
        ;; TEX-WIDTH: a flat sum or product between commas needs no parentheses of its
        ;; own under the infix layer either (theta(z + i rho t, t), not theta((z + ...), t))
        (if (and *tex-arith-flat?* (or (tex--sumlike? a) (tex--prodlike? a)))
            (let ((in (tex--strip-outer-parens str)))
              (if (tex--top-comma? in) str in))
            str))
      (let* ((str (expr->tex a)) (in (tex--strip-outer-parens str)))
        (if (and (pair? a) (not (eq? in str)) (not (tex--top-comma? in))
                 ;; a binder's body would seem to run on past the comma
                 (not (memq (car a) '(vnb-lambda lambdoid forall forsome iota sep set-of))))
            in str))))
(define (tex--top-comma? s)
  (let ((n (string-length s)))
    (let loop ((i 0) (depth 0))
      (cond ((>= i n) #f)
            ((memv (string-ref s i) '(#\( #\[ #\{)) (loop (+ i 1) (+ depth 1)))
            ((memv (string-ref s i) '(#\) #\] #\})) (loop (+ i 1) (- depth 1)))
            ((and (= depth 0) (char=? (string-ref s i) #\,)) #t)
            (else (loop (+ i 1) depth))))))
(define (tex--expr->tex-plain e0)
  (define e (if *tex-fold?* (tex--fold e0) e0))
  (cond
    ;; TEX-I: the imaginary unit (the Scheme number +i) reads as an upright i everywhere
    ;; the TeX printer prints it, not "+i"
    ((and (number? e) (eqv? e +i)) "\\mathrm{i}")
    ((number? e) (number->string e))
    ((symbol? e) (tex--symbol->string e))
    ((string? e)
     (string-append "\\text{``" e "''}"))
    ;; A functoid record (lambdoid) prints as \lambda o, never as the \lambda of a
    ;; VNB-LAMBDA, so the two binders cannot be confused on the page (the user,
    ;; 2026-11-13: "\lambda\omicron"; omicron is the Latin o in TeX math).
    ((functoid? e)
     (string-append "(\\lambda o\\, "
                    (tex--string-join
                     (map (lambda (b) (string-append (expr->tex (car b)) " \\in "
                                                     (tex--set->tex (cdr b))))
                          (functoid-bindings e))
                     ", ")
                    ".\\; " (expr->tex (functoid-body e)) ")"))
    ((pair? e)
     (let ((op (car e)) (args (cdr e)))
       (cond
         ;; a space term whose plain print would not be told from another's (BOLDSPACE)
         ((and (pair? *tex-space-explicit*) (tex--space-form e)) => (lambda (s) s))
         ;; quantifiers: a maximal run of one kind on one prefix
         ((tex--quant-run e)
          => (lambda (run)
               (string-append (car run)
                              (tex--string-join (cadr run) ", ")
                              ".\\; " (expr->tex (caddr run)))))
         ;; arithmetic prefix (statement mode): +(n, 1) not (n + 1)
         ((and *tex-arith-prefix?* (assq op *tex-arith-prefix-head*))
          (string-append (cdr (assq op *tex-arith-prefix-head*)) "("
                         (tex--string-join (map expr->tex args) ", ") ")"))
         ;; A TeX template declared with `notation!' beside the definition
         ;; (operators.scm).  It sits ABOVE the two built-in tables, so a head
         ;; that declares its own reading is authoritative -- that is what "the
         ;; ONE table, keyed by head symbol" is supposed to mean, and until
         ;; 2026-08-10 this branch sat below them and no head declared a `tex'
         ;; template at all, so it never fired.  It stays BELOW the
         ;; arithmetic-prefix branch on purpose: that is a MODE (a fluid scoped
         ;; to a proposition statement), not a per-head rule, and a mode
         ;; overrides a declaration.  Prefix application is still the default,
         ;; so this fires only where a head asked for something else.  Tested by
         ;; LOOKING UP the template rather than by calling operator-render-tex:
         ;; that renders the arguments to decide whether it applies, and from
         ;; above the binop table it would do so at every level of every formula
         ;; -- rendering each subterm twice per level, i.e. 2^depth.
         ((let ((e (operator-ref op))) (and e (operator-tex e)))
          => (lambda (tmpl)
               (if (and (eq? op 'l2-omega) (= (length args) 2) (eq? *tex-measure-shown?* #t))
                   (tex--l2-omega-with-measure args)
                   (tex--template-fill tmpl args op))))
         ;; TEX-WIDTH (2026-12-12): + and . flattened, x.x as x^2, in the reader's printouts
         ((and *tex-arith-flat?* (tex--arith-node? e))
          (if (tex--unary-minus? e)
              (tex--neg-bare e)
              (string-append "(" (tex--arith-bare e) ")")))
         ;; binary infix (parenthesised; over-paren is acceptable in MVP)
         ((assq op *tex-binop-table*)
          (let ((sep (cdr (assq op *tex-binop-table*)))
                ;; IN / = with a side in a matrix position (MATNOT)
                (pos (tex--relation-matrix-sides op args)))
            (string-append "("
                           (tex--string-join
                            (if (or (car pos) (cadr pos))
                                (list (tex--in-matrix-position (car pos) (lambda () (expr->tex (car args))))
                                      (tex--in-matrix-position (cadr pos) (lambda () (expr->tex (cadr args)))))
                                (let ((side (if (and *tex-arith-flat?* (memq op *tex-relation-ops*))
                                                tex--side->tex expr->tex)))
                                  ;; the set side of IN and SUBSET (BOLDSPACE)
                                  (if (and (memq op '(in subset)) (= (length args) 2))
                                      (list (side (car args)) (tex--set->tex (cadr args)))
                                      (map side args))))
                            sep)
                           ")")))
         ;; specially-rendered operators (NOT, CARD, PAIR, FUN, ...)
         ((assq op *tex-special-table*)
          ((cdr (assq op *tex-special-table*)) args))
         ;; default: application  (f a b c) -> f(a, b, c)
         (else
          (string-append (tex--head->tex op) "("
                         (tex--string-join (tex--app-args->tex op args) ", ")
                         ")")))))
    (else
     (string-append "\\text{?}\\{"
                    (with-output-to-string (lambda () (display e)))
                    "\\}"))))

;;; --- register the special operators ---------------------------------

(tex--register-special! 'not
  (lambda (args) (string-append "\\neg " (expr->tex (car args)))))

;; SUBTRACTION.  Not a `*tex-binop-table*' entry, and the reason is the unary
;; case: that table renders by JOINING the args with the separator, so a
;; one-argument `(- x)' would join a single string and come out as `(x)' -- the
;; minus silently gone.  Registered here instead, where the arity is visible.
;; Before 2026-09-05 there was no rule at all and `-' fell through to the
;; generic prefix application, so `a - b' rendered `-(a, b)' in BOTH the
;; statement mode and the proof steps, while its siblings `+' and `*' had infix
;; rules the whole time.  A gap, not a decision.
(tex--register-special! '-
  (lambda (args)
    (cond ((= (length args) 1)
           (string-append "-" (expr->tex (car args))))
          ((= (length args) 2)
           (string-append "(" (expr->tex (car args)) " - "
                          (expr->tex (cadr args)) ")"))
          (else                                  ; n-ary: keep it unambiguous
           (string-append "-(" (tex--string-join (map expr->tex args) ", ") ")")))))

(tex--register-special! 'card
  (lambda (args) (string-append "|" (expr->tex (car args)) "|")))

;; abs is a primitive head (number-systems.scm) and had no rule, so it rendered
;; \operatorname{abs}(x) -- the second defect on the rr-ms-dist slide.  Same
;; bars as CARD, which is the same idea one sort down.
(tex--register-special! 'abs
  (lambda (args) (string-append "\\lvert " (expr->tex (car args)) " \\rvert")))

;; Seg, not OS (the user, 2026-12-05, r82: "OS isn't defined anywhere").  ORD-SEGMENT
;; is primitive, so no Definitions entry explains it; the reader's Notation note does.
(tex--register-special! 'ord-segment
  (lambda (args)
    (string-append "\\mathrm{Seg}(" (expr->tex (car args)) ")")))

;; Number SETS with a parameter, in the blackboard font with the parameter as a
;; subscript (the user, 2026-12-08): ZP(p), the p-adic integers Z_p, is a set
;; (structure-library/qp-vocab.scm).  FP, QP and QP-FIELD are STRUCTURES: they print
;; with their tag after the index (*tex-indexed-structures*), and the carrier of FP(p)
;; or QP-FIELD(p) is the set F_p or Q_p.  Another arity prints as an application.
(define (tex--default-app head args)
  (string-append (tex--head->tex head) "("
                 (tex--string-join (map tex--app-arg->tex args) ", ") ")"))
(define (tex--subscripted-type head letter #!optional tag)
  (lambda (args)
    (cond
     ((not (= (length args) 1)) (tex--default-app head args))
     ;; QQ-PADIC(p), QQ-NV(f): \mathbb{Q}^{(p)}_{\mathrm{nf}}
     ((and (memq head *tex-indexed-superscript*) (not (default-object? tag)))
      (string-append "\\mathbb{" letter "}^{(" (tex--app-arg->tex (car args)) ")}_{\\mathrm{"
                     tag "}}"))
     (else
      (string-append "\\mathbb{" letter "}_{" (tex--app-arg->tex (car args))
                     (if (default-object? tag) "" (string-append ",\\mathrm{" tag "}"))
                     "}")))))
(tex--register-special! 'zp (tex--subscripted-type 'zp "Z"))
(for-each (lambda (e)
            (tex--register-special! (car e)
              (tex--subscripted-type (car e) (cadr e) (car (tex-indexed-structure-tag (car e))))))
          *tex-indexed-structures*)
;; The carrier of FP(p) is the set F_p, of QP-FIELD(p) the set Q_p; any other CARR
;; prints as an application.  (PTS(QP p) is the same set as CARR(QP-FIELD p) only by a
;; theorem, ccr-1-26-carrier, for p prime: it prints as an application.)
(tex--register-special! 'carr
  (lambda (args)
    (let ((a (and (= (length args) 1) (car args))))
      (cond ((and (pair? a) (= (length a) 2) (memq (car a) '(fp qp-field)))
             (string-append "\\mathbb{" (if (eq? (car a) 'fp) "F" "Q") "}_{"
                            (tex--app-arg->tex (cadr a)) "}"))
            (else (tex--default-app 'carr args))))))

;;; --- THE PRODUCT OF A FAMILY (FAMILY-SECTIONS, 2026-12-24; the user: "fibre(s)") -------------
;;; FAMILY-SECTIONS(m, h), the sections of the family h over m (mhb-vocab.scm: the functions z on m
;;; with z(x) in h(x)), is the product of the h(x), x in m, and prints so: \prod_{x \in m} h(x).
;;; The base m stays on the page (the template "\prod {$2}" dropped it).  The bound letter is the
;;; first of x y z t u v w that no symbol of m or h is named or printed as, so it captures nothing
;;; in the product.  FAMILY-SECTIONS(pts(s), FIBRE(s)) reads \prod_{x \in pts(s)} fibre(s)(x): FIBRE
;;; has no template (mhb-vocab.scm), so fibre(s)(x) is the plain application.
(define (tex--fresh-letter terms)
  (let* ((syms (let walk ((e terms) (acc '()))
                 (cond ((symbol? e) (cons e acc))
                       ((pair? e) (walk (cdr e) (walk (car e) acc)))
                       (else acc))))
         (shown (map tex--symbol->string syms)))
    (let loop ((pool '(x y z t u v w)))
      (cond ((null? pool) (generate-uninterned-symbol))
            ((or (memq (car pool) syms)
                 (assq (car pool) *tex-variable-names*)
                 (member (symbol->string (car pool)) shown))
             (loop (cdr pool)))
            (else (car pool))))))
(tex--register-special! 'family-sections
  (lambda (args)
    (if (not (= (length args) 2))
        (tex--default-app 'family-sections args)
        (let* ((m (car args)) (h (cadr args)) (x (tex--fresh-letter args)))
          (string-append "\\prod_{" (expr->tex x) " \\in " (tex--set->tex m) "} "
                         (expr->tex (list h x)))))))

;;; --- MATRICES (MATNOT, the user, 2026-12-10) ------------------------------
;;; MAT(m, n, S) is \mathrm{Mat}_{m \times n}(S).  MAT-RING(A, n), the ring 6-tuple, is
;;; \mathbb{M}_n(A); its carrier, MAT(n, n, CARR(A)) -- exactly that shape: the two
;;; dimensions the same term, the set CARR of something -- is plain M_n(A).  The rule of
;;; L^p: the structure gets the special font, the carrier is plain.
;;; A matrix written out, a LIST of LISTs with equal rows (at least one row of at least
;;; one entry), prints as \begin{pmatrix} a & b \\ c & d \end{pmatrix} ONLY in a matrix
;;; position: a matrix slot of a head in `*tex-matrix-slots*', the element side of IN
;;; whose set side is a matrix set (`tex--matrix-set?'), the other side of an = whose
;;; one side is a matrix-valued application (`*tex-matrix-valued*').  Everywhere else a
;;; list of lists keeps its brackets.  The position is passed DOWN as the fluid
;;; `*tex-matrix-position?*', bound #t around ONE argument and cleared by the first
;;; printer entry that sees it (`expr->tex', `tex--lines'), so it never reaches a subterm.

;;; head -> its matrix slots (1-based).  Read off the definitions: a parameter that the
;;; body reads by ENTRY / SIZE, multiplies by MATMUL or asserts IN MAT(...), and the heads
;;; built on those (DET, ADJ, MAT-POWER, ...).
(define *tex-matrix-slots*
  '((entry 1) (size 1)
    (matmul 2 3) (matadd 2 3) (matneg 2) (matscale 3)
    (mat-power 3) (mat-poly-eval 4) (krylov-mat 3 4) (zpoly-alg 3)
    (mat-map 4) (mat-act 3 4) (matact 2 3) (lincomb 3 4) (map-seq 3) (spans 3)
    (det 3) (adj 3) (minor 1) (sdet 4) (submat 1) (submatrix 1) (transpose 1) (block 1)
    (border 3) (snoc-col 1) (snoc-row 1) (col-of 1) (col-as-row 1)
    (char-mat 2) (cmat-re 2) (cmat-im 2) (cn-matact 2) (rn-matact 2) (rmat-inv 2)
    (gauss-phi-mat 3) (gauss-phi-cmat 3) (sqrt-det-h 2) (mat-lft 1)
    (mat-equiv 4 5) (elem-equiv 4 5) (col-equiv 3 4) (col-step-row 3)
    (is-invertible-mat 3) (is-diagonal 4) (smith-staircase 4) (is-column-step 4)
    (is-lower-triangular 3) (is-upper-triangular 3) (is-symmetric-mat 2)
    (is-orthogonal-mat 2) (is-hplus-mat 2) (is-hplus-diag 3 4) (is-irreducible-mat 3)
    (is-power-bounded-by 3) (is-mat-bound 4) (is-mat-close 4 5) (is-matrix-of 3 5)
    (is-fin-ext 5) (is-norm-data 4 5 6) (is-principal-sequence 4 5)))

;;; heads whose value is a matrix (the other side of an = with one of these is a matrix
;;; position)
(define *tex-matrix-valued*
  '(matmul matadd matneg matscale matof zeromat identmat matunit unitrow mat-power
    mat-poly-eval krylov-mat transpose block snoc-col snoc-row submat submatrix minor
    adj border char-mat cmat-re cmat-im rmat-inv rdiagmat diag-mat cc-matrix-of op-mat
    mult-mat mat-map))

(define *tex-matrix-position?* #f)

(define (tex--matrix-slot? head k)
  (let ((r (and (symbol? head) (assq head *tex-matrix-slots*))))
    (and r (memv k (cdr r)) #t)))

;; a set of matrices: MAT(...), MATRIX(S), CARR(MAT-RING(A, n))
(define (tex--matrix-set? s)
  (and (pair? s)
       (or (memq (car s) '(mat matrix))
           (and (eq? (car s) 'carr) (pair? (cdr s)) (pair? (cadr s))
                (eq? (car (cadr s)) 'mat-ring)))
       #t))

(define (tex--matrix-valued? x)
  (and (pair? x) (symbol? (car x)) (memq (car x) *tex-matrix-valued*) #t))

;; a list of >= 1 lists, each of >= 1 entries, all of one length
(define (tex--matrix-literal? a)
  (and (pair? a) (eq? (car a) 'list) (list? a) (pair? (cdr a))
       (every (lambda (r) (and (pair? r) (eq? (car r) 'list) (list? r) (pair? (cdr r))))
              (cdr a))
       (let ((n (length (cadr a))))
         (every (lambda (r) (= (length r) n)) (cdr a)))))

;; an entry sits in a cell, so it takes no parentheses of its own (as an argument)
(define (tex--pmatrix a)
  (string-append "\\begin{pmatrix} "
                 (tex--string-join
                  (map (lambda (row) (tex--string-join (map tex--app-arg->tex (cdr row)) " & "))
                       (cdr a))
                  " \\\\ ")
                 " \\end{pmatrix}"))

;; THUNK's printout with the term it prints in a matrix position when POS? is true
(define (tex--in-matrix-position pos? thunk)
  (if pos?
      (fluid-let ((*tex-matrix-position?* #t)) (thunk))
      (thunk)))

;; HEAD's arguments as an application prints them, a matrix slot in a matrix position
(define (tex--app-args->tex head args)
  (let loop ((as args) (k 1) (acc '()))
    (if (null? as)
        (reverse acc)
        (loop (cdr as) (+ k 1)
              (cons (tex--in-matrix-position (tex--matrix-slot? head k)
                                             (lambda () (tex--app-arg->tex (car as))))
                    acc)))))

;; For a relation (IN a S) or (= a b): which of the two sides stand in a matrix position.
(define (tex--relation-matrix-sides op args)
  (if (not (and (pair? args) (pair? (cdr args)) (null? (cddr args))))
      (list #f #f)
      (case op
        ((in) (list (tex--matrix-set? (cadr args)) #f))
        ((=)  (list (tex--matrix-valued? (cadr args)) (tex--matrix-valued? (car args))))
        (else (list #f #f)))))

(tex--register-special! 'mat
  (lambda (args)
    (if (not (= (length args) 3))
        (tex--default-app 'mat args)
        (let ((m (car args)) (n (cadr args)) (s (caddr args)))
          (if (and (equal? m n) (pair? s) (eq? (car s) 'carr) (= (length s) 2))
              ;; the carrier of MAT-RING(A, n): plain M_n(A)
              (string-append "M_{" (tex--app-arg->tex n) "}(" (tex--app-arg->tex (cadr s)) ")")
              (string-append "\\mathrm{Mat}_{" (expr->tex m) " \\times " (expr->tex n) "}("
                             (tex--app-arg->tex s) ")"))))))

(tex--register-special! 'mat-ring
  (lambda (args)
    (if (not (= (length args) 2))
        (tex--default-app 'mat-ring args)
        (string-append "\\mathbb{M}_{" (tex--app-arg->tex (cadr args)) "}("
                       (tex--app-arg->tex (car args)) ")"))))

;;; --- FUNCTION SPACES (FNSPACE, the user, 2026-12-10) ---------------------------
;;; BOLDSPACE (2026-12-15) replaces the first rule (bold structure, plain carrier):
;;;   \mathbf   every space of functions or of generalized functions: C(X), M^b(X), C^k(U),
;;;             C_c^\infty(U), S(R^n), H(U), E(U), H^s(R^n), L^p(X), ...  The structure and its set
;;;             of elements print the SAME bold name.  Bold asserts no topology, no completeness.
;;;   \mathcal  functions before they are identified almost everywhere: \mathcal{L}^p(X),
;;;             \mathcal{W}^{m,p}(U), \mathcal{H}^s (SCALE-SET), the set and the structure alike.  (The
;;;             notes' script K for the H^s elements supported in K is kept.)
;;; Where the two meet so that the reader could not tell them apart, see SET AND STRUCTURE below.
;;; A structure built ON a carrier given as an argument -- CC-FN-MODULE(u, v), the module of
;;; the functions v on u with the pointwise operations -- prints as that carrier does when
;;; the carrier's head is in *tex-space-sets*: CC-FN-MODULE(u, C(u)) is \mathbf{C}(u).
;;; Any other carrier (a variable, a head with no template) prints as an application.
;;; head -> the argument (1-based) that is the carrier
;; FNSPACE-2 (2026-12-11): RR-FN-SPACE(v), the real vector space of the functions v, the same way.
(define *tex-bold-carrier-slots* '((cc-fn-module . 2) (rr-fn-space . 1)))

(for-each
  (lambda (e)
    (let ((head (car e)) (k (cdr e)))
      (tex--register-special! head
        (lambda (args)
          (if (tex--space-module? (cons head args))
              (expr->tex (list-ref args (- k 1)))
              (tex--default-app head args))))))
  *tex-bold-carrier-slots*)

;;; --- SET AND STRUCTURE (BOLDSPACE, 2026-12-15) ------------------------------------
;;; A space and its set of elements print alike, so VEC(S) -- the set of a structure S that
;;; prints as a space -- is the bare name where a set is read as a set: the right side of
;;; IN and of SUBSET, the set of a binder, the two sides of A -> B (`tex--set->tex').  Elsewhere VEC(S) keeps its VEC.
;;; R^n is treated the same way: RN(n) and RN-MS(n) print \mathbb{R}^{n} as FUN(INTERVAL(1, n), RR) does.
;;;
;;; No formula may read "X = X" or "f in X iff f in X" because of it.  Once per printed
;;; formula `tex--space-forms' lists the terms that keep a distinguishing form:
;;;   VEC(S)            when a different set term of the formula prints as S does:  vec(S), in every position
;;;   CC-FN-MODULE(u,v) when a different structure of the formula prints alike:   an application
;;;   RN-MS(n)          as a whole side of an equation that has R^n on the other side:  rn-ms(n)
;;;   a set X           in an equation whose other side is a structure printed as X is:
;;;                     "the underlying set of X" (FUN(INTERVAL(1, n), RR) prints in full),
;;;                     except as the set of a binder or of IN
;;;   LP-FNS(n, u, 2)   when a CL2D-SET of the formula prints as it does (two definitions of one set of
;;;                     functions): \mathcal{L}^{2}_{\|\cdot\|_{2} < \infty}(u), the functions with finite 2-norm
;;; A new space head is added to ONE of these two tables, beside its template.
(define *tex-space-sets*
  '(bmeas ccont rcont cont-fns cont-cpt-fns ck-fns test-fns test-fns-rn cc-cont-fns cc-hol-fns
    ms-cc-cont-fns cc-fns c-omega-fns cb-smooth cbk-fns schwartz gen-functions sobolev-h sobolev-h-inf
    sobolev-h-supp sobolev-h-loc cn-entire-fns l2-class-functions
    cl2d-set l1-set l2-set linf-fns l2-linf-fns lp-fns l1-loc lp-loc sobolev-w scale-set
    lp-functions clp-functions lp-quotient clp-quotient))
(define *tex-space-structures*
  '(bmeas-space meas-algebra ccont-algebra ck-nvs cbk-space schwartz-space gen-module
    sobolev-h-space sobolev-h-supp-space h2-loc cn-entire-module
    cl2d-hilbert cl2-hilbert haar-l2 haar-l2d l2-omega sob-l2 scale-hs
    cl2d-module l2-space cl2-space
    lp-space clp-space lp-seminormed clp-seminormed
    rn rn-ms cn-ms))
;; the accessors that give the set of a structure
(define *tex-set-accessors* '(vec pts carr))

;; CC-FN-MODULE(u, v), RR-FN-SPACE(v) on a carrier that prints as a space
(define (tex--space-module? e)
  (let ((r (and (pair? e) (list? e) (assq (car e) *tex-bold-carrier-slots*))))
    (and r (> (length e) (cdr r))
         (let ((v (list-ref e (cdr r)))) (and (pair? v) (memq (car v) *tex-space-sets*) #t)))))
(define (tex--space-structure? e)
  (and (pair? e) (or (and (memq (car e) *tex-space-structures*) #t) (tex--space-module? e))))
(define (tex--space-set? e)
  (and (pair? e) (or (and (memq (car e) *tex-space-sets*) #t) (and (tex--rn-set->tex e) #t))))
;; (VEC S) with S a structure that prints as a space
(define (tex--space-carrier? e)
  (and (pair? e) (memq (car e) *tex-set-accessors*) (pair? (cdr e)) (null? (cddr e))
       (tex--space-structure? (cadr e))))

(define *tex-space-explicit* 'unset)     ; the terms that keep a distinguishing form, or 'unset
(define *tex-space-words?* #t)           ; #f while the set of a binder or of IN is printed

;; a set in a set position: the term to print there, and its print
(define (tex--set-term e)
  (if (and (tex--space-carrier? e)
           (not (and (pair? *tex-space-explicit*) (member e *tex-space-explicit*))))
      (cadr e)
      e))
(define (tex--set->tex e)
  (fluid-let ((*tex-space-words?* #f)) (expr->tex (tex--set-term e))))
;; the same for a printer of rows, given as a procedure of the term
(define (tex--set-rows e rows)
  (fluid-let ((*tex-space-words?* #f)) (rows (tex--set-term e))))

;; the distinguishing form of E, or #f when E prints as usual
;; LP-FNS beside a CL2D-SET that prints alike: the entry is (LP-MARK term), since a term alone means the forms above
(define (tex--lp-marked? e)
  (and (eq? (car e) 'lp-fns) (list? e) (= (length e) 4) (member (list 'lp-mark e) *tex-space-explicit*) #t))
(define (tex--lp-marked->tex e)
  (let ((p (expr->tex (cadddr e))))
    (string-append "\\mathcal{L}^{" p "}_{\\|\\cdot\\|_{" p "} < \\infty}(" (tex--measure-space-x (caddr e)) ")")))
(define (tex--lp-marks e)
  (let ((head? (lambda (h) (lambda (x) (eq? (car x) h)))))
    (if (and (tex--some-subterm? (head? 'lp-fns) e) (tex--some-subterm? (head? 'cl2d-set) e))
        (fluid-let ((*tex-space-explicit* '()) (*tex-space-words?* #f))
          (let ((squares (map expr->tex (tex--subterms (head? 'cl2d-set) e))))
            (map (lambda (x) (list 'lp-mark x))
                 (filter (lambda (x) (member (expr->tex x) squares)) (tex--subterms (head? 'lp-fns) e)))))
        '())))
(define (tex--space-form e)
  (if (and (symbol? (car e)) (tex--lp-marked? e))
      (tex--lp-marked->tex e)
      (tex--space-form-1 e)))
(define (tex--space-form-1 e)
  (and (symbol? (car e))
       (or (tex--space-set? e) (assq (car e) *tex-bold-carrier-slots*) (memq (car e) '(rn-ms cn-ms)))
       (member e *tex-space-explicit*)
       (cond ((not (tex--space-set? e)) (tex--default-app (car e) (cdr e)))
             ((not *tex-space-words?*) #f)
             ((eq? (car e) 'fun)
              (string-append "(" (tex--default-app 'interval (cdr (cadr e))) " \\to " (expr->tex (caddr e)) ")"))
             (else
              (string-append "\\text{the underlying set of }"
                             (fluid-let ((*tex-space-words?* #f)) (expr->tex e)))))))

(define (tex--with-space-forms e thunk)
  (if (eq? *tex-space-explicit* 'unset)
      (fluid-let ((*tex-space-explicit* (tex--space-forms e))) (thunk))
      (thunk)))

(define (tex--space-forms e)
  (append (tex--lp-marks e)
          (let ((f (and *tex-fold?* (tex--some-subterm? (lambda (x) (eq? (car x) 'lp-fns)) e) (tex--fold e))))
            (if (or (not f) (equal? f e)) '() (tex--lp-marks f)))
          (tex--space-forms-0 e)))
(define (tex--space-forms-0 e)
  (if (not (tex--some-subterm? tex--space-structure? e))
      '()
      (let ((f (and *tex-fold?* (tex--fold e))))       ; the specials see folded arguments
        (let ((a (tex--space-forms-1 e)))
          (if (or (not f) (equal? f e)) a (append a (tex--space-forms-1 f)))))))
(define (tex--some-subterm? p e)
  (and (pair? e)
       (or (p e)
           (let loop ((xs e)) (and (pair? xs) (or (tex--some-subterm? p (car xs)) (loop (cdr xs))))))))
;; the distinct subterms of E with property P
(define (tex--subterms p e)
  (let ((acc '()))
    (let walk ((e e))
      (if (pair? e)
          (begin
            (if (and (p e) (not (member e acc))) (set! acc (cons e acc)))
            (let loop ((xs e)) (if (pair? xs) (begin (walk (car xs)) (loop (cdr xs))))))))
    acc))
(define (tex--space-forms-1 e)
  (fluid-let ((*tex-space-explicit* '()) (*tex-space-words?* #f))
    (let* ((printed (lambda (ts) (map (lambda (t) (cons t (expr->tex t))) ts)))
           (sets (printed (tex--subterms tex--space-set? e)))
           (structures (printed (tex--subterms tex--space-structure? e)))
           (out '())
           (keep! (lambda (t) (if (not (member t out)) (set! out (cons t out)))))
           (alike? (lambda (s table)           ; another term of TABLE printed as S is
                     (any (lambda (r) (and (string=? (cdr r) (cdr s)) (not (equal? (car r) (car s))))) table))))
      (for-each (lambda (s)
                  (if (and (assq (car (car s)) *tex-bold-carrier-slots*) (alike? s structures))
                      (keep! (car s))))
                structures)
      (for-each (lambda (c)
                  (let ((s (assoc (cadr c) structures)))
                    (if (and s (alike? s sets)) (keep! c))))
                (tex--subterms tex--space-carrier? e))
      ;; an equation with a structure on one side
      (for-each
       (lambda (q)
         (for-each
          (lambda (side other)
            (let ((s (assoc side structures)))
              (if (and s (memq (car side) '(rn-ms cn-ms))
                       (tex--some-subterm? (lambda (x) (or (assoc x structures) (assoc x sets))) other))
                  (keep! side))
              (if s
                  (for-each (lambda (u)
                              (let ((r (assoc u sets))) (if (and r (string=? (cdr r) (cdr s))) (keep! u))))
                            (tex--subterms tex--space-set? other)))))
          (cdr q) (reverse (cdr q))))
       (tex--subterms (lambda (x) (and (memq (car x) '(= ==)) (list? x) (= (length x) 3))) e))
      out)))

;;; RN(n), the normed space, and RN-MS(n), its metric space (the sup norm): \mathbb{R}^{n}.
(for-each
  (lambda (head)
    (tex--register-special! head
      (lambda (args)
        (if (= (length args) 1)
            (string-append "\\mathbb{R}^{" (tex--app-arg->tex (car args)) "}")
            (tex--default-app head args)))))
  '(rn rn-ms))

;;; --- L^p-TYPE SPACES OF A MEASURE SPACE (FNSPACE-2, the user, 2026-12-11) -----------
;;; Each head below takes (X, A, mu, ...).  The rule of BMEAS: the sigma-algebra A never prints;
;;; X always prints; mu prints only in a statement where two of these terms have the same X
;;; and different measures (then every one of them in that statement shows its mu), decided
;;; once per printed term (*tex-measure-shown?*, bound by expr->tex / expr->tex-display).
;;; Script is the level of functions (equality a.e. as a setoid), bold the classes; the set
;;; and the structure print alike (BOLDSPACE, 2026-12-15).  Complex is the default; a real space carries
;;; \mathbb{R} as its last parameter (the user's L^p(X, A, mu, E), 2026-12-09), and a
;;; complexification of a real one the subscript \mathbb{C}.
;;;   CL2D-SET      \mathcal{L}^2(X)                        the square-integrable complex functions
;;;   CL2D-MODULE   \mathcal{L}^2(X)                        the same with the pointwise operations
;;;   CL2D-HILBERT  \mathbf{L}^2(X)                         the classes (FORM-QUOTIENT): L^2
;;;   L1-SET        \mathcal{L}^1(X, \mathbb{R})             the integrable real functions
;;;   L2-SET        \mathcal{L}^2(X, \mathbb{R})             the square-integrable real functions
;;;   L2-SPACE      \mathcal{L}^2(X, \mathbb{R})             the real semi-inner-product space on them
;;;   CL2-SPACE     \mathcal{L}^2(X, \mathbb{R})_{\mathbb{C}}  COMPLEXIFY(L2-SPACE)
;;;   CL2-HILBERT   \mathbf{L}^2(X, \mathbb{R})_{\mathbb{C}}  the complexified classes (l2c-vocab)
;;; X = FUN(INTERVAL(1, n), RR) prints \mathbb{R}^n here.
;;; head -> (letter exponent real? complexified?)
(define *tex-measure-spaces*
  '((cl2d-set     "\\mathcal{L}" "2" #f #f)
    (cl2d-module  "\\mathcal{L}" "2" #f #f)
    (cl2d-hilbert "\\mathbf{L}" "2" #f #f)
    (l1-set       "\\mathcal{L}" "1" #t #f)
    (l2-set       "\\mathcal{L}" "2" #t #f)
    (l2-space     "\\mathcal{L}" "2" #t #f)
    (cl2-space    "\\mathcal{L}" "2" #t #t)
    (cl2-hilbert  "\\mathbf{L}" "2" #t #t)))

(define (tex--measure-term? e)
  (and (pair? e) (list? e) (= (length e) 4) (assq (car e) *tex-measure-spaces*)))

;; (X mu) of a function-space term that takes part in the same-X clash, else #f.  The eight measure heads:
;; their second and fourth arguments.  L2-OMEGA(n, U) (LP-RN): the printed set U with the measure LEB-ON(n, U),
;; which prints as the third argument of a measure head does.
(define (tex--measure-occurrence e)
  (cond ((tex--measure-term? e) (list (cadr e) (cadddr e)))
        ((and (pair? e) (list? e) (eq? (car e) 'l2-omega) (= (length e) 3))
         (list (caddr e) (list 'leb-on (cadr e) (caddr e))))
        (else #f)))

;; #t when two measure-space terms in E have the same X and different measures
(define (tex--measure-clash? e)
  (let ((occ (let walk ((e e) (acc '()))
               (if (and (pair? e) (list? e))
                   (fold-left (lambda (a x) (walk x a))
                              (let ((o (tex--measure-occurrence e))) (if o (cons o acc) acc))
                              (cdr e))
                   acc))))
    (let loop ((os occ))
      (cond ((null? os) #f)
            ((any (lambda (o) (and (equal? (car o) (car (car os))) (not (equal? (cadr o) (cadr (car os))))))
                  (cdr os))
             #t)
            (else (loop (cdr os)))))))

(define (tex--measure-space-x x)
  (or (tex--rn-set->tex x) (tex--app-arg->tex x)))

(for-each
  (lambda (row)
    (let ((head (car row)) (letter (cadr row)) (ex (caddr row)) (real? (cadddr row)) (cx? (car (cddddr row))))
      (tex--register-special! head
        (lambda (args)
          (if (not (= (length args) 3))
              (tex--default-app head args)
              (string-append letter "^{" ex "}("
                             (tex--measure-space-x (car args))
                             (if (eq? *tex-measure-shown?* #t)
                                 (string-append ", " (tex--app-arg->tex (caddr args)))
                                 "")
                             (if real? ", \\mathbb{R}" "")
                             ")"
                             (if cx? "_{\\mathbb{C}}" "")))))))
  *tex-measure-spaces*)

;;; LP-RN: LEB-ON(n, U) prints its set by the R^n rule (it has no template in its vocabulary file).
(tex--register-special! 'leb-on
  (lambda (args)
    (if (not (= (length args) 2))
        (tex--default-app 'leb-on args)
        (string-append (tex--head->tex 'leb-on) "(" (tex--app-arg->tex (car args)) ", "
                       (tex--measure-space-x (cadr args)) ")"))))

;;; L2-OMEGA(n, U) in a statement where it meets another measure head on the same X (the clash rule):
;;; the measure prints, as it does for the eight heads, as LEB-ON(n, U).
(define (tex--l2-omega-with-measure args)
  (string-append "\\mathbf{L}^{2}(" (tex--measure-space-x (cadr args)) ", "
                 (expr->tex (list 'leb-on (car args) (cadr args))) ")"))

;;; --- WHAT THE PRINTED X STANDS FOR (LP-NOTE, the user, 2026-12-11) -------------------
;;; The user accepted the X-only printing ON ONE CONDITION: the readout says that X stands for
;;; the measure space (X, A, mu).  The terms keep every argument; only the printer hides some.
;;; This table lists EVERY function-space head whose TeX hides the sigma-algebra or the
;;; measure, and what is hidden; the proof reader's measure-space note
;;; (proof-reader--measure-note) reads it.  A new such head is added HERE, beside its TeX.
;;; Row: (head arity kind shown set sigma measure); $k is the k-th argument.
;;;   kind measure     A hidden; mu hidden unless *tex-measure-shown?* (the 8 heads above)
;;;   kind measurable  a measurable space (X, A): A hidden, no measure (M^b)
;;;   kind fixed       the measure space is fixed by the definition, not an argument
;;;   kind extend      as fixed; the functions live on an open U of R^n and are measured
;;;                    once extended by 0 to R^n (ZERO-EXTEND in the bodies)
;;; shown = the argument the space prints with; set / sigma / measure = the measure space.
(define *tex-measure-space-readings*
  '((cl2d-set     3 measure    $1 $1 $2 $3)
    (cl2d-module  3 measure    $1 $1 $2 $3)
    (cl2d-hilbert 3 measure    $1 $1 $2 $3)
    (l1-set       3 measure    $1 $1 $2 $3)
    (l2-set       3 measure    $1 $1 $2 $3)
    (l2-space     3 measure    $1 $1 $2 $3)
    (cl2-space    3 measure    $1 $1 $2 $3)
    (cl2-hilbert  3 measure    $1 $1 $2 $3)
    (bmeas        2 measurable $1 $1 $2 #f)
    (meas-algebra 2 measurable $1 $1 $2 #f)
    (bmeas-space  2 measurable $1 $1 $2 #f)
    (haar-l2d     1 fixed      $1 (pts (metric-group-ms $1)) (borel-sets (metric-group-ms $1)) (haar-measure $1))
    (haar-l2      1 fixed      $1 (pts (metric-group-ms $1)) (borel-sets (metric-group-ms $1)) (haar-measure $1))
    (l2-omega     2 fixed      $2 (fun (interval 1 $1) rr) (borel-sets (rn-ms $1)) (leb-on $1 $2))
    (lp-fns       3 extend     $2 $2 (borel-sets (rn-ms $1)) (leb $1))
    (l1-loc       2 extend     $2 $2 (borel-sets (rn-ms $1)) (leb $1))
    (lp-loc       3 extend     $2 $2 (borel-sets (rn-ms $1)) (leb $1))
    (sobolev-w    4 extend     $2 $2 (borel-sets (rn-ms $1)) (leb $1))))

;; E a term -> its row when E is an application of a listed head at the row's arity, else #f
(define (tex-measure-space-reading e)
  (and (pair? e) (list? e) (symbol? (car e))
       (let ((r (assq (car e) *tex-measure-space-readings*)))
         (and r (= (length (cdr e)) (cadr r)) r))))

;; a row's template instantiated at the arguments ARGS ($k -> the k-th argument)
(define (tex-measure-space-instantiate tpl args)
  (cond ((and (symbol? tpl) (assq tpl '(($1 . 1) ($2 . 2) ($3 . 3) ($4 . 4))))
         => (lambda (p) (list-ref args (- (cdr p) 1))))
        ((pair? tpl) (map (lambda (t) (tex-measure-space-instantiate t args)) tpl))
        (else tpl)))

;; the set of a measure space as the spaces print it (FUN(INTERVAL(1, n), RR) is R^n)
(define (tex-measure-space-set->tex x) (tex--measure-space-x x))

;; (A \cup B) only for the binary form; any other arity -- the catalog's variadic
;; (UNION (RESTVAR AS)) in union-decompose, which took cadr of () -- prints as an application
(tex--register-special! 'union
  (lambda (args)
    (if (not (= (length args) 2))
        (tex--default-app 'union args)
        (string-append "(" (expr->tex (car args)) " \\cup "
                       (expr->tex (cadr args)) ")"))))

(tex--register-special! 'intersection
  (lambda (args)
    (if (not (= (length args) 2))
        (tex--default-app 'intersection args)
        (string-append "(" (expr->tex (car args)) " \\cap "
                       (expr->tex (cadr args)) ")"))))

(tex--register-special! 'pair
  (lambda (args)
    (cond
      ;; (PAIR x x) -- singleton {x}
      ((and (pair? (cdr args)) (equal? (car args) (cadr args)))
       (string-append "\\{" (expr->tex (car args)) "\\}"))
      (else
       (string-append "\\{" (expr->tex (car args)) ", "
                      (expr->tex (cadr args)) "\\}")))))

(tex--register-special! 'list
  ;; [a, b, c], as the manual says lists read in input AND output (the user, 2026-11-13: the
  ;; angle brackets are wanted for inner products, <x, y>_H; they were \\langle .. \\rangle before)
  (lambda (args)
    ;; "{[}", not "[": after a line break "\\\\" a bare "[" is read as its optional
    ;; dimension (library book, 2026-11-13: "Illegal unit of measure" at "\\\\ [2, 1] \\in ...").
    (string-append "{[}"
                   (tex--string-join (map expr->tex args) ", ")
                   "]")))

(tex--register-special! 'fun
  (lambda (args)
    (cond
      ((tex--rn-set->tex (cons 'fun args)) => (lambda (s) s))
      ((= (length args) 2)
       (string-append "(" (tex--set->tex (car args)) " \\to "
                      (tex--set->tex (cadr args)) ")"))
      (else
       (string-append "\\mathrm{Fun}("
                      (tex--string-join (map expr->tex args) ", ")
                      ")")))))

(tex--register-special! 'cartesian
  ;; every factor: (cartesian A B C) is A x B x C (an n-ary relation's typing,
  ;; ORDERED-GEOMETRY's btw).  The binary output is unchanged.
  (lambda (args)
    (string-append "(" (tex--string-join (map expr->tex args) " \\times ") ")")))

(tex--register-special! 'bijection
  (lambda (args)
    (string-append "\\mathrm{Bij}(" (expr->tex (car args)) ", "
                   (expr->tex (cadr args)) ")")))

(tex--register-special! 'inverse-bij
  (lambda (args)
    (string-append "{" (expr->tex (car args)) "}^{-1}")))

(tex--register-special! 'succ
  (lambda (args)
    (if *tex-arith-prefix?*         ; statement mode: prefix, no infix "+"
        (string-append "\\operatorname{succ}(" (expr->tex (car args)) ")")
        (string-append "(" (expr->tex (car args)) " + 1)"))))

(tex--register-special! 'succ_ord
  (lambda (args)
    (string-append "(" (expr->tex (car args)) " + 1)")))

(tex--register-special! 'if
  (lambda (args)
    (string-append "\\left(\\text{if }" (expr->tex (car args))
                   "\\text{ then }" (expr->tex (cadr args))
                   "\\text{ else }" (expr->tex (caddr args))
                   "\\right)")))

(tex--register-special! 'vnb-lambda
  ;; (VNB-LAMBDA bspec A body) -- the domain is part of the term, so it is part
  ;; of the rendering: \lambda v \in A.\; body.
  (lambda (args)
    (string-append "(\\lambda " (expr->tex (car args))
                   " \\in " (tex--set->tex (cadr args)) ".\\; "
                   (expr->tex (caddr args)) ")")))

(tex--register-special! 'sep
  (lambda (args)
    ;; (SEP x A phi)  ->  {x in A : phi}
    (cond
      ((= (length args) 3)
       (string-append "\\{" (expr->tex (car args)) " \\in "
                      (tex--set->tex (cadr args)) " : "
                      (expr->tex (caddr args)) "\\}"))
      (else
       (string-append "\\mathrm{Sep}("
                      (tex--string-join (map expr->tex args) ", ") ")")))))

(tex--register-special! 'choice
  (lambda (args)
    (string-append "\\varepsilon(" (expr->tex (car args)) ")")))

(tex--register-special! 'iota
  ;; (IOTA v P): the unique v such that P -- the body was dropped until 2026-10-05
  ;; (CARD's definition read "|a| := iota(alpha)" in a with-defs printout).
  (lambda (args)
    (if (and (pair? args) (pair? (cdr args)))
        (string-append "(\\iota\\, " (expr->tex (car args)) ".\\;" (expr->tex (cadr args)) ")")
        (string-append "\\iota(" (expr->tex (car args)) ")"))))

(tex--register-special! 'inf-subsets
  (lambda (args)
    (string-append "\\mathrm{Inf}(" (expr->tex (car args)) ")")))

;;; --- multi-line (display) rendering ----------------------------------
;;;
;;; expr->tex puts everything on one line, which makes deeply-nested
;;; structure laws (e.g. Euclidean division-with-remainder) render far
;;; wider than a window.  expr->tex-display breaks at the top-level
;;; logical skeleton -- a run of quantifiers, an implication, or a top
;;; conjunction/disjunction -- emitting one indented row per piece inside
;;; a left-aligned array.  Leaves below that skeleton stay inline (via
;;; expr->tex), so the breaking is shallow and predictable.

(define (tex--ind n)
  (let loop ((k n) (s "")) (if (<= k 0) s (loop (- k 1) (string-append "\\quad " s)))))

;;; If E begins with a quantifier (typed or plain), return
;;; (cons "prefix-tex" body-expr); else #f.
(define (tex--quant-step e)
  (let ((run (tex--quant-run e)))
    (and run
         (cons (string-append (car run) (tex--string-join (cadr run) ", ") ".")
               (caddr run)))))

;;; A conjunction/disjunction whose one-line render is at most this many
;;; TeX characters stays on a single row; longer ones break across rows.
(define tex--inline-threshold 100)
;;; Source length under which a whole formula is kept on one row by `tex--lines'.
;;; Smaller than the inline threshold: TeX source overstates printed width, but a
;;; row of quantifiers plus body is wider than a bare conjunct.
(define tex--short-row 80)

;;; BOOK MODE (BOOK-BREAK, 2026-12-09; the user, 2026-12-08: "teaching the book's printer
;;; to break long statements, as the proof reader already does").  The library book and
;;; the major-theorems list print each statement in a box that is SHRUNK to the text width
;;; when it is wider (\vnbstmt), and their definitions in an equation* that is not: on the
;;; 2026-12-09 baseline 2315 statements were shrunk (263 below half size) and 303
;;; definition displays ran into the margin (the worst by 5218 pt).  The rows the breaker
;;; below left wide were (a) every row of 80 to 100 glyphs, which the thresholds above let
;;; through, and (b) shapes it never broke: an arithmetic chain, ==, a negation, a list
;;; literal, a set former, an if-then-else, an iota.  While `*tex-break-wide?*' is true
;;; (bound by the book and major-theorems writers only) the thresholds become ONE row
;;; budget, `tex--wide-cols' glyphs of visible width INCLUDING the row's indent, and those
;;; shapes break too (`tex--wide-rows').  While it is false, which is everywhere else (the
;;; proof reader, display-proof, the Focus panel), every decision below is the one it was.
(define *tex-break-wide?* #f)
;;; ~4.9 pt per glyph of visible width in 11 pt display math (measured on the book,
;;; median of 4880 one-row statements), so 80 glyphs is about 390 pt of a 470 pt line.
(define tex--wide-cols 80)
(define (tex--short? e ind)
  (if *tex-break-wide?*
      (<= (+ (tex--width e) (* 2 ind)) tex--wide-cols)
      (<= (tex--width e) tex--short-row)))
(define (tex--over? e ind)
  (if *tex-break-wide?*
      (> (+ (tex--width e) (* 2 ind)) tex--wide-cols)
      (> (tex--width e) tex--inline-threshold)))

;; THE WIDTH OF A FORMULA, for the row-breaking decisions below (2026-10-04, the
;; user's notes-58: "flatten formulas as much as possible", one line for
;; one(r) = add(r)(sum(r, comb-kk(r, x, y, 0), 0), comb-kk(r, x, y, 0)(0))).
;; The TeX SOURCE is the wrong ruler: \operatorname{comb\text{-}kk} is 29
;; characters for seven glyphs, so a one-line equation was broken at `='.  The
;; plain printed form (what the REPL shows) is about the typeset width in
;; characters, and that is what the thresholds were written for.
;; 2026-12-04 (the user, on disc-automorphism-rotation: "too many linebreaks in
;; formulas"): the plain printed form is the wrong ruler too.  It spells the
;; variables as the proof script names them (`dar-phi_', `gouz_'), while the page
;; shows them renamed for display (*tex-variable-names*: phi, z), so a 40-glyph
;; equation measured 90 and was broken at `='.  The ruler is now the VISIBLE width
;; of the TeX that is printed: markup (\operatorname{..}, braces, ^, _) counts
;; nothing, a command (\varphi) one glyph, a relation or connective with its
;; spacing three.
(define (tex--visible-width s)
  (let ((n (string-length s)))
    (let loop ((i 0) (w 0))
      (if (>= i n)
          w
          (let ((c (string-ref s i)))
            (cond
             ((char=? c #\\)
              (let scan ((j (+ i 1)))
                (if (and (< j n) (char-alphabetic? (string-ref s j)))
                    (scan (+ j 1))
                    (if (= j (+ i 1))
                        ;; \; \{ \} \_ count one glyph; \, \! \\ none
                        (loop (min n (+ j 1))
                              (+ w (if (and (< j n) (memv (string-ref s j) '(#\; #\{ #\} #\_ #\% #\&))) 1 0)))
                        (let ((name (substring s (+ i 1) j)))
                          (loop j (+ w (cond ((member name '("operatorname" "mathrm" "mathbb" "mathcal" "mathbf"
                                                             "mathit" "mathsf" "text" "texttt" "emph" "left" "right"
                                                             "bigl" "bigr" "Bigl" "Bigr" "displaystyle"))
                                              0)
                                             ((string=? name "quad") 2)
                                             ((string=? name "qquad") 4)
                                             ((member name '("Rightarrow" "Leftrightarrow" "leq" "geq" "subseteq"
                                                             "subset" "in" "notin" "wedge" "vee" "to" "times" "cdot"
                                                             "neq" "simeq" "mapsto" "equiv" "circ"))
                                              3)
                                             (else 1)))))))))
             ((memv c '(#\{ #\} #\space #\^ #\_ #\$ #\newline)) (loop (+ i 1) w))
             ((memv c '(#\= #\< #\> #\+)) (loop (+ i 1) (+ w 3)))
             (else (loop (+ i 1) (+ w 1)))))))))
(define (tex--width e) (tex--visible-width (expr->tex e)))

;;; Flatten a right- or left-nested run of the same operator OP.
(define (tex--flatten-op op e)
  (if (and (pair? e) (eq? (car e) op))
      (apply append (map (lambda (x) (tex--flatten-op op x)) (cdr e)))
      (list e)))

;;; Append SUFFIX to the final string in the non-empty list ROWS.
(define (tex--suffix-last rows suffix)
  (if (null? (cdr rows))
      (list (string-append (car rows) suffix))
      (cons (car rows) (tex--suffix-last (cdr rows) suffix))))

;;; Relations at whose top level a long formula breaks (LHS row, then a
;;; row beginning with the relation symbol).
(define *tex-relation-ops* '(= < <= > >= in subset))

;;; A plain function application (f a b c) -- NOT a quantifier, connective,
;;; relation, infix binop, specially-rendered operator, or a head that declared
;;; its own TeX template.  These are the terms whose argument list we wrap
;;; across rows when they are too wide.
;;;
;;; That last exclusion is easy to forget and was missing until 2026-08-10: this
;;; predicate is the gate on the "long application" branch of tex--lines, which
;;; renders `head(' ITSELF and so never reaches expr->tex's head dispatch.  A
;;; declared head therefore rendered correctly everywhere EXCEPT at the top of a
;;; formula too wide to sit on one line -- which is exactly where a proposition
;;; statement is.  `==' was the specimen: (== a b) gave `(a \simeq b)', while
;;; rr-ms-dist's statement, the same head over wider arguments, still gave
;;; \operatorname{==}(...).  Any table this predicate does not consult is a
;;; rendering rule with a hole in it at full width.
(define (tex--breakable-app? e)
  (and (pair? e)
       (not (tex--quant-step e))
       (not (memq (car e) '(implies and or)))
       (not (memq (car e) *tex-relation-ops*))
       (not (assq (car e) *tex-binop-table*))
       (not (assq (car e) *tex-special-table*))
       (not (let ((entry (operator-ref (car e)))) (and entry (operator-tex entry))))))

;;; Drop the leading indent (tex--ind ind) known to prefix ROW.
(define (tex--drop-ind row ind)
  (let ((n (string-length (tex--ind ind))))
    (if (>= (string-length row) n) (substring row n (string-length row)) row)))

;;; The relation-symbol row(s): RHS rendered at IND, with "relsym\; " spliced
;;; in after the indent of the first RHS row.
(define (tex--rel-rows relsym rhs ind)
  (let ((rl (tex--lines rhs ind)))
    (cons (string-append (tex--ind ind) relsym "\\; " (tex--drop-ind (car rl) ind))
          (cdr rl))))

;;; A rough ON-PAGE width proxy for E, computed from the s-expression (not the
;;; TeX, whose \operatorname{...} markup wildly overcounts).  Used to pack short
;;; arguments onto a shared row instead of giving each its own line.
(define (tex--flat-len e)
  (cond ((number? e) (string-length (number->string e)))
        ((symbol? e) (max 1 (string-length (symbol->string e))))
        ((string? e) (+ 2 (string-length e)))
        ((pair? e)
         (let ((n (length (cdr e))))
           (+ (tex--flat-len (car e)) 2                 ; head + ( )
              (apply + (map tex--flat-len (cdr e)))      ; arguments
              (* 2 (max 0 (- n 1))))))                   ; ", " separators
        (else 4)))

;;; Approximate visual width available on a wrapped row: page columns minus the
;;; indent already consumed (each \quad ~ 2 columns).
(define tex--row-cols 72)
(define (tex--row-avail ind)
  (max 24 (- (if *tex-break-wide?* tex--wide-cols tex--row-cols) (* 2 ind))))

;;; Wrap an application's argument list.  Short single-line arguments are PACKED
;;; greedily onto shared rows (up to the row width); an argument that is itself
;;; wide breaks onto its own multi-row block via tex--lines.  Every argument is
;;; comma-suffixed except the last, which carries the closing ')'.
(define (tex--arg-rows args ind #!optional close head)
  (let ((prefix (tex--ind ind)) (avail (tex--row-avail ind)))
    (let loop ((as args) (k 1) (cur #f) (curw 0) (out '()))
      (if (null? as)
          (reverse (if cur (cons (string-append prefix cur) out) out))
          (let* ((a (car as)) (last? (null? (cdr as)))
                 (suffix (if last? (if (default-object? close) ")" close) ","))
                 ;; a matrix slot of HEAD is a matrix position (MATNOT)
                 (pos? (and (not (default-object? head)) (tex--matrix-slot? head k)))
                 (str (tex--in-matrix-position pos? (lambda () (tex--app-arg->tex a))))
                 (w (tex--visible-width str)))
            (if (and (tex--over? a ind) (not (and pos? (tex--matrix-literal? a))))
                ;; wide argument: flush the current row, emit its own block
                (let* ((blk (tex--suffix-last (tex--lines a ind) suffix))
                       (out1 (if cur (cons (string-append prefix cur) out) out)))
                  (loop (cdr as) (+ k 1) #f 0 (append (reverse blk) out1)))
                ;; short argument: pack onto the current row if it fits
                (let ((piece (string-append str suffix)))
                  (if (and cur (> (+ curw 2 w) avail))
                      (loop (cdr as) (+ k 1) piece w (cons (string-append prefix cur) out))
                      (loop (cdr as) (+ k 1)
                            (if cur (string-append cur " " piece) piece)
                            (+ curw (if cur 2 0) w) out)))))))))

;;; Render E as a list of indented TeX row-strings, breaking at the
;;; logical skeleton -- and, when a piece is still wider than the inline
;;; threshold, at a top-level relation, a lambda body, or an application's
;;; argument list (keeping prefix notation).  IND = current indent depth.
(define (tex--lines e ind)
  (let ((qs (and (not *tex-matrix-position?*) (tex--quant-step e))))
    (cond
      ;; a matrix position (MATNOT): a matrix written out is one row, a pmatrix; the
      ;; position ends here either way
      (*tex-matrix-position?*
       (fluid-let ((*tex-matrix-position?* #f))
         (if (tex--matrix-literal? e)
             (list (string-append (tex--ind ind) (tex--pmatrix e)))
             (tex--lines e ind))))
      ;; A formula that fits on one row stays on one row (2026-09-21): a short
      ;; curried implication used to be set one antecedent per row,
      ;;   0 < a =>  /  0 < b =>  /  0 < a b,
      ;; whatever its length.
      ((tex--short? e ind)
       (list (string-append (tex--ind ind) (expr->tex-top e))))
      ;; book mode: a quantifier run too wide for one row, its binders packed into rows
      ((and *tex-break-wide?* qs (tex--quant-wide-rows e ind))
       => (lambda (rows) rows))
      ;; a maximal run of quantifiers collapses onto one row
      (qs
       (let loop ((step qs) (parts '()))
         (let ((next (tex--quant-step (cdr step))))
           (if next
               (loop next (cons (car step) parts))
               (let ((prefixes (reverse (cons (car step) parts))))
                 (if (and *tex-break-wide?* (pair? (cdr prefixes))
                          (> (+ (tex--visible-width (tex--string-join prefixes " ")) (* 2 ind))
                             tex--wide-cols))
                     ;; book mode: a prefix too wide for one row, one quantifier run a row
                     (append (map (lambda (p) (string-append (tex--ind ind) p)) prefixes)
                             (tex--lines (cdr step) (+ ind 1)))
                     (cons (string-append (tex--ind ind) (tex--string-join prefixes " "))
                           (tex--lines (cdr step) (+ ind 1)))))))))
      ;; implication: antecedent + => , consequent on the next (indented) row
      ;; A LONG antecedent is broken like any other formula (2026-09-21: it used to
      ;; be set on ONE row whatever its length -- an eleven-conjunct hypothesis made
      ;; a row of 1300 characters, and the major-theorems list shrank the whole
      ;; statement to fit it).
      ((and (pair? e) (eq? (car e) 'implies) (= (length e) 3))
       ;; A CURRIED chain  A => (B => (C => D))  keeps its antecedents at ONE
       ;; indentation and indents only the final consequent (2026-09-21: each `=>'
       ;; used to add a level, and a ten-hypothesis theorem became a staircase).
       (let* ((ante (expr->tex (cadr e)))
              (conseq (caddr e))
              (chain? (and (pair? conseq) (eq? (car conseq) 'implies) (= (length conseq) 3)))
              (cind (if chain? ind (+ ind 1))))
         (if (not (tex--over? (cadr e) ind))
             (cons (string-append (tex--ind ind) ante " \\Rightarrow ")
                   (tex--lines conseq cind))
             (append (tex--suffix-last (tex--lines (cadr e) ind) " \\Rightarrow")
                     (tex--lines conseq cind)))))
      ;; iff: LHS row(s), then a row beginning with <=> and the RHS rows (2026-10-05:
      ;; a long `iff' was set on ONE row whatever its length, and a definition's
      ;; iff ran off the page in a with-defs printout).
      ((and (pair? e) (eq? (car e) 'iff) (= (length e) 3)
            (tex--over? e ind))
       (append (tex--lines (cadr e) ind)
               (tex--rel-rows "\\Leftrightarrow" (caddr e) ind)))
      ;; and/or: keep short ones inline; break long ones into one operand
      ;; block per (flattened) conjunct, connective trailing all but the last
      ((and (pair? e) (memq (car e) '(and or)) (>= (length e) 2))
       (let ((inline (expr->tex e)))
         (if (not (tex--over? e ind))
             (list (string-append (tex--ind ind) inline))
             (let ((conn (if (eq? (car e) 'and) " \\wedge" " \\vee")))
               (let loop ((ps (tex--flatten-op (car e) e)) (out '()))
                 (if (null? ps)
                     out
                     (let ((rows (if (and *tex-break-wide?* (pair? (car ps))
                                          (memq (caar ps) '(and or implies iff))
                                          (not (eq? (caar ps) (car e))))
                                     ;; book mode: an OR among ANDs (or the reverse, or an
                                     ;; implication) keeps its parentheses on its rows; the
                                     ;; reader's rows dropped them, and `a = 1 \wedge' over
                                     ;; `b = 2 \vee' reads either way
                                     (tex--connective-operand-rows (car ps) ind)
                                     (tex--lines (car ps) ind))))
                       (loop (cdr ps)
                             (append out (if (null? (cdr ps))
                                             rows
                                             (tex--suffix-last rows conn)))))))))))
      ;; top-level relation: LHS block, then a row per RHS starting with the
      ;; relation symbol.  Short ones stay inline.
      ((and (pair? e) (memq (car e) *tex-relation-ops*) (= (length e) 3)
            (tex--over? e ind))
       (fluid-let ((*tex-fold?* (and *tex-fold?* (not (tex--fold-collapses? e))))
                   (*tex-arith-flat?* (and *tex-arith-flat?* (not (tex--flat-collapses? e)))))
         ;; IN / = with a side in a matrix position (MATNOT)
         (let ((pos (tex--relation-matrix-sides (car e) (cdr e))))
           (append (tex--in-matrix-position (car pos) (lambda () (tex--lines (cadr e) ind)))
                   (tex--in-matrix-position (cadr pos)
                     (lambda ()
                       (let ((rows (lambda (s)
                                     (tex--rel-rows (string-trim (cdr (assq (car e) *tex-binop-table*))) s ind))))
                         (if (memq (car e) '(in subset))
                             (tex--set-rows (caddr e) rows)
                             (rows (caddr e))))))))))
      ;; long lambda: "(\lambda v.\;" on this row, body indented, ')' trailing.
      ((and (pair? e) (eq? (car e) 'vnb-lambda) (= (length e) 4)
            (tex--over? e ind))
       (if (and *tex-break-wide?* (tex--over? (caddr e) (+ ind 2)))
           ;; book mode: a domain too wide for the row gets rows of its own
           (append (list (string-append (tex--ind ind) "(\\lambda " (expr->tex (cadr e)) " \\in"))
                   (tex--suffix-last (tex--set-rows (caddr e) (lambda (s) (tex--lines s (+ ind 2)))) ".\\;")
                   (tex--suffix-last (tex--lines (cadddr e) (+ ind 1)) ")"))
           (cons (string-append (tex--ind ind) "(\\lambda " (expr->tex (cadr e))
                                " \\in " (tex--set->tex (caddr e)) ".\\;")
                 (tex--suffix-last (tex--lines (cadddr e) (+ ind 1)) ")"))))
      ;; long application: "head(" merged onto the first argument row (so a short
      ;; leading arg like sum(r, ... stays with the head), remaining args packed.
      ;; book mode: an application whose HEAD is itself a wide term (an applied
      ;; lambda, a beta-redex left for display): the head's rows, then the arguments
      ((and *tex-break-wide?* (pair? e) (pair? (car e)) (tex--breakable-app? e)
            (tex--over? e ind) (tex--over? (car e) ind))
       (let ((hrows (tex--lines (car e) ind))
             (inline (string-append "(" (tex--string-join (map tex--app-arg->tex (cdr e)) ", ") ")")))
         (if (<= (+ (tex--visible-width (string-append (car (last-pair hrows)) inline))) tex--wide-cols)
             (tex--suffix-last hrows inline)
             (append (tex--suffix-last hrows "(") (tex--arg-rows (cdr e) (+ ind 1))))))
      ((and (tex--breakable-app? e)
            (tex--over? e ind))
       (let ((rows (tex--arg-rows (cdr e) (+ ind 1) ")" (car e)))
             (head (string-append (tex--ind ind) (tex--head->tex (car e)) "(")))
         (if (null? rows)
             (list (string-append head ")"))
             (tex--head-rows head rows (+ ind 1)))))
      ;; book mode only: the shapes above do not cover (tex--wide-rows)
      ((and *tex-break-wide?* (tex--over? e ind) (tex--wide-rows e ind))
       => (lambda (rows) rows))
      (else (list (string-append (tex--ind ind) (expr->tex-top e)))))))

;;; --- book mode: the further shapes (only while *tex-break-wide?*) ----
;;; Each returns the rows of E at indent IND, or #f to leave E on one row.  Each
;;; recurses through `tex--lines' on PROPER subterms only.  A head that declared its
;;; own TeX template (notation!) or prints prefix in statement mode is left alone,
;;; as `tex--breakable-app?' leaves it, except `==', whose template is ($1 \simeq $2).

;; LEAD spliced in after the indent of the first row of ROWS (all at IND).
(define (tex--lead-rows lead rows ind)
  (cons (string-append (tex--ind ind) lead (tex--drop-ind (car rows) ind)) (cdr rows)))
;; An operand of an infix chain: its rows, in parentheses when it is itself an infix
;; term (expr->tex-top would drop them, and a + b inside a product must keep them).
(define (tex--operand-rows a ind)
  (if (tex--short? a ind)
      (list (string-append (tex--ind ind) (expr->tex a)))
      (let ((rows (tex--lines a ind)))
        (if (and (pair? a) (assq (car a) *tex-binop-table*))
            (tex--suffix-last (tex--lead-rows "(" rows ind) ")")
            rows))))
;; HEAD (a row string ending in "(" or "{[}") merged onto the first of ROWS (at IND),
;; as the application clause always did; in book mode only when the merged row fits,
;; else HEAD stands alone above its arguments (a chain of one-argument heads
;; f(g(h(... used to pile onto one row whatever its width).
(define (tex--head-rows head rows ind)
  (let ((merged (string-append head (tex--drop-ind (car rows) ind))))
    (if (and *tex-break-wide?* (> (tex--visible-width merged) tex--wide-cols))
        (cons head rows)
        (cons merged (cdr rows)))))
;; (PREFIX . SUFFIX) when TMPL is PREFIX $1 SUFFIX, $1 once, both parts brace-balanced
(define (tex--template-wrap tmpl)
  (let ((i (string-search-forward "$1" tmpl 0)))
    (and i
         (let ((pre (substring tmpl 0 i)) (suf (substring tmpl (+ i 2) (string-length tmpl))))
           (and (not (string-search-forward "$" pre 0)) (not (string-search-forward "$" suf 0))
                (tex--balanced? pre) (tex--balanced? suf)
                ;; a \left / \right pair cannot be split across rows
                (not (string-search-forward "\\left" tmpl 0))
                (not (string-search-forward "\\right" tmpl 0))
                (cons pre suf))))))
(define (tex--balanced? s)
  (let loop ((i 0) (d 0))
    (cond ((>= i (string-length s)) (= d 0))
          ((char=? (string-ref s i) #\\) (loop (+ i 2) d))
          ((char=? (string-ref s i) #\{) (loop (+ i 1) (+ d 1)))
          ((char=? (string-ref s i) #\}) (and (> d 0) (loop (+ i 1) (- d 1))))
          (else (loop (+ i 1) d)))))
;; HEAD when the notation template TMPL is exactly HEAD($1, $2, ..., $N), else #f
(define (tex--template-app-head tmpl n)
  (and (>= n 1)
       (let* ((tail (string-append
                     "("
                     (tex--string-join (map (lambda (k) (string-append "$" (number->string k)))
                                            (iota n 1))
                                       ", ")
                     ")"))
              (lt (string-length tail)) (lm (string-length tmpl)))
         (and (> lm lt)
              (string=? (substring tmpl (- lm lt) lm) tail)
              (let ((head (substring tmpl 0 (- lm lt))))
                (and (not (string-search-forward "$" head 0)) head))))))
;; A run of quantifiers none of whose prefixes may be wider than the row: each run on
;; rows of its own, its binders packed greedily (continuation rows two \quad in), then
;; the body one \quad in.  #f when every run's prefix fits (the plain clause handles it).
(define (tex--quant-wide-rows e ind)
  (let loop ((x e) (runs '()))
    (let ((run (tex--quant-run x)))
      (if run
          (loop (caddr run) (cons run runs))
          (let* ((runs (reverse runs))
                 (prefix (lambda (r) (string-append (car r) (tex--string-join (cadr r) ", ") "."))))
            (and (pair? runs)
                 (> (+ (apply max (map (lambda (r) (tex--visible-width (prefix r))) runs)) (* 2 ind))
                    tex--wide-cols)
                 (append (apply append (map (lambda (r) (tex--binder-rows (car r) (cadr r) ind)) runs))
                         (tex--lines x (+ ind 1)))))))))
(define (tex--binder-rows head bs ind)
  (let ((avail (tex--row-avail ind)))
    (let loop ((bs (cdr bs)) (cur (string-append head (car bs))) (rind ind) (out '()))
      (if (null? bs)
          (reverse (cons (string-append (tex--ind rind) cur ".") out))
          (let ((next (string-append cur ", " (car bs))))
            (if (<= (+ (tex--visible-width next) (* 2 (- rind ind))) avail)
                (loop (cdr bs) next rind out)
                (loop (cdr bs) (car bs) (+ ind 2)
                      (cons (string-append (tex--ind rind) cur ",") out))))))))
;; a connective operand of another connective, parenthesised whether on one row or many
(define (tex--connective-operand-rows a ind)
  (if (tex--short? a ind)
      (list (string-append (tex--ind ind) (expr->tex a)))
      (tex--suffix-last (tex--lead-rows "(" (tex--lines a ind) ind) ")")))
;; (a SEP b SEP c), one operand block per row, SEP trailing all but the last
(define (tex--chain-rows sep args ind)
  (let loop ((as args) (out '()))
    (if (null? as)
        (tex--suffix-last (tex--lead-rows "(" out ind) ")")
        (let ((rows (tex--operand-rows (car as) ind)))
          (loop (cdr as)
                (append out (if (null? (cdr as)) rows
                                (tex--suffix-last rows (string-append " " sep)))))))))
(define (tex--wide-rows e ind)
  (and (pair? e) (list? e) (symbol? (car e))
       (let ((op (car e)) (args (cdr e))
             (templated? (let ((en (operator-ref (car e)))) (and en (operator-tex en)))))
         (cond
          ;; a == b: LHS rows, then a row beginning with \simeq, as a relation
          ((and (eq? op '==) (= (length args) 2))
           (fluid-let ((*tex-fold?* (and *tex-fold?* (not (tex--fold-collapses? e))))
                   (*tex-arith-flat?* (and *tex-arith-flat?* (not (tex--flat-collapses? e)))))
             (append (tex--lines (car args) ind)
                     (tex--rel-rows "\\simeq" (cadr args) ind))))
          ;; a template that is an application in all but name, HEAD($1, ..., $n)
          ((and templated? (tex--template-app-head templated? (length args)))
           => (lambda (head)
                (let ((rows (tex--arg-rows args (+ ind 1)))
                      (h (string-append (tex--ind ind) head "(")))
                  (if (null? rows)
                      (list (string-append h ")"))
                      (tex--head-rows h rows (+ ind 1))))))
          ;; a one-argument template PREFIX $1 SUFFIX whose two parts are brace-balanced
          ;; (\lVert $1 \rVert, \lvert $1 \rvert): the argument's rows between them
          ((and templated? (= (length args) 1) (tex--template-wrap templated?))
           => (lambda (ps)
                ;; TEX-WIDTH: a prefix that ends in a WORD (\exp $1) printed its argument's own
                ;; parentheses; the rows of a binary operation drop them, so they are put back
                ;; (\exp \pi t - z read as (\exp \pi t) - z)
                (let* ((a (car args))
                       (pre (string-trim-right (car ps)))
                       (word? (and (> (string-length pre) 0)
                                   (char-alphabetic? (string-ref pre (- (string-length pre) 1)))))
                       (op? (and (pair? a) (or (assq (car a) *tex-binop-table*)
                                               (and (eq? (car a) '-) (= (length a) 3))
                                               (tex--sumlike? a) (tex--prodlike? a))))
                       (rows (tex--lines a ind)))
                  (tex--suffix-last
                   (tex--lead-rows (car ps) (if (and word? op?)
                                                (tex--suffix-last (tex--lead-rows "(" rows ind) ")")
                                                rows)
                                   ind)
                   (cdr ps)))))
          (templated? #f)
          ((and *tex-arith-prefix?* (assq op *tex-arith-prefix-head*)) #f)
          ;; TEX-WIDTH: a flat sum or product (the reader's printouts), packed
          ((and *tex-arith-flat?* (tex--arith-node? (tex--flat-fold e)))
           (tex--flat-rows (tex--flat-fold e) ind))
          ;; an arithmetic chain (a + b + c), one operand block per row, the
          ;; operator trailing all but the last; only where the numeral fold
          ;; leaves the term as it is
          ((and (memq op '(+ binplus * bintimes)) (>= (length args) 2)
                (let ((f (if *tex-fold?* (tex--fold e) e)))
                  (and (pair? f) (eq? (car f) op) (= (length f) (length e)))))
           ;; the operands as the inline printer shows them: after the numeral fold
           (tex--chain-rows (string-trim (cdr (assq op *tex-binop-table*)))
                            (cdr (if *tex-fold?* (tex--fold e) e)) ind))
          ;; a - b (the special's two-argument form; unary and n-ary minus stay)
          ((and (eq? op '-) (= (length args) 2)
                (let ((f (if *tex-fold?* (tex--fold e) e)))
                  (and (pair? f) (eq? (car f) '-) (= (length f) 3))))
           (tex--chain-rows "-" (cdr (if *tex-fold?* (tex--fold e) e)) ind))
          ;; -a (the special's one-argument form)
          ((and (eq? op '-) (= (length args) 1))
           (tex--lead-rows "-" (tex--operand-rows (car args) ind) ind))
          ;; \varepsilon(S), the choice special
          ((and (eq? op 'choice) (= (length args) 1))
           (tex--suffix-last (tex--lead-rows "\\varepsilon(" (tex--lines (car args) ind) ind) ")"))
          ;; A \times B \times C, A \to B (the specials cartesian and fun)
          ((and (eq? op 'cartesian) (>= (length args) 2))
           (tex--chain-rows "\\times" args ind))
          ((and (eq? op 'fun) (= (length args) 2) (not (tex--rn-set->tex e)))
           (fluid-let ((*tex-space-words?* #f))
             (tex--chain-rows "\\to" (map tex--set-term args) ind)))
          ;; A \cup B, A \cap B (the specials of the two-argument forms)
          ((and (memq op '(union intersection)) (= (length args) 2))
           (tex--chain-rows (if (eq? op 'union) "\\cup" "\\cap") args ind))
          ((and (eq? op 'not) (= (length args) 1))
           (tex--lead-rows "\\neg " (tex--operand-rows (car args) ind) ind))
          ;; a list literal: "{[}" on the first element's row, the elements packed
          ((and (eq? op 'list) (pair? args))
           (tex--head-rows (string-append (tex--ind ind) "{[}")
                           (tex--arg-rows args (+ ind 1) "]") (+ ind 1)))
          ;; {x \in A : body}, the body indented under it
          ((and (eq? op 'sep) (= (length args) 3))
           (cons (string-append (tex--ind ind) "\\{" (expr->tex (car args)) " \\in "
                                (tex--set->tex (cadr args)) " :")
                 (tex--suffix-last (tex--lines (caddr args) (+ ind 1)) "\\}")))
          ;; (if C then A else B), each part on its own row(s)
          ((and (eq? op 'if) (= (length args) 3))
           (append (tex--lead-rows "(\\text{if } " (tex--lines (car args) ind) ind)
                   (tex--lead-rows "\\text{then } " (tex--lines (cadr args) (+ ind 1)) (+ ind 1))
                   (tex--suffix-last
                    (tex--lead-rows "\\text{else } " (tex--lines (caddr args) (+ ind 1)) (+ ind 1))
                    ")")))
          ;; (\iota v.\; body)
          ((and (eq? op 'iota) (= (length args) 2))
           (cons (string-append (tex--ind ind) "(\\iota\\, " (expr->tex (car args)) ".\\;")
                 (tex--suffix-last (tex--lines (cadr args) (+ ind 1)) ")")))
          (else #f)))))

;;; TEX-WIDTH (2026-12-12): THE ROWS OF A FLAT SUM OR PRODUCT (book mode, while
;;; `*tex-arith-flat?*').  The operands are PACKED onto rows of the row budget, the
;;; operator LEADING each continuation row (+, -, \cdot), continuation rows one \quad in;
;;; an operand wider than its row is broken in turn (a parenthesised sum inside, an
;;; application's arguments, a template's argument).  F is already folded.
(define (tex--flat-pieces f)
  ;; ((LEAD . (KIND . TERM)) ...): KIND plain | paren (parenthesised) | neg (a leading -x)
  ;; | (pow . K)
  (cond ((tex--sumlike? f)
         (let loop ((ts (tex--sum-terms f)) (first? #t) (acc '()))
           (if (null? ts) (reverse acc)
               (let* ((sign (caar ts)) (t (cdar ts))
                      (lead (cond ((and first? (eq? sign '+)) "") ((eq? sign '+) "+ ")
                                  (first? "-") (else "- ")))
                      (kind (cond ((tex--sumlike? t) 'paren)
                                  ((tex--unary-minus? t) (if (and first? (eq? sign '+)) 'plain 'paren))
                                  (else 'plain))))
                 (loop (cdr ts) #f (cons (cons lead (cons kind t)) acc))))))
        ((tex--prodlike? f)
         (let loop ((fs (tex--prod-factors f)) (first? #t) (acc '()))
           (if (null? fs) (reverse acc)
               (let* ((x (caar fs)) (k (cdar fs))
                      (kind (cond ((> k 1) (cons 'pow k))
                                  ((tex--sumlike? x) 'paren)
                                  ((tex--unary-minus? x) (if first? 'plain 'paren))
                                  (else 'plain))))
                 (loop (cdr fs) #f (cons (cons (if first? "" "\\cdot ") (cons kind x)) acc))))))
        (else (list (cons "" (cons 'plain f))))))
(define (tex--flat-piece-tex p)
  (let ((lead (car p)) (kind (cadr p)) (t (cddr p)))
    (string-append lead
                   (cond ((pair? kind) (tex--power-tex t (cdr kind) (string-null? lead)))
                         ((eq? kind 'paren) (string-append "(" (tex--arith-bare t) ")"))
                         (else (tex--arith-bare t))))))
;; the rows of one piece at IND
(define (tex--flat-piece-rows p ind)
  (let* ((lead (car p)) (kind (cadr p)) (t (cddr p))
         (inner (lambda (x) (if (tex--arith-node? x) (tex--flat-rows x ind) (tex--lines x ind))))
         (rows (cond ((pair? kind)
                      (tex--suffix-last (tex--lead-rows "(" (inner t) ind) (string-append ")^{" (number->string (cdr kind)) "}")))
                     ((eq? kind 'paren) (tex--suffix-last (tex--lead-rows "(" (inner t) ind) ")"))
                     (else (inner t)))))
    (if (string-null? lead) rows (tex--lead-rows lead rows ind))))
(define (tex--flat-rows f ind)
  (if (tex--unary-minus? f)
      (tex--lead-rows "-" (let ((x (cadr f)))
                            (if (tex--sumlike? x)
                                (tex--suffix-last (tex--lead-rows "(" (tex--flat-rows x ind) ind) ")")
                                (if (tex--arith-node? x) (tex--flat-rows x ind) (tex--lines x ind))))
                      ind)
      (let loop ((ps (tex--flat-pieces f)) (cur #f) (curw 0) (out '()))
        ;; CUR is the open row's text (no indent); it is the first row when OUT is empty
        (let* ((cind (if (null? out) ind (+ ind 1)))
               (out1 (if cur (cons (string-append (tex--ind cind) cur) out) out)))
          (if (null? ps)
              (reverse out1)
              (let* ((s (tex--flat-piece-tex (car ps))) (w (tex--visible-width s))
                     (nind (if (null? out1) ind (+ ind 1))))
                (cond
                 ;; fits on the open row
                 ((and cur (<= (+ curw 1 w) (tex--row-avail cind)))
                  (loop (cdr ps) (string-append cur " " s) (+ curw 1 w) out))
                 ;; opens a row of its own
                 ((<= w (tex--row-avail nind))
                  (loop (cdr ps) s w out1))
                 ;; wider than a row: its own rows
                 (else
                  (loop (cdr ps) #f 0 (append (reverse (tex--flat-piece-rows (car ps) nind)) out1))))))))))

;;; Public: render E, breaking long formulas across rows.  A single-row
;;; result is returned bare (no array) so short formulas are unaffected.
;;; A formula standing on its own (a whole display, or one row of it) does not
;;; need the parentheses the binop renderer puts around every relation and
;;; connective: (u \subseteq C) reads u \subseteq C (notes-59, 2026-10-05).  Only
;;; the OUTERMOST pair goes, and only when it encloses the whole string.
(define (tex--strip-outer-parens str)
  (let ((n (string-length str)))
    (if (and (> n 1) (char=? (string-ref str 0) #\() (char=? (string-ref str (- n 1)) #\)))
        (let loop ((i 1) (depth 1))      ; does the first paren close only at the end?
          (cond ((>= i (- n 1)) (substring str 1 (- n 1)))
                ((char=? (string-ref str i) #\() (loop (+ i 1) (+ depth 1)))
                ((char=? (string-ref str i) #\))
                 (if (= depth 1) str (loop (+ i 1) (- depth 1))))
                (else (loop (+ i 1) depth))))
        str)))
(define (expr->tex-top e)
  (let ((str (expr->tex e)))
    (if (or (and (pair? e) (assq (car e) *tex-binop-table*))
            ;; TEX-WIDTH: a flat a - b standing alone sheds them too
            (and *tex-arith-flat?* (tex--sumlike? e)))
        (tex--strip-outer-parens str)
        str)))

(define (expr->tex-display e)
  (fluid-let ((*tex-measure-shown?* (if (eq? *tex-measure-shown?* 'unset) (tex--measure-clash? e) *tex-measure-shown?*)))
    (tex--with-space-forms e (lambda () (expr->tex-display-1 e)))))
(define (expr->tex-display-1 e)
  (let ((lines (tex--lines e 0)))
    (if (null? (cdr lines))
        (car lines)
        (string-append "\\begin{array}{@{}l@{}} "
                       (tex--string-join lines " \\\\ ")
                       " \\end{array}"))))

;;; TEX-WIDTH (2026-12-12): A DISPLAY THAT FITS THE LINE IT LANDS ON.  The printer cannot
;;; know how wide that line is (a step list nests one label column per claim), so while
;;; `*tex-display-fit?*' is true (the reader's printouts) a display is written as the
;;; display it always was, followed by the book-mode breakings at row budgets of
;;; `tex--fit-budgets' glyphs, and TeX keeps the FIRST that fits the display's width
;;; (\vnbtry, in the reader's preamble: proof-reader.scm).  A formula that fits prints exactly
;;; as before.  When even the narrowest breaking is too wide (one unbreakable piece), it is
;;; scaled down to the width (\vnbshrink) rather than run into the margin.
(define *tex-display-fit?* #f)
(define tex--fit-budgets '(84 66 50 38 28))
;; a formula at most this many glyphs wide fits any line the reader prints on: no alternatives
(define tex--fit-min 32)
(define (expr->tex-display-fit e)
  (let ((first (expr->tex-display e)))
    (if (or (not *tex-display-fit?*) (<= (tex--width e) tex--fit-min))
        first
        (let* ((alts (fluid-let ((*tex-measure-shown?* (if (eq? *tex-measure-shown?* 'unset)
                                                           (tex--measure-clash? e)
                                                           *tex-measure-shown?*)))
                       (map (lambda (cols)
                              (fluid-let ((*tex-break-wide?* #t) (tex--wide-cols cols))
                                (tex--with-space-forms e (lambda () (expr->tex-display-1 e)))))
                            tex--fit-budgets)))
               (chain (let loop ((as alts) (acc (list first)))
                        (cond ((null? as) (reverse acc))
                              ((string=? (car as) (car acc)) (loop (cdr as) acc))
                              (else (loop (cdr as) (cons (car as) acc))))))
               (rchain (reverse chain)))
          (fold-left (lambda (inner alt) (string-append "\\vnbtry{" alt "}{" inner "}"))
                     (string-append "\\vnbshrink{" (car rchain) "}")
                     (cdr rchain))))))

;;; --- document wrapper -----------------------------------------------

(define (formula-tex-document body-tex name)
  (string-append
    "\\documentclass[border=12pt]{standalone}\n"
    "\\usepackage{amsmath, amssymb}\n"
    "\\usepackage[utf8]{inputenc}\n"
    (tex--preamble-macros)
    "\\begin{document}\n"
    "% PSS / theorem name: " name "\n"
    "$\\displaystyle\n"
    body-tex "\n"
    "$\n"
    "\\end{document}\n"))

;;; Look up NAME, with an IS-<NAME> fallback for structure section names
;;; (so e.g. `(formula-tex 'ring)' renders the `is-ring' defining axiom).
;;; Uses hash-table-ref/default directly because `lookup-theorem' throws
;;; on miss -- here we need the silent #f-or-formula form.
;;; Returns (cons resolved-name formula) or #f if nothing matches.
(define (tex--resolve-name name)
  (let ((direct (hash-table-ref/default *theorem-table* name #f)))
    (cond
      (direct (cons name direct))
      (else
       (let* ((is-name (symbol-append 'is- name))
              (is-form (hash-table-ref/default *theorem-table* is-name #f)))
         (cond
           (is-form (cons is-name is-form))
           (else #f)))))))

;;; Produce the standalone-document string for NAME, or throw if it
;;; isn't a known theorem / PSS entry / structure predicate.  Does NOT
;;; touch the filesystem -- safe to call before opening a file.
(define (formula-tex name)
  (let ((r (tex--resolve-name name)))
    (cond
      ((not r)
       (error "tex-output: no such theorem / PSS / IS-X entry" name))
      (else
       (formula-tex-document (expr->tex (cdr r)) (symbol->string (car r)))))))

;;; Write the document to PATH (overwrites).  Returns PATH on success.
;;; The document is built FIRST (so a lookup failure leaves no file
;;; behind for pdflatex to choke on).
(define (write-formula-tex name path)
  (let ((doc (formula-tex name)))      ; throws here on missing name -- safe
    (with-output-to-file path
      (lambda () (display doc)))
    path))

;;; --- live focused-sequent TeX (for the Emacs Focus inline-PNG toggle) ---
;;;
;;; Unlike formula-tex (which renders a NAMED catalog entry), this renders
;;; the FOCUSED sequent of a live proof state PS -- its assumptions and goal
;;; -- as LaTeX MATH strings (no document wrapper; Emacs' vnb-tex--render-one
;;; supplies $\displaystyle ... $ and dvipng).  Output is a Scheme plist that
;;; Emacs `read' consumes directly:
;;;
;;;   (status open count N assumptions ("tex" ...) goal "tex")
;;;   (status done)        ; proof complete
;;;   (status none)        ; no proof in progress
;;;
;;; expr->tex-display breaks long formulas across array rows, which renders
;;; fine inside the displaystyle math dvipng wraps each string in.
(define (sequent-tex-plist ps)
  (cond
    ((not ps)          (list 'status 'none))
    ((proof-done? ps)  (list 'status 'done))
    (else
     (let* ((sqn  (proof-state-focus ps))
            (asms (sequent-node-assumptions sqn))
            (goal (sequent-node-assertion sqn))
            (open (proof-open-goals ps)))
       (list 'status 'open
             'count  (length open)
             'assumptions
               (map (lambda (w) (expr->tex-display (wff-formula w))) asms)
             'goal   (expr->tex-display (wff-formula goal)))))))

;;; Write the focused-sequent plist for the current proof state *ps* to PATH
;;; (overwrites).  `write' escapes the TeX strings as Scheme/Elisp-readable
;;; string literals.  Returns PATH.
(define (write-sequent-tex path)
  (with-output-to-file path
    (lambda () (write (sequent-tex-plist *ps*)) (newline)))
  path)
