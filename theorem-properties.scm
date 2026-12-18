;;; theorem-properties.scm -- THE PROPERTY LIST OF THEOREM NAMES (USER 12-11).
;;;
;;; Reads theorem-properties.sexp (hand-kept; format and the closed type list are in its
;;; header) into a table  name -> alist of fields, and gives it
;;;
;;;   (theorem-properties NAME)          -> the field alist, ((type "lemma") (alternate-names "A" ..) ..), or #f
;;;   (theorem-type NAME)                -> a string, or #f
;;;   (theorem-alternate-names NAME)     -> a list of strings (maybe empty)
;;;   (theorem-lookup-keys NAME)         -> a list of strings (maybe empty)
;;;   (theorem-lookup STRING)            -> the entry names matching STRING, best first
;;;   (theorem-properties-check!)        -> the load-end check (run-load-end!)
;;;   (theorem-properties-reload!)       -> re-read the file (an edit needs no reload of anything else)
;;;
;;; The file is in NO certificate key: nothing here re-proves anything.  A missing or empty
;;; file is zero entries.  Search is substring, case-insensitive and accent-insensitive
;;; (Latin-1 accents, the German sharp s, combining marks); ranking: 0 an alternate name equal
;;; to the pattern, 1 the theorem name contains it, 2 an alternate name contains it, 3 a lookup
;;; key contains it.  Only names that have an entry are searched.  Pure ASCII source: the
;;; accented letters are character codes, accented input is data.

(define *theorem-property-types* '("theorem" "proposition" "lemma" "corollary" "observation"))
(define *theorem-property-fields* '(type alternate-names lookup-keys by))
(define *theorem-properties-path* "theorem-properties.sexp")
(define *theorem-properties* (make-strong-eqv-hash-table))   ; name -> field alist
(define *theorem-properties-order* '())                      ; names in file order
(define *theorem-properties-problems* '())                   ; (kind name text), kind = error | duplicate
(define *theorem-properties-unknown* '())                    ; (name field)
(define *theorem-properties-loaded?* #f)

(define (theorem-properties--file)
  (string-append *prover-dir* *theorem-properties-path*))

;;; --- folding ----------------------------------------------------------

;;; U+00E0 .. U+00FF after downcasing, as strings.
(define *tp--latin1-fold*
  (vector "a" "a" "a" "a" "a" "a" "ae" "c" "e" "e" "e" "e" "i" "i" "i" "i"
          "d" "n" "o" "o" "o" "o" "o" ""   "o" "u" "u" "u" "u" "y" "th" "y"))

(define (theorem-fold-string s)
  (let loop ((cs (string->list (string-downcase s))) (acc '()))
    (if (null? cs)
        (list->string (reverse acc))
        (let ((code (char->integer (car cs))))
          (cond ((and (>= code #x300) (<= code #x36f)) (loop (cdr cs) acc))   ; combining mark
                ((= code #xdf) (loop (cdr cs) (cons #\s (cons #\s acc))))      ; sharp s
                ((and (>= code #xe0) (<= code #xff) (not (= code #xf7)))
                 (loop (cdr cs)
                       (append (reverse (string->list (vector-ref *tp--latin1-fold* (- code #xe0))))
                               acc)))
                (#t (loop (cdr cs) (cons (car cs) acc))))))))

(define (tp--contains? folded-pat folded-s)
  (and (string-search-forward folded-pat folded-s 0) #t))

;;; --- the reader and the validator --------------------------------------

(define (tp--read-forms path)
  ;; (values forms unreadable?)  A reader error is one problem, not a crash.
  (call-with-current-continuation
   (lambda (k)
     (with-exception-handler
      (lambda (e) (k (list 'unreadable)))
      (lambda ()
        (call-with-input-file path
          (lambda (p)
            (let loop ((acc '()))
              (let ((f (read p)))
                (if (eof-object? f) (reverse acc) (loop (cons f acc))))))))))))

(define (tp--string-list? l) (and (list? l) (every string? l)))

(define (tp--field-problem f)
  ;; #f when the field is well formed, else a string.
  (cond ((not (and (pair? f) (symbol? (car f)) (list? f))) "a field is not (NAME ...)")
        ((eq? (car f) 'type)
         (cond ((not (and (pair? (cdr f)) (null? (cddr f)) (string? (cadr f))))
                "type wants exactly one string")
               ((not (member (cadr f) *theorem-property-types*))
                (string-append "type " (cadr f) " is outside the closed list"))
               (#t #f)))
        ((memq (car f) '(alternate-names lookup-keys))
         (if (tp--string-list? (cdr f)) #f
             (string-append (symbol->string (car f)) " wants strings")))
        ((eq? (car f) 'by)
         (if (and (pair? (cdr f)) (null? (cddr f)) (symbol? (cadr f))) #f "by wants one symbol"))
        (#t #f)))

(define (theorem-properties-reload! #!optional path)
  (let ((path (if (default-object? path) (theorem-properties--file) path)))
    (hash-table-clear! *theorem-properties*)
    (set! *theorem-properties-order* '())
    (set! *theorem-properties-problems* '())
    (set! *theorem-properties-unknown* '())
    (set! *theorem-properties-loaded?* #t)
    (let ((forms (if (file-exists? path) (tp--read-forms path) '())))
      (if (equal? forms '(unreadable))
          (set! *theorem-properties-problems*
                (list (list 'error #f "the file cannot be read (unbalanced or malformed text)")))
          (for-each
           (lambda (form)
             (cond
              ((not (and (pair? form) (eq? (car form) 'theorem) (list? form)
                         (pair? (cdr form)) (symbol? (cadr form))))
               (set! *theorem-properties-problems*
                     (append *theorem-properties-problems*
                             (list (list 'error #f "an entry is not (theorem NAME field ...)")))))
              (#t
               (let* ((name (cadr form)) (fields (cddr form))
                      (bad (let loop ((fs fields))
                             (cond ((null? fs) #f)
                                   ((tp--field-problem (car fs)) => (lambda (m) m))
                                   (#t (loop (cdr fs))))))
                      (dupf (let loop ((fs fields) (seen '()))
                              (cond ((null? fs) #f)
                                    ((and (pair? (car fs)) (memq (caar fs) seen)) (caar fs))
                                    ((pair? (car fs)) (loop (cdr fs) (cons (caar fs) seen)))
                                    (#t (loop (cdr fs) seen))))))
                 (cond
                  (bad (set! *theorem-properties-problems*
                             (append *theorem-properties-problems* (list (list 'error name bad)))))
                  (dupf (set! *theorem-properties-problems*
                              (append *theorem-properties-problems*
                                      (list (list 'error name
                                                  (string-append "field " (symbol->string dupf)
                                                                 " appears twice"))))))
                  ((hash-table-ref/default *theorem-properties* name #f)
                   (set! *theorem-properties-problems*
                         (append *theorem-properties-problems*
                                 (list (list 'duplicate name "a second entry for this name")))))
                  (#t
                   (for-each
                    (lambda (f)
                      (if (not (memq (car f) *theorem-property-fields*))
                          (set! *theorem-properties-unknown*
                                (append *theorem-properties-unknown* (list (list name (car f)))))))
                    fields)
                   (hash-table-set! *theorem-properties* name fields)
                   (set! *theorem-properties-order*
                         (append *theorem-properties-order* (list name)))))))))
           forms)))
    (length *theorem-properties-order*)))

(define (tp--ensure!)
  (if (not *theorem-properties-loaded?*) (theorem-properties-reload!)))

;;; --- accessors ----------------------------------------------------------

(define (theorem-properties name)
  (tp--ensure!)
  (hash-table-ref/default *theorem-properties* name #f))

(define (tp--field name key)
  (let ((p (theorem-properties name)))
    (and p (let ((f (assq key p))) f))))

(define (theorem-type name)
  (let ((f (tp--field name 'type))) (and f (cadr f))))

(define (theorem-alternate-names name)
  (let ((f (tp--field name 'alternate-names))) (if f (cdr f) '())))

(define (theorem-lookup-keys name)
  (let ((f (tp--field name 'lookup-keys))) (if f (cdr f) '())))

(define (theorem-property-names)
  (tp--ensure!)
  *theorem-properties-order*)

;;; --- headings (LABELS-2, 2026-12-13) -------------------------------------
;;; What a heading shows: the entry's type and its FIRST alternate name that is not a notes
;;; citation.  A citation is "<document title> <ref>" ("Compact groups 1.9", "Operadores
;;; Exercise 3.17", "Topological vector spaces A.6"): the title is one of the sixteen below
;;; and the last word holds a digit.
;;;
;;;   (theorem-heading-word NAME)   -> "Theorem" (the type, capitalised), or #f without an entry
;;;   (theorem-display-name NAME)   -> "Haar's theorem", or #f (no entry, or only citations)

(define *tp--citation-titles*
  '("Algebraic numbers" "Banach algebras" "CCR" "Calculus" "Compact groups" "Complex analysis"
    "Construction of measures" "Fourier integrals" "Functional analysis" "Galois theory"
    "Linear algebra" "Operadores" "Strand spaces" "Topological vector spaces"))

(define (tp--last-space s)
  (let loop ((i (- (string-length s) 1)))
    (cond ((< i 0) #f)
          ((char=? (string-ref s i) #\space) i)
          (#t (loop (- i 1))))))

(define (tp--citation? s)
  (let ((i (tp--last-space s)))
    (and i
         (let* ((tok (string-tail s (+ i 1)))
                (head (string-head s i))
                (hn (string-length head))
                (head (if (and (> hn 9) (string=? (string-tail head (- hn 9)) " Exercise"))
                          (string-head head (- hn 9))
                          head)))
           (and (any char-numeric? (string->list tok))
                (every (lambda (c) (or (char-alphabetic? c) (char-numeric? c) (memv c '(#\. #\( #\)))))
                       (string->list tok))
                (member head *tp--citation-titles*)
                #t)))))

(define (theorem-display-name name)
  (let loop ((l (theorem-alternate-names name)))
    (cond ((null? l) #f)
          ((tp--citation? (car l)) (loop (cdr l)))
          (#t (car l)))))

(define (theorem-heading-word name)
  (let ((ty (theorem-type name)))
    (and ty (> (string-length ty) 0)
         (string-append (string (char-upcase (string-ref ty 0))) (string-tail ty 1)))))

;;; --- search --------------------------------------------------------------

(define (tp--rank name folded-pat)
  ;; best rank of NAME for the pattern, or #f
  (let ((alts (map theorem-fold-string (theorem-alternate-names name)))
        (keys (map theorem-fold-string (theorem-lookup-keys name))))
    (cond ((member folded-pat alts) 0)
          ((tp--contains? folded-pat (theorem-fold-string (symbol->string name))) 1)
          ((any (lambda (a) (tp--contains? folded-pat a)) alts) 2)
          ((any (lambda (k) (tp--contains? folded-pat k)) keys) 3)
          (#t #f))))

(define (theorem-lookup string)
  (tp--ensure!)
  (let ((pat (theorem-fold-string (if (symbol? string) (symbol->string string) string))))
    (if (string-null? pat)
        '()
        (let ((hits (let loop ((ns *theorem-properties-order*) (acc '()))
                      (if (null? ns) acc
                          (let ((r (tp--rank (car ns) pat)))
                            (loop (cdr ns) (if r (cons (cons r (car ns)) acc) acc)))))))
          (map cdr
               (sort hits
                     (lambda (a b)
                       (or (< (car a) (car b))
                           (and (= (car a) (car b))
                                (string<? (symbol->string (cdr a)) (symbol->string (cdr b))))))))))))

;;; --- the check -------------------------------------------------------------

;;; (theorem-properties-check! [path [installed? [fatal?]]]) -> (entries stale unknown problems)
;;; PATH defaults to the tree's file; INSTALLED? to "is a key of *theorem-table*"; FATAL? to
;;; "not under VNB_KEEP_GOING".  Stale and unknown fields WARN; a bad type, a malformed entry
;;; and a duplicate are errors: they are listed, the summary line is printed, then the load stops.
(define (theorem-properties-check! #!optional path installed? fatal?)
  (let* ((installed? (if (default-object? installed?)
                         (lambda (n) (hash-table-ref/default *theorem-table* n #f))
                         installed?))
         (fatal? (if (default-object? fatal?) (not *vnb-keep-going?*) fatal?)))
    (theorem-properties-reload! (if (default-object? path) (theorem-properties--file) path))
    (let* ((names *theorem-properties-order*)
           (stale (filter (lambda (n) (not (installed? n))) names))
           (unknown *theorem-properties-unknown*)
           (problems *theorem-properties-problems*))
      (for-each (lambda (n)
                  (display ";; theorem-properties WARNING: ") (display n)
                  (display " names no installed theorem (stale)") (newline))
                (list-head stale (min 20 (length stale))))
      (if (> (length stale) 20)
          (begin (display ";;   ... and ") (display (- (length stale) 20)) (display " more stale") (newline)))
      (for-each (lambda (u)
                  (display ";; theorem-properties WARNING: ") (display (car u))
                  (display " has the unknown field ") (display (cadr u)) (newline))
                unknown)
      (for-each (lambda (p)
                  (display ";; theorem-properties ERROR: ")
                  (if (cadr p) (begin (display (cadr p)) (display ": ")))
                  (display (caddr p)) (newline))
                problems)
      (display ";; theorem-properties: ") (display (length names)) (display " entries, ")
      (display (length stale)) (display " stale, ")
      (display (length unknown)) (display " unknown fields") (newline)
      (if (and fatal? (pair? problems))
          (error "theorem-properties gate: malformed, duplicate or ill-typed entries; see the report above"
                 (length problems)))
      (list (length names) stale unknown problems))))
