;;; kernel-write-scan.scm -- which library files write into kernel data, or call what is internal to it.
;;;
;;; THE LIMIT.  The kernel checks what is given to its commands.  It does not defend itself against Scheme
;;; code that changes its tables, its lists or its procedures directly.  This scan reads the files of the
;;; library and lists every place that does so or could.  It reads source text, so code that builds a name
;;; at run time is not seen.
;;;
;;; A hit is (FILE FORM-NUMBER KIND NAME TEXT):
;;;   define        a top-level define of a name that a kernel file defines
;;;   set!          set!, fluid-let or environment-assign! of such a name
;;;   table         a table mutator whose table is a kernel variable, or is neither the file's own nor local
;;;   list          a mutator of lists, strings, vectors or records: each one is read by hand
;;;   internal      a call or mention of a procedure in *kws-internal*
;;;   eval          eval, load, or an environment operation
(define *kws-kernel-files*
  '("expressions" "wff" "contexts" "sequents" "deduction-graphs" "primitive-inferences" "macetes" "library" "arith-eval"
    "rule-checkers-logic" "rule-checkers-schema" "rule-checkers-rewrite" "rule-checkers-oracle" "errors"
    "structure-library/comm-ring-simplify" "structure-library/ineq-oracle" "structure-library/ring-simplify"
    "structure-library/sos-oracle" "structures" "functoid-gate" "operators" "proof-commands" "proof-debt" "certificates" "extend-band"))
(define *kws-table-mutators*
  '(hash-table-set! hash-table-delete! hash-table-update! hash-table-update!/default hash-table-clear! hash-table-clean!
    hash-table-intern! table-set! table-delete! hash-table-ref!))
(define *kws-list-mutators*
  '(set-car! set-cdr! append! reverse! append-reverse! delete! remove! filter! partition! except-last-pair! list-set! sort! merge-sort!
    del-assq! del-assv! del-assoc! alist-delete! delete-duplicates! string-set! string-fill! vector-set! vector-fill! subvector-fill!
    vector-map! set-cell-contents! list-sort!))
(define *kws-environment*
  '(eval load environment-assign! environment-define environment-define-macro environment-link-name system-global-environment
    nearest-repl/environment ge pp-description))
(define *kws-internal*
  '(library--add-definition! library--new-definition! license-mark! grant-definition! register-provenance! install-from-certificate!
    install-theorem! install-macete! make-elementary-macete dg-apply-rule! dg-check-inference! declare-rule-checker! all-or-nothing
    table-set! table-delete! log-undo! with-mode record-declared-structure! register-accessor-index! note-installed-free-symbols!
    note-new-constant! add-theorem! register-proven-theorem! pd-store-bill! record-proof-debt! cmd-qed own-copy))

(define (kws-read-all path)
  (call-with-input-file path
    (lambda (port) (let loop ((acc '())) (let ((x (read port))) (if (eof-object? x) (reverse acc) (loop (cons x acc))))))))
(define (kws-defined-name x)                      ; of a top-level form, or #f
  (and (pair? x) (memq (car x) '(define define-integrable define-syntax define-structure)) (pair? (cdr x))
       (let peel ((n (cadr x))) (if (pair? n) (peel (car n)) (and (symbol? n) n)))))
;;; The names a record definition binds: constructor, predicate, accessors, modifiers; a field's own name is none.
(define (kws-record-names x)
  (if (and (pair? x) (eq? (car x) 'define-record-type) (list? x) (>= (length x) 4))
      (filter symbol? (append (if (pair? (caddr x)) (list (car (caddr x))) (list (caddr x))) (list (cadddr x))
                              (append-map (lambda (f) (if (pair? f) (cdr f) '())) (cddddr x))))
      '()))
(define (kws-toplevel forms)                      ; names, through begin
  (append-map (lambda (x) (cond ((and (pair? x) (eq? (car x) 'begin)) (kws-toplevel (cdr x)))
                                ((kws-defined-name x) => list)
                                (else (kws-record-names x)))) forms))
(define *kws-kernel-names* #f)
(define (kws-kernel-names! dir)
  (let ((h (make-strong-eqv-hash-table)))
    (for-each (lambda (f) (for-each (lambda (n) (hash-table-set! h n f)) (kws-toplevel (kws-read-all (string-append dir f ".scm")))))
              *kws-kernel-files*)
    (set! *kws-kernel-names* h)))
(define (kws-kernel? n) (and (symbol? n) (hash-table-ref/default *kws-kernel-names* n #f)))
(define (kws-record-modifier? n)                  ; set-FIELD! of a kernel record
  (and (kws-kernel? n) (let ((s (symbol->string n))) (and (string-prefix? "set-" s) (string-suffix? "!" s)))))

(define (kws-vars x) (cond ((symbol? x) (list x)) ((pair? x) (append (kws-vars (car x)) (kws-vars (cdr x)))) (else '())))
(define (kws-scan-file file path)
  (let* ((forms (kws-read-all path)) (own (kws-toplevel forms)) (hits '()) (k 0))
    (define (hit! kind name e)
      (set! hits (cons (list file k kind name
                             (let ((s (call-with-output-string (lambda (p) (write e p))))) (if (> (string-length s) 150) (string-head s 150) s)))
                       hits)))
    (define (local? n sc) (and (memq n sc) #t))
    (define (each es sc) (if (pair? es) (begin (walk (car es) sc) (each (cdr es) sc))))
    (define (body es sc)                          ; inner defines are local
      (let ((sc (append (append-map (lambda (x) (let ((n (kws-defined-name x))) (if n (list n) '()))) (if (list? es) es '())) sc)))
        (for-each (lambda (x) (if (and (pair? x) (eq? (car x) 'define)) (inner-define x sc) (walk x sc))) (if (list? es) es '()))))
    (define (inner-define x sc) (if (pair? (cadr x)) (body (cddr x) (append (kws-vars (cadr x)) sc)) (each (cddr x) sc)))
    (define (quasi e sc d)
      (cond ((not (pair? e)) #f)
            ((memq (car e) '(unquote unquote-splicing)) (if (= d 1) (each (cdr e) sc) (quasi (cdr e) sc (- d 1))))
            ((eq? (car e) 'quasiquote) (quasi (cdr e) sc (+ d 1)))
            (else (quasi (car e) sc d) (quasi (cdr e) sc d))))
    (define (mention n sc e)
      (if (not (local? n sc))
          (cond ((memq n *kws-internal*) (if (not (memq n own)) (hit! 'internal n e)))
                ((kws-record-modifier? n) (hit! 'list n e))
                ((memq n *kws-environment*) (hit! 'eval n e)))))
    (define (walk e sc)
      (cond
        ((symbol? e) (mention e sc e))
        ((not (pair? e)) #f)
        ((not (list? e)) #f)
        ((eq? (car e) 'quote) #f)
        ((eq? (car e) 'quasiquote) (quasi (cdr e) sc 1))
        ((and (memq (car e) '(lambda named-lambda)) (pair? (cdr e))) (body (cddr e) (append (kws-vars (cadr e)) sc)))
        ((and (eq? (car e) 'let) (pair? (cdr e)) (symbol? (cadr e)) (pair? (cddr e)))
         (for-each (lambda (b) (if (pair? b) (each (cdr b) sc))) (caddr e))
         (body (cdddr e) (cons (cadr e) (append (map (lambda (b) (if (pair? b) (car b) b)) (caddr e)) sc))))
        ((and (memq (car e) '(let let* letrec letrec*)) (pair? (cdr e)) (list? (cadr e)))
         (let ((sc2 (append (map (lambda (b) (if (pair? b) (car b) b)) (cadr e)) sc)))
           (for-each (lambda (b) (if (pair? b) (each (cdr b) (if (eq? (car e) 'let) sc sc2)))) (cadr e))
           (body (cddr e) sc2)))
        ((and (memq (car e) '(let-values let*-values receive)) (pair? (cdr e)))
         (body (cddr e) (append (kws-vars (cadr e)) sc)) (if (list? (cadr e)) (for-each (lambda (b) (if (pair? b) (each (cdr b) sc))) (cadr e))))
        ((and (eq? (car e) 'do) (pair? (cdr e)) (list? (cadr e)))
         (let ((sc2 (append (map car (cadr e)) sc))) (for-each (lambda (b) (each (cdr b) sc2)) (cadr e)) (each (if (pair? (cddr e)) (caddr e) '()) sc2) (each (if (pair? (cddr e)) (cdddr e) '()) sc2)))
        ((and (eq? (car e) 'fluid-let) (pair? (cdr e)) (list? (cadr e)))
         (for-each (lambda (b) (if (pair? b) (begin (if (and (kws-kernel? (car b)) (not (local? (car b) sc))) (hit! 'set! (car b) (list 'fluid-let b))) (each (cdr b) sc)))) (cadr e))
         (each (cddr e) sc))
        ((and (eq? (car e) 'set!) (pair? (cdr e)))
         (if (and (kws-kernel? (cadr e)) (not (local? (cadr e) sc))) (hit! 'set! (cadr e) e))
         (each (cddr e) sc))
        ((and (memq (car e) *kws-table-mutators*) (pair? (cdr e)) (not (local? (car e) sc)))
         (let ((t (cadr e)))
           (if (or (kws-kernel? t) (not (symbol? t)) (not (or (local? t sc) (memq t own)))) (hit! 'table t e)))
         (if (memq (car e) '(table-set! table-delete!)) (hit! 'internal (car e) e))
         (each (cdr e) sc))
        ((and (memq (car e) *kws-list-mutators*) (not (local? (car e) sc)) (not (memq (car e) own))) (hit! 'list (car e) e) (each (cdr e) sc))
        (else (each e sc))))
    (define (top x)
      (cond ((and (pair? x) (eq? (car x) 'begin)) (for-each top (cdr x)))
            ((kws-defined-name x)
             => (lambda (n) (let ((f (kws-kernel? n))) (if (and f (not (equal? f file))) (hit! 'define n x)))
                  (if (and (pair? (cadr x)) (list? x)) (body (cddr x) (kws-vars (cadr x))) (if (list? x) (each (cddr x) '())))))
            (else (walk x '()))))
    (for-each (lambda (x) (set! k (+ k 1)) (top x)) forms)
    (reverse hits)))

;;; THE HITS READ AND ACCEPTED: (FILE KIND NAME HOW-MANY REASON).  Anything else fails the gate.
(define *kws-accepted*
  '(("structure-library/ring-simplify" internal dg-apply-rule! 1 "an oracle: a kernel file itself")
    ("structure-library/comm-ring-simplify" internal dg-apply-rule! 2 "an oracle: a kernel file itself")
    ("structure-library/ineq-oracle" internal dg-apply-rule! 1 "an oracle: a kernel file itself")
    ("structure-library/sos-oracle" internal dg-apply-rule! 1 "an oracle: a kernel file itself")
    ("structure-library/sos-arith" list vector-set! 10 "its own tableau")
    ("structure-library/list-recursion" set! *current-provenance* 2 "marks axioms; the list of primitive statements decides")
    ("structure-library/order-lemmas" set! *current-provenance* 1 "the same")
    ("structure-library/numeric-instances" set! *current-provenance* 1 "marks definitions; a licence decides")
    ("structure-library/extended-reals" set! *current-provenance* 2 "the same as list-recursion")
    ("structure-library/ordinals" set! *current-provenance* 3 "the same")
    ("structure-library/ordinals" define symbol-append 1 "the same procedure as in structures.scm")
    ("structure-library/ordinals" internal library--add-definition! 2 "the two recursion commands, which are kernel commands")
    ("structure-library/injection" set! *current-provenance* 1 "the same as list-recursion")
    ("structure-library/ca-lft-vocab" set! *current-provenance* 1 "the same")
    ("structure-library/definitional-reclass" internal register-provenance! 1 "a mark without a licence is refused")
    ("structure-library/is-set-laws" set! *dg-journal* 1 "the journal of the undo command, for a proof of its own")
    ("structure-library/is-set-laws" set! *isx-set-pending* 1 "the queue of statements it has just proved")
    ("structure-library/is-set-laws" set! *isx-set-hook* 1 "the procedure that proves them")
    ("theorem-library/view-typing-laws" set! *view-typing-failures* 1 "a report")
    ("theorem-library/view-typing-laws" set! *dg-journal* 1 "as in is-set-laws")
    ("theorem-library/view-typing-laws" set! *view-typing-prover* 1 "the procedure that proves the typings")
    ("theorem-library/meta-cr-laws" list except-last-pair! 1 "a copy of its own")
    ("theorem-library/ccr1109a-nv" eval ge 1 "a variable of the file, not the Scheme command")
    ("theorem-library/ccr1109a2-val" eval ge 1 "a variable of the file, not the Scheme command")
    ("theorem-library/kl-kernel-hs" list set-car! 1 "a cell of its own")
    ("theorem-library/kl-mercer-diag" list set-car! 1 "a table of its own")
    ("theorem-library/partial-b2b-mercer" list set-car! 1 "a table of its own")
    ("theorem-library/partial-b2b2-mercer" list set-car! 1 "a table of its own")
    ("theorem-library/fli-lin" set! *fresh-log* 1 "a log for the replay of eigenvariable names")
    ("theorem-library/fsd-spec" set! *fresh-log* 1 "the same")))

;;; -> the hits that are not accepted, and the accepted entries that no longer occur: '() when the library is clean.
(define (kernel-write-audit dir files)
  (kws-kernel-names! dir)
  (let ((count (make-equal-hash-table)) (first (make-equal-hash-table)) (bad '()))
    (for-each
     (lambda (f)
       (for-each (lambda (h) (let ((key (list (list-ref h 0) (list-ref h 2) (list-ref h 3))))
                               (hash-table-update!/default count key (lambda (n) (+ n 1)) 0)
                               (if (not (hash-table-ref/default first key #f)) (hash-table-set! first key h))))
                 (kws-scan-file f (string-append dir f ".scm"))))
     files)
    (for-each (lambda (a) (if (not (= (cadddr a) (hash-table-ref/default count (list-head a 3) 0)))
                              (set! bad (cons (list 'accepted-but-now (list-head a 4) (hash-table-ref/default count (list-head a 3) 0)) bad))))
              *kws-accepted*)
    (hash-table-walk first (lambda (key h) (if (not (any (lambda (a) (equal? (list-head a 3) key)) *kws-accepted*)) (set! bad (cons h bad)))))
    bad))

(define (kws-library-files dir)                   ; every Scheme file of the two library directories
  (append-map (lambda (d)
                (map (lambda (p) (string-append d (pathname-name p)))
                     (filter (lambda (p) (equal? (pathname-type p) "scm")) (directory-read (string-append dir d) #f))))
              '("structure-library/" "theorem-library/")))
