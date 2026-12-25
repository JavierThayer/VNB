;;; kernel-snapshot.scm -- THE BINDING SNAPSHOT of the kernel (GUARD-1220, approved
;;; by the user 2026-12-20; route 4 of scratchpad/threat-1220/REPORT.md).
;;;
;;; WHAT IT CATCHES.  A file loaded after a kernel file that REBINDS one of the
;;; kernel's global names -- `define', `set!', `environment-assign!', procedure over
;;; procedure (which clobber-guard allows by design) or a kernel table replaced by
;;; another table.  The core replay calls the kernel entry points by global name, so
;;; such a rebinding changes what the replay runs.
;;;
;;; WHAT IT DOES NOT CATCH.  The snapshot lives in the same image as the code it
;;; watches: code written to defeat it can (it can rebind these procedures too, or
;;; write into a table without replacing it).  It is an alarm for accidents and for
;;; rebinding by ordinary code, not a wall.  Table CONTENTS are not compared, only
;;; the identity of each table.
;;;
;;; HOW.  The kernel is not contiguous in the load list: the four oracle files load
;;; after twenty structure-library files.  So the snapshot is taken FILE BY FILE:
;;; load.scm calls `kernel-snapshot-after-file!' after every load-list file (beside
;;; clobber-guard-check!).  After a KERNEL file (*ks-kernel-files*, which must equal
;;; *cert-kernel-files* of certificates.scm; checked once that file has loaded) it
;;; records the value of every name the file defines at top level, read from the
;;; file's SOURCE with `read' (define, define-integrable, define-record-type,
;;; inside `begin'), and of every name a kernel file defines that this file ASSIGNS
;;; at LOAD time.  The assignments (`set!', `fluid-let') are read from the source of
;;; all the kernel files, scope by scope (`ks--assignments'), and sorted by WHEN they
;;; run.  A name a kernel file assigns at RUN time, inside a procedure, is kernel
;;; state -- its caches, memo tables and counters, rebuilt as it works: e.g.
;;; pi--via-index, *fresh-counter* -- and is not watched.  A name assigned only at
;;; LOAD time, by a top-level form, IS watched, with the value the assignment left:
;;; the kernel wraps its own procedures that way (`(set! pi-cut! (with-own-copies
;;; pi-cut!))', primitive-inferences.scm; `(set! add-theorem! (atomic add-theorem!))',
;;; library.scm; install-theorem!, register-constant!, ...) and installs its own hooks
;;; (`(set! *pi-provenance-of* provenance-of)', macetes.scm).  Since the snapshot is
;;; taken when the file has finished loading, a name is recorded after the wrap, at
;;; the end of the file that defines it, and again at the end of a later kernel file
;;; that assigns it.  Kept: procedures (compared by eq?) and hash tables, vectors,
;;; records (compared by eq?: identity).  Not kept: numbers, booleans, lists, strings
;;; -- kernel state that changes as the library loads -- except the HOOKS of
;;; *ks-recorded-hooks*, defined #f by a kernel file and installed by a later one,
;;; which are recorded whatever their value, #f included.  Then, after every file, every
;;; recorded name is compared with its record; a name whose value is not one of its
;;; accepted values is a REBINDING, and the load stops naming them.
;;;
;;; Also recorded: the MIT runtime procedures the kernel's behaviour rests on, rebound
;;; on purpose by equal-patch and strapp-patch BEFORE the kernel loads (`equal?',
;;; `string-append': the patched procedures are recorded), and the procedures and
;;; tables outside the kernel files that the checkers read (*ks-extra-names*),
;;; each recorded after the file that defines it.
;;;
;;; THE SANCTIONED REBINDINGS (a closed list, *ks-sanctioned*; enlarging it is a
;;; deliberate entry).  structures.scm and certificates.scm wrap the definition
;;; commands of library.scm (def-predicate, def-constant, ...); core-capture.scm,
;;; under VNB_CORE_REPLAY=on, wraps the 53 kernel entry points; interactive,
;;; certificates, structures, presentation and proof-debt install the kernel's hooks
;;; (*in-trial?*, *open-proof-statement-using*, *pi-provenance-of*,
;;; *structure-slot-names-hook*, *presentation-hook*, *dg-citation-recorder*).  A
;;; sanctioned rebinding by its own file ADDS the new value to the name's accepted
;;; values (the old ones stay accepted: core-capture restores the originals at load
;;; end).  One line each.  The extend-band entry never fires: --extend-band assigns
;;; *image-refused* and *definition-release-hook* at RUN time, the first when an
;;; extension stops, the second around each file it reloads.  For that reason
;;; *definition-release-hook* is not recorded: during a reloaded file it is
;;; legitimately xb-release!, and the check after that file would stop the extension.
;;;
;;; THE RELEASE HOOK IN AN EXAM LOAD.  While *definition-release-hook* is set, a
;;; definition command frees a name that is defined again (expressions.scm,
;;; library.scm).  An exam load (`vnb-exam-load?', load.scm: VNB_EXAM_SLICE set,
;;; VNB_CORE_REPLAY=on, VNB_CERTIFIED=strict, or the marker VNB_EXAM_LOAD that
;;; `vnb-band --build --exam' exports) runs no extension, so there the hook
;;; must be #f after every file, before every core replay and at load end; a file
;;; that leaves it set stops the load.  Outside an exam load it is not tested.  A
;;; file that sets it and puts #f back before it ends is not seen.  `vnb-exam-load?'
;;; is itself recorded (*ks-extra-names*): a file that rebinds it is stopped.
;;;
;;; AT THE CORE REPLAY.  core-capture.scm calls `kernel-snapshot-before-replay!'
;;; before each page is replayed: a mismatch there is printed at once and recorded,
;;; and `kernel-snapshot-gate!' (run-load-end!) makes the load fail.  (The qed hook
;;; never raises, by design; the gate is where the load stops.)
;;;
;;; Loaded right after the two MIT patches and before the first kernel file
;;; (load.scm); defines procedures only.  Not a kernel file: it calls no entry point.

(define *ks-env* (the-environment))      ; the top level the library loads into

(define *ks-kernel-files*
  '("primitive-inferences" "macetes" "library" "arith-eval"
    "structure-library/comm-ring-simplify" "structure-library/ineq-oracle"
    "structure-library/ring-simplify" "structure-library/sos-oracle"
    "deduction-graphs" "expressions" "sequents" "wff"
    "rule-checkers-logic" "rule-checkers-schema" "rule-checkers-rewrite"
    "rule-checkers-oracle"))

;;; The runtime procedures rebound by the patches, and the names outside the kernel
;;; files the kernel and its checkers read (threat-1220 s.1): recorded at the first
;;; file end after which they are bound.  vnb-exam-load? (load.scm) is read by the
;;; exam's fatal checks, the release-hook test below among them.
(define *ks-extra-names*
  '(equal? string-append
    make-wff declared-structure-shape structure-slot-names
    *accessor-index* *projection-names* *structure-table* *structure-decl-table*
    *structure-instances* vnb-exam-load?))

;;; (file . names): FILE may rebind NAMES; `core-capture-entry-points' stands for the
;;; names in core-capture's *cc-originals*.
(define *ks-sanctioned*
  '(("structures" def-predicate *structure-slot-names-hook*)
    ("certificates" def-constant def-operator def-notation def-predicate definition-witness! *in-trial?*
                    *pi-provenance-of*)
    ("core-capture" core-capture-entry-points)
    ;; the kernel's HOOKS: procedure-valued variables the kernel defines with a default
    ;; and a later file installs (expressions.scm:570, 964; sequents.scm; deduction-graphs.scm)
    ("interactive" *in-trial?* *open-proof-statement-using*)
    ("presentation" *presentation-hook*)
    ("proof-debt" *dg-citation-recorder*)
    ("extend-band" *definition-release-hook* *image-refused*)))

;;; The HOOKS recorded as values, #f included: each is defined #f by a kernel file
;;; (deduction-graphs, sequents, expressions, wff); proof-debt, presentation and
;;; structures install the first, second and fourth at their load, and *image-refused*
;;; is set only when an --extend-band stops, whose image is then thrown away.
;;; *definition-release-hook*, also defined #f, is left out (see the header).
(define *ks-recorded-hooks*
  '(*dg-citation-recorder* *presentation-hook* *image-refused* *structure-slot-names-hook*))

(define *ks-table* (make-strong-eqv-hash-table))   ; name -> list of accepted values
(define *ks-order* '())                             ; names, in recording order
(define *ks-failures* '())                          ; (where . names), newest first
(define *ks-sanction-log* '())                      ; (file . name), newest first
(define *ks-checks* 0)
(define *ks-seconds* 0.)
(define *ks-files-checked?* #f)

;;; The value of NAME in the library's top level, or the token `ks--unavailable'
;;; (unbound, unassigned, a macro).
(define (ks--value name)
  (if (environment-bound? *ks-env* name)
      (call-with-current-continuation
       (lambda (k)
         (with-exception-handler (lambda (e) (k 'ks--unavailable))
           (lambda () (environment-lookup *ks-env* name)))))
      'ks--unavailable))

(define (ks--kept? v)
  (or (procedure? v) (hash-table? v) (vector? v) (record? v)))

;;; The names a source file ASSIGNS -- `set!' or `fluid-let' of a name that no enclosing
;;; form of the file binds -- split by WHEN the assignment runs:  -> (LOAD-NAMES . RUN-NAMES)
;;;   at LOAD time: a form evaluated as the file loads (a top-level form, the initialiser of
;;;     a top-level define, the body of a top-level let or named let);
;;;   at RUN time: inside a `lambda', a `named-lambda' or a procedure definition.
;;; Lexical scope is followed: lambda and named-lambda parameters, define'd procedure
;;; parameters, let / let* / letrec / letrec* / named let / let-values / let*-values / do
;;; variables and a body's internal definitions are local, and an assignment to one is not
;;; counted.  A quoted or quasiquoted datum is not code.  (The kernel files define no macro
;;; and call no environment-assign! or eval: a literal assignment is the only kind there.)
(define (ks--assignments path)
  (let ((at-load '()) (at-run '()))
    (define (note! name bound run?)
      (if (and (symbol? name) (not (memq name bound)))
          (if run? (set! at-run (cons name at-run)) (set! at-load (cons name at-load)))))
    (define (formals->names p)           ; the variables of a parameter list: dotted, #!optional
      (cond ((symbol? p) (list p))
            ((pair? p) (append (formals->names (car p)) (formals->names (cdr p))))
            (else '())))
    (define (def-name x) (if (pair? x) (def-name (car x)) x))
    (define (inner-defines body)         ; the names a body's internal definitions bind
      (let loop ((fs body) (acc '()))
        (if (pair? fs)
            (loop (cdr fs)
                  (let ((f (car fs)))
                    (if (and (pair? f) (memq (car f) '(define define-integrable)) (pair? (cdr f))
                             (symbol? (def-name (cadr f))))
                        (cons (def-name (cadr f)) acc)
                        acc)))
            acc)))
    (define (binding-names bs)           ; ((v init) ...) -> (v ...)
      (let loop ((l bs) (acc '()))
        (if (pair? l)
            (loop (cdr l) (if (and (pair? (car l)) (symbol? (caar l))) (cons (caar l) acc) acc))
            acc)))
    (define (walk-list l bound run?)
      (if (pair? l) (begin (walk (car l) bound run?) (walk-list (cdr l) bound run?))))
    (define (walk-inits bs bound run?)   ; the initialisers of ((v init ...) ...)
      (if (pair? bs)
          (begin (if (pair? (car bs)) (walk-list (cdar bs) bound run?))
                 (walk-inits (cdr bs) bound run?))))
    (define (walk-body body bound run?)
      (walk-list body (append (inner-defines body) bound) run?))
    (define (walk x bound run?)
      (if (pair? x)
          (let ((h (car x)) (more? (pair? (cdr x))))
            (cond
              ((memq h '(quote quasiquote)) #f)
              ((and (eq? h 'set!) more?)
               (note! (cadr x) bound run?)
               (walk-list (cddr x) bound run?))
              ((and (eq? h 'fluid-let) more?)
               (let loop ((l (cadr x)))
                 (if (pair? l)
                     (begin (if (pair? (car l)) (note! (caar l) bound run?)) (loop (cdr l)))))
               (walk-inits (cadr x) bound run?)
               (walk-body (cddr x) bound run?))
              ((and (memq h '(lambda named-lambda)) more?)
               (walk-body (cddr x) (append (formals->names (cadr x)) bound) #t))
              ((and (memq h '(define define-integrable)) more?)
               (if (pair? (cadr x))
                   ;; (define (f . formals) body ...), curried forms included: the body runs
                   ;; when F is called
                   (walk-body (cddr x) (append (cdr (formals->names (cadr x))) bound) #t)
                   (walk-list (cddr x) bound run?)))
              ((and (eq? h 'let) more? (symbol? (cadr x)) (pair? (cddr x)))
               ;; a named let: its loop runs where the let stands
               (walk-inits (caddr x) bound run?)
               (walk-body (cdddr x) (cons (cadr x) (append (binding-names (caddr x)) bound)) run?))
              ((and (memq h '(let let* letrec letrec*)) more?)
               (let ((vs (binding-names (cadr x))))
                 (walk-inits (cadr x) (if (eq? h 'let) bound (append vs bound)) run?)
                 (walk-body (cddr x) (append vs bound) run?)))
              ((and (memq h '(let-values let*-values)) more?)
               (let ((vs (let loop ((l (cadr x)) (acc '()))
                           (if (pair? l)
                               (loop (cdr l) (if (pair? (car l)) (append (formals->names (caar l)) acc) acc))
                               acc))))
                 (walk-inits (cadr x) (if (eq? h 'let-values) bound (append vs bound)) run?)
                 (walk-body (cddr x) (append vs bound) run?)))
              ((and (eq? h 'do) more?)
               (let ((vs (binding-names (cadr x))))
                 (walk-inits (cadr x) (append vs bound) run?)
                 (walk-body (cddr x) (append vs bound) run?)))
              (#t (walk-list x bound run?))))))
    (call-with-input-file path
      (lambda (port)
        (let loop ()
          (let ((form (read port)))
            (if (not (eof-object? form))
                (begin (walk form '() #f) (loop)))))))
    (cons at-load at-run)))

;;; name -> `run' when some kernel file assigns it at RUN time (kernel state, not
;;; recorded), else -> the list of the kernel files that assign it at LOAD time, for a
;;; name a kernel file defines; computed at the first kernel file, from the sources of all.
(define *ks-kernel-assigned* #f)
(define (ks--assigned-init! base)
  (if (not *ks-kernel-assigned*)
      (let ((t (make-strong-eqv-hash-table))
            (defined (make-strong-eqv-hash-table))
            (dir (substring base 0 (- (string-length base) (string-length *ks-current-file*))))
            (parts '()))                ; (file load-names . run-names)
        (for-each (lambda (f)
                    (let ((path (string-append dir f ".scm")))
                      (for-each (lambda (n) (hash-table-set! defined n #t)) (ks--defined-names path))
                      (set! parts (cons (cons f (ks--assignments path)) parts))))
                  *ks-kernel-files*)
        (for-each (lambda (p) (for-each (lambda (n) (hash-table-set! t n 'run)) (cddr p))) parts)
        (for-each (lambda (p)
                    (for-each (lambda (n)
                                (let ((e (hash-table-ref/default t n '())))
                                  (if (and (hash-table-ref/default defined n #f)
                                           (list? e) (not (member (car p) e)))
                                      (hash-table-set! t n (cons (car p) e)))))
                              (cadr p)))
                  parts)
        (set! *ks-kernel-assigned* t))))
(define (ks--run-assigned? name)
  (eq? (hash-table-ref/default *ks-kernel-assigned* name #f) 'run))
;;; The kernel-defined names kernel file F assigns at load time, in name order.
(define (ks--load-assigned-by f)
  (let ((acc '()))
    (hash-table-walk *ks-kernel-assigned*
      (lambda (n e) (if (and (pair? e) (member f e)) (set! acc (cons n acc)))))
    (sort acc (lambda (a b) (string<? (symbol->string a) (symbol->string b))))))
(define *ks-current-file* "")

;;; Top-level names defined by the forms of a source file.
(define (ks--defined-names path)
  (let ((acc '()))
    (define (def-name x) (if (pair? x) (def-name (car x)) x))
    (define (walk form)
      (if (pair? form)
          (case (car form)
            ((define define-integrable)
             (if (pair? (cdr form))
                 (let ((n (def-name (cadr form)))) (if (symbol? n) (set! acc (cons n acc))))))
            ((define-record-type)
             (if (and (pair? (cdr form)) (pair? (cddr form)))
                 (let ((ctor (caddr form)) (rest (cdddr form)))
                   (if (pair? ctor) (set! acc (cons (car ctor) acc)))
                   (if (symbol? ctor) (set! acc (cons ctor acc)))
                   (if (pair? rest)
                       (begin
                         (if (symbol? (car rest)) (set! acc (cons (car rest) acc)))
                         (for-each (lambda (fld)
                                     (if (pair? fld)
                                         (for-each (lambda (x) (if (symbol? x) (set! acc (cons x acc))))
                                                   (cdr fld))))
                                   (cdr rest)))))))
            ((begin) (for-each walk (cdr form)))
            (else #f))))
    (call-with-input-file path
      (lambda (port)
        (let loop ()
          (let ((form (read port)))
            (if (not (eof-object? form))
                (begin (walk form) (loop)))))))
    acc))

(define (ks--record! name)
  (let ((v (ks--value name)))
    (if (or (ks--kept? v)
            (and (memq name *ks-recorded-hooks*) (not (eq? v 'ks--unavailable))))
        (begin
          (if (not (hash-table-ref/default *ks-table* name #f))
              (set! *ks-order* (cons name *ks-order*)))
          (hash-table-set! *ks-table* name (list v))))))

;;; The names whose value is none of their accepted values.
(define (ks--rebound)
  (set! *ks-checks* (+ *ks-checks* 1))
  (let loop ((l *ks-order*) (bad '()))
    (if (null? l)
        bad
        (let ((v (ks--value (car l))))
          (loop (cdr l)
                (if (memq v (hash-table-ref/default *ks-table* (car l) '()))
                    bad
                    (cons (car l) bad)))))))

(define (ks--sanctioned? file name)
  (let ((e (assoc file *ks-sanctioned*)))
    (and e
         (or (memq name (cdr e))
             (and (memq 'core-capture-entry-points (cdr e))
                  (environment-bound? *ks-env* '*cc-originals*)
                  (assq name (ks--value '*cc-originals*))
                  #t)))))

(define (ks--fail! where names)
  (set! *ks-failures* (cons (cons where names) *ks-failures*))
  (display ";VNB FATAL kernel-snapshot: ") (display where) (display ", rebound: ")
  (for-each (lambda (n) (write n) (display " ")) names)
  (newline))

;;; In an exam load, *definition-release-hook* set: printed and recorded, -> #t.  Unbound
;;; (before expressions.scm loads) counts as #f.  When vnb-exam-load? is not a procedure
;;; the load counts as an exam load.
(define (ks--exam-load?)
  (let ((p (ks--value 'vnb-exam-load?)))
    (or (not (procedure? p)) (and (p) #t))))

(define (ks--release-hook-check! where)
  (let ((v (ks--value '*definition-release-hook*)))
    (if (and v (not (eq? v 'ks--unavailable)) (ks--exam-load?))
        (begin
          (set! *ks-failures* (cons (list where '*definition-release-hook*) *ks-failures*))
          (display ";VNB FATAL kernel-snapshot: ") (display where)
          (display ", set in an exam load: *definition-release-hook*") (newline)
          #t)
        #f)))

(define (ks--timed thunk)
  (let ((t0 (runtime)))
    (let ((r (thunk)))
      (set! *ks-seconds* (+ *ks-seconds* (- (runtime) t0)))
      r)))

;;; Once certificates.scm has loaded: the two kernel lists must be one list.
(define (ks--check-file-list!)
  (if (and (not *ks-files-checked?*) (environment-bound? *ks-env* '*cert-kernel-files*))
      (let ((c (ks--value '*cert-kernel-files*)))
        (set! *ks-files-checked?* #t)
        (if (not (and (list? c)
                      (= (length c) (length *ks-kernel-files*))
                      (every (lambda (f) (member f *ks-kernel-files*)) c)))
            (begin
              (display ";VNB FATAL kernel-snapshot: *ks-kernel-files* (kernel-snapshot.scm) is not *cert-kernel-files* (certificates.scm)")
              (newline)
              (error "kernel-snapshot: the kernel file lists disagree" c))))))

;;; Called by load.scm (prover-load--file) after every load-list file F, BASE being
;;; the file's path without extension.
(define (kernel-snapshot-after-file! f base)
  (ks--timed
   (lambda ()
     (ks--check-file-list!)
     ;; 1. rebindings since the last file
     (let* ((bad (ks--rebound))
            (unsanctioned
             (filter (lambda (n)
                       (if (or (member f *ks-kernel-files*) (ks--sanctioned? f n))
                           (begin
                             (hash-table-set! *ks-table* n
                                              (cons (ks--value n) (hash-table-ref/default *ks-table* n '())))
                             (set! *ks-sanction-log* (cons (cons f n) *ks-sanction-log*))
                             #f)
                           #t))
                     bad)))
       (if (pair? unsanctioned)
           (begin
             (ks--fail! (string-append "after " f) unsanctioned)
             (error "kernel-snapshot: kernel names rebound by a later file:" f unsanctioned))))
     ;; 1b. in an exam load, the release hook
     (if (ks--release-hook-check! (string-append "after " f))
         (error "kernel-snapshot: *definition-release-hook* is set in an exam load, after" f))
     ;; 2. record, if it is a kernel file, what this file defines and the kernel names it
     ;; assigns at load time (their wraps are done: the file has loaded), except what a
     ;; kernel file assigns at run time; the extra names
     (if (member f *ks-kernel-files*)
         (begin
           (set! *ks-current-file* f)
           (ks--assigned-init! base)
           (for-each (lambda (n) (if (not (ks--run-assigned? n)) (ks--record! n)))
                     (append (ks--defined-names (string-append base ".scm"))
                             (ks--load-assigned-by f)))))
     (for-each (lambda (n) (if (not (hash-table-ref/default *ks-table* n #f)) (ks--record! n)))
               *ks-extra-names*))))

;;; Called by core-capture.scm before each page is replayed.  Never raises (the qed
;;; hook must not): a mismatch is printed and recorded for the gate.
(define (kernel-snapshot-before-replay! name)
  (ks--timed
   (lambda ()
     (let ((bad (ks--rebound))
           (where (string-append "before the core replay of "
                                 (if (symbol? name) (symbol->string name) "?"))))
       (if (pair? bad) (ks--fail! where bad))
       (ks--release-hook-check! where)))))

;;; run-load-end!: one line, and an ERROR when any check failed.
(define (kernel-snapshot-gate!)
  (ks--timed
   (lambda ()
     (let ((bad (ks--rebound)))
       (if (pair? bad) (ks--fail! "at load end" bad))
       (ks--release-hook-check! "at load end"))))
  (display ";; kernel-snapshot: ") (display (length *ks-order*)) (display " name(s) recorded, ")
  (display *ks-checks*) (display " check(s), ")
  (display (length *ks-sanction-log*)) (display " sanctioned rebinding(s), ")
  (display (length *ks-failures*)) (display " failure(s); ")
  (display (/ (round (* 10 *ks-seconds*)) 10.)) (display " s") (newline)
  (for-each (lambda (p) (display ";;   kernel-snapshot sanctioned: ") (write (cdr p))
                    (display " by ") (display (car p)) (newline))
            (let ((l (reverse *ks-sanction-log*)))
              (list-head l (min 8 (length l)))))
  (if (pair? *ks-failures*)
      (error "kernel-snapshot: kernel names were rebound during this load:"
             (reverse *ks-failures*))))

;;; For the REPL and the suite: the names whose binding is not an accepted one.
(define (kernel-snapshot-rebound) (ks--rebound))
