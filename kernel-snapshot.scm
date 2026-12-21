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
;;; inside `begin'), except the names a kernel file itself `set!'s (its caches and memo
;;; tables, rebuilt by the kernel: e.g. pi--via-index; not watched).  Kept: procedures (compared by eq?) and hash tables, vectors,
;;; records (compared by eq?: identity).  Not kept: numbers, booleans, lists, strings
;;; -- kernel state that changes as the library loads.  Then, after every file, every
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
;;; certificates, presentation, proof-debt and extend-band install the kernel's hooks
;;; (*in-trial?*, *open-proof-statement-using*, *presentation-hook*,
;;; *dg-citation-recorder*, *definition-release-hook*, *image-refused*).  A sanctioned rebinding
;;; by its own file ADDS the new value to the name's accepted values (the old ones
;;; stay accepted: core-capture restores the originals at load end).  One line each.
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
;;; file end after which they are bound.
(define *ks-extra-names*
  '(equal? string-append
    make-wff declared-structure-shape structure-slot-names
    *accessor-index* *projection-names* *structure-table* *structure-decl-table*
    *structure-instances*))

;;; (file . names): FILE may rebind NAMES; `core-capture-entry-points' stands for the
;;; names in core-capture's *cc-originals*.
(define *ks-sanctioned*
  '(("structures" def-predicate)
    ("certificates" def-constant def-operator def-notation def-predicate definition-witness! *in-trial?*)
    ("core-capture" core-capture-entry-points)
    ;; the kernel's HOOKS: procedure-valued variables the kernel defines with a default
    ;; and a later file installs (expressions.scm:570, 964; sequents.scm; deduction-graphs.scm)
    ("interactive" *in-trial?* *open-proof-statement-using*)
    ("presentation" *presentation-hook*)
    ("proof-debt" *dg-citation-recorder*)
    ("extend-band" *definition-release-hook* *image-refused*)))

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

;;; Names a kernel file itself assigns with `set!' anywhere in its source (the caches and
;;; memo tables the kernel rebuilds, e.g. pi--via-index): kernel state, not recorded.
(define (ks--set-targets path)
  (let ((acc '()))
    (define (walk x)
      (if (pair? x)
          (begin
            (if (and (eq? (car x) 'set!) (pair? (cdr x)) (symbol? (cadr x)))
                (set! acc (cons (cadr x) acc)))
            (if (list? x) (for-each walk x) (begin (walk (car x)) (walk (cdr x)))))))
    (call-with-input-file path
      (lambda (port)
        (let loop ()
          (let ((form (read port)))
            (if (not (eof-object? form))
                (begin (walk form) (loop)))))))
    acc))

(define *ks-kernel-assigned* #f)        ; name -> #t, computed at the first kernel file
(define (ks--kernel-assigned? name base)
  (if (not *ks-kernel-assigned*)
      (let ((t (make-strong-eqv-hash-table))
            (dir (substring base 0 (- (string-length base) (string-length *ks-current-file*)))))
        (for-each (lambda (f)
                    (for-each (lambda (n) (hash-table-set! t n #t))
                              (ks--set-targets (string-append dir f ".scm"))))
                  *ks-kernel-files*)
        (set! *ks-kernel-assigned* t)))
  (hash-table-ref/default *ks-kernel-assigned* name #f))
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
    (if (ks--kept? v)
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
     ;; 2. record what this file defines, if it is a kernel file; the extra names
     (if (member f *ks-kernel-files*)
         (begin
           (set! *ks-current-file* f)
           (for-each (lambda (n) (if (not (ks--kernel-assigned? n base)) (ks--record! n)))
                     (ks--defined-names (string-append base ".scm")))))
     (for-each (lambda (n) (if (not (hash-table-ref/default *ks-table* n #f)) (ks--record! n)))
               *ks-extra-names*))))

;;; Called by core-capture.scm before each page is replayed.  Never raises (the qed
;;; hook must not): a mismatch is printed and recorded for the gate.
(define (kernel-snapshot-before-replay! name)
  (ks--timed
   (lambda ()
     (let ((bad (ks--rebound)))
       (if (pair? bad)
           (ks--fail! (string-append "before the core replay of "
                                     (if (symbol? name) (symbol->string name) "?"))
                      bad))))))

;;; run-load-end!: one line, and an ERROR when any check failed.
(define (kernel-snapshot-gate!)
  (ks--timed
   (lambda ()
     (let ((bad (ks--rebound)))
       (if (pair? bad) (ks--fail! "at load end" bad)))))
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
