;;; certificates.scm -- PROOF CERTIFICATES: a load that runs no proof.
;;;
;;; The user's decision of 2026-09-24 (docs/certificates-2026-09-24.md): the
;;; everyday load installs theorems from CERTIFICATES written by a run that
;;; proved and checked them; the proofs run separately, in the exam
;;; (`VNB_CERTIFIED=off ./prover --build-band').
;;;
;;; THE STORE.  One file per theorem-library (or calculus) proof file,
;;; certificates/<load-list key>.cert, one record per `qed' of the file, in the
;;; order the theorems were installed:
;;;
;;;   (NAME "STATEMENT-HASH" STATEMENT
;;;         (cites (NAME . "HASH") ...)   ; the names the ledger read off the script
;;;         (defs (NAME . "HASH") ...)    ; the defined heads the statement reaches,
;;;                                       ; through definitions (2026-10-17)
;;;         (uses (NAME . "HASH") ...)    ; every macete the KERNEL saw fire (2026-09-26)
;;;         (own-oracles VERB ...)        ; the oracles the script called directly
;;;         (bill NAME ...) (oracles VERB ...)   ; what qed announced
;;;         (kernel "KERNEL-HASH"))   ; no date, no host: see cert-make-record
;;;
;;; A HASH is the MD5 of the canonical text of a statement: `write' of the
;;; formula with every counter-minted name (x_1234) relabelled x_#k in order of
;;; first occurrence and every uninterned symbol %gk, so the hash does not depend
;;; on how much was proved before (band-dump.scm relabels the same way).  The
;;; hash of a CITED name is `T'+ the hash of its installed statement, `F'+ the
;;; hash of its functoid definition (params and body) when it is a functoid
;;; macete and no theorem, and "-" when it is neither.  The hash of a DEFS name
;;; that has a library-definitions entry (a def-constant, a def-predicate) is
;;; `D'+ the hash of all its defining axioms (see "the definition closure",
;;; below); any other defs name hashes as a cited one.  A USED name (below) that
;;; is neither has `M'+ the hash of the rewrite rule the macete checker reads
;;; for it (an accessor, a functor projection), and "-" only when there is none.
;;;
;;; HIDDEN DEPENDENCIES (the user's decision, 2026-09-26).  `cites' is what the
;;; LEDGER read off the script; it cannot see an accessor read by `slot' (the
;;; macete is no theorem: "-"), a compound macete (logged as uncredited), or a
;;; rewrite fired inside a tactic.  `uses' is what the KERNEL saw: the name of
;;; every (macete NAME L R) / (macete-hyp NAME L R) inference of the proof,
;;; collected by `dg-apply-rule!' (deduction-graphs.scm, *proof-used-defs*,
;;; reset at every `sp' by the hook below).  It is recorded in full, overlapping
;;; `cites' and `defs' where a name is in both: it is the kernel's list, kept
;;; independent of the ledger's reading.  A beta, NTH or LENGTH contraction
;;; names nothing: its redex is literally in the goal, put there by the
;;; statement, a cited theorem or a macete unfold, each of which is in the key.
;;; Since 2026-10-18 (CERT-KEY-2, the user's "record beta in uses") `uses' also
;;; holds every def-functoid whose BODY, and every predicate whose defining IFF,
;;; a checker READ while accepting an inference of the proof -- the definedness
;;; certificate walks def-functoid applications through their bodies (R4-F) --
;;; noted by deduction-graphs.scm's dg-note-read-def! and hashed like a named
;;; unfold (F + body; T + statement).
;;;
;;; VALIDITY.  A record is valid in a load when the statement `sp' starts hashes
;;; to its STATEMENT-HASH, every (NAME . HASH) of its cites and defs hashes the
;;; same here, every name of the definition closure of the statement computed
;;; here is among its defs (2026-10-17), every (NAME . HASH) of its USES hashes the same here (a record
;;; with no `uses' field, written before 2026-09-26, is not valid), and its
;;; kernel hash is this tree's.  The KERNEL HASH is the MD5 of the source text of
;;; the files that may call `dg-apply-rule!' (*cert-kernel-caller-files*, below:
;;; since 2026-09-26 the ONE list, which audit.scm's *kernel-caller-files* is
;;; bound to), of deduction-graphs.scm (where `dg-apply-rule!', the checker
;;; dispatch and the grounding live; added 2026-09-26) and of the four
;;; rule-checker files.  Tactics, the kit and the drivers are not in the key:
;;; every inference they produce is checked by the kernel.
;;;
;;; THE SWITCH.  VNB_CERTIFIED=on | off | strict, read when a load-list proof
;;; file is loaded (default on):
;;;   off     every proof runs (today's loader, one `load' per file); every
;;;           certificate of the canonical tree is rewritten.
;;;   on      a theorem whose record is valid is installed from it and its proof
;;;           skipped; a theorem without one is PROVED and its record written.
;;;   strict  certified theorems are installed, nothing is proved; the theorems
;;;           without a valid certificate are listed and the load exits non-zero.
;;;
;;; THE CERTIFIED LOADER (`cert-load-proof-file!', called by load.scm's
;;; prover-load--file for a contained proof file).  In on / strict mode the file
;;; is read FORM BY FORM from its .scm and each form is `eval'ed in a fresh file
;;; environment, as `load' would.  `sp' hashes its statement and looks it up; on
;;; a valid record it installs the theorem (`install-from-certificate!'), sets
;;; the SKIP STATE and escapes the current top-level form.  A top-level form that
;;; starts while the skip state is set runs with its output GATED (dropped while a
;;; skipped proof is in progress, shown after its qed) and its errors swallowed for
;;; as long as the state holds (except a refused definition's); once a proof of its own clears it (a new sp), its
;;; output and its errors count as in any other form (2026-10-17; before, the
;;; whole form was captured and every error swallowed); `qed'
;;; checks its name against the record and clears the state.  A body (lambda,
;;; define, let, begin, ...) in which `(sp X)' is followed by `(qed N)' is
;;; rewritten before evaluation so that the forms between run only when the
;;; proof is being proved (`cert-proof-running?'), and that `sp' does not escape:
;;; this is what lets a helper called in a loop (`(for-each prove! instances)')
;;; install every instance.  At the end of the file every name of its
;;; certificate must have been installed, no form may have failed outside the
;;; skip state and no `qed' may have failed; otherwise the file is RETRACTED
;;; (every name it installed) and RELOADED in off mode, with a warning naming it
;;; (strict mode lists its theorems as uncovered instead).  A file with no
;;; certificate, or one written under another kernel, loads in off mode at once.
;;;
;;; Structure-library and root files are never certified.  Nothing here writes
;;; an inference: `install-from-certificate!' installs a THEOREM through
;;; `add-theorem!', as `qed' does.

;;; ---------------------------------------------------------------- the switch
(define *cert-mode-override* #f)          ; the suite's controls bind this

(define (cert-mode)
  (or *cert-mode-override*
      (let ((v (get-environment-variable "VNB_CERTIFIED")))
        (cond ((or (not v) (string-null? v) (string=? v "on")) 'on)
              ((string=? v "off") 'off)
              ((string=? v "strict") 'strict)
              (#t (error "VNB_CERTIFIED must be on, off or strict, not" v))))))

;;; *cert-in-load-list* and *vnb-write-certs* are DEFINED IN load.scm, above its
;;; file loop (this file loads inside the loop, so a definition here would reset
;;; them): #t while load.scm loads its list and only then, so a proof file loaded
;;; by anything else (a probe, extend-band's reload, the REPL) is loaded as today
;;; and writes no certificate; the store is written unless VNB_WRITE_CERTS=0.

(define *cert-dir-override* #f)
(define (cert-dir)
  (or *cert-dir-override* (string-append *prover-dir* "certificates/")))

(define (cert-path f) (string-append (cert-dir) f ".cert"))

;;; Where a load-list key's SOURCE is read from in a certified pass (the suite's
;;; fixtures live outside the tree).
(define *cert-src-root-override* #f)
(define (cert-source-path f)
  (string-append (or *cert-src-root-override* *prover-dir*) f ".scm"))

;;; ---------------------------------------------------------------- hashing
(define (cert--hex bv)
  (let loop ((i 0) (acc '()))
    (if (= i (bytevector-length bv))
        (apply string-append (reverse acc))
        (let* ((b (bytevector-u8-ref bv i))
               (s (number->string b 16)))
          (loop (+ i 1) (cons (if (< b 16) (string-append "0" s) s) acc))))))

(define (cert-md5 str) (cert--hex (md5-string str)))

;;; "b_6420" -> "b" ; "x_6454_2" -> "x" ; otherwise #f  (band-dump.scm's rule)
(define (cert--minted-base str)
  (define (strip-one s)
    (let loop ((i (- (string-length s) 1)))
      (cond ((< i 0) #f)
            ((char-numeric? (string-ref s i)) (loop (- i 1)))
            ((and (char=? (string-ref s i) #\_)
                  (< i (- (string-length s) 1))
                  (> i 0))
             (substring s 0 i))
            (#t #f))))
  (let ((once (strip-one str)))
    (and once
         (let loop ((s once))
           (let ((again (strip-one s)))
             (if again (loop again) s))))))

;;; The canonical text of a formula (or of any S-expression of symbols, numbers,
;;; strings, lists).
(define (cert-canon x)
  (let ((seen (make-strong-eqv-hash-table))
        (n 0))
    (define (relabel s)
      (or (hash-table-ref/default seen s #f)
          (let ((new
                 (cond ((uninterned-symbol? s)
                        (set! n (+ n 1))
                        (string->symbol (string-append "%g" (number->string n))))
                       ;; INJECTIVE (2026-12-15): a name spelled like a canonical one is
                       ;; escaped, and a constant is never renamed.
                       ((let ((str (symbol->string s)))
                          (or (string-search-forward "#" str 0)
                              (and (> (string-length str) 0) (char=? (string-ref str 0) #\%))))
                        (string->symbol (string-append "%!" (symbol->string s))))
                       ((constant-symbol? s) s)
                       ((cert--minted-base (symbol->string s))
                        => (lambda (base)
                             (set! n (+ n 1))
                             (string->symbol (string-append base "_#" (number->string n)))))
                       (#t s))))
            (hash-table-set! seen s new)
            new)))
    (define (walk y)
      (cond ((symbol? y) (relabel y))
            ;; a functoid RECORD (a lambdoid in a statement or a functoid body)
            ;; is written by `write' as #[functoid NN], NN an object hash of this
            ;; image: canonicalise its three fields instead (2026-09-26)
            ((functoid? y) (list '%lambdoid (walk (functoid-kind y))
                                 (walk (functoid-bindings y)) (walk (functoid-body y))))
            ((pair? y) (let* ((a (walk (car y))) (d (walk (cdr y)))) (cons a d)))
            ((vector? y) (list->vector (map walk (vector->list y))))
            (#t y)))
    (with-output-to-string (lambda () (write (walk x))))))

(define (cert-statement-hash f) (cert-md5 (cert-canon f)))

;;; The hash a CITED name has in this image.  Memoised per name on the
;;; statement object (a reinstall replaces the object, so the memo cannot go stale).
;;; A name that is a theorem AND a functoid has both in its hash, `B' (2026-12-17).  The theorem's alone
;;; hid the functoid's body from every record (agent X).  Such a pair is refused at the installation
;;; (expressions.scm, theorem-name-fault); the hash does not rely on that.
(define *cert-hash-memo* (make-strong-eqv-hash-table))   ; name -> (formula . hash)
(define (cert-name-hash name)
  (let ((h (cert--name-hash-1 name)) (e (hash-table-ref/default *functoid-registry* name #f)))
    (if (and e (hash-table-ref/default *theorem-table* name #f) (not *cert-read-as-prior?*))
        (string-append "B" (cert-md5 (string-append h (cert-canon (list (car e) (cadr e))))))
        h)))
(define (cert--name-hash-1 name)
  (let ((thm (hash-table-ref/default *theorem-table* name #f)))
    (cond (thm (let ((m (hash-table-ref/default *cert-hash-memo* name #f)))
                 (if (and m (eq? (car m) thm))
                     (cdr m)
                     (let ((h (string-append "T" (cert-statement-hash thm))))
                       (hash-table-set! *cert-hash-memo* name (cons thm h))
                       h))))
          ((hash-table-ref/default *functoid-registry* name #f)
           ;; memoised on the registry ENTRY (a redefinition is a new entry);
           ;; CERT-KEY-2 put many more functoids in `uses' (2026-10-18)
           => (lambda (e)
                (let ((m (hash-table-ref/default *cert-fhash-memo* name #f)))
                  (if (and m (eq? (car m) e))
                      (cdr m)
                      (let ((h (string-append "F" (cert-md5 (cert-canon (list (car e) (cadr e)))))))
                        (hash-table-set! *cert-fhash-memo* name (cons e h))
                        h)))))
          ;; a macete that is a procedure of library.scm, a kernel-key file: its name says it all
          ((and (hash-table-ref/default *macete-table* name #f)
                (not (hash-table-ref/default *accessor-index* name #f))
                (not (hash-table-ref/default *projection-names* name #f)))
           (string-append "P" (cert-md5 (symbol->string name))))
          (#t "-"))))

;;; Two hashes of a name agree.  "-", nothing known of the name, agrees with nothing (2026-12-17): 140
;;; defined names had no hash, and a record could not see that one of them had changed.
(define (cert-hash=? a b) (and (equal? a b) (not (equal? a "-"))))
(define *cert-fhash-memo* (make-strong-eqv-hash-table))   ; name -> (entry . hash)

;;; ---------------------------------------------------------------- the kernel hash
;;; THE code that may CALL `dg-apply-rule!': the closed list the fatal
;;; kernel-callers-audit (load.scm) enforces.  Defined HERE since 2026-09-26 and
;;; nowhere else -- audit.scm, which loads long after the first proof, binds
;;; *kernel-caller-files* to it -- so the key and the gate cannot drift apart.
;;; Enlarging it is a deliberate entry, on the one-decision-per-fact discipline.
(define *cert-kernel-caller-files*
  '("primitive-inferences"                     ; the inference rules proper
    "macetes"                                  ; the rewriter
    "library"                                  ; two macete closures
    "arith-eval"                               ; the arithmetic oracle
    "structure-library/comm-ring-simplify"     ; the crs oracle
    "structure-library/ineq-oracle"            ; the ineq oracle
    "structure-library/ring-simplify"          ; the rs oracle
    "structure-library/sos-oracle"))           ; the sos oracle

(define *cert-kernel-files*
  (append *cert-kernel-caller-files*
          '("deduction-graphs"
            ;; 2026-09-27 (the user's decision): the checkers read formulas and
            ;; sequents through these two; a change there changes what a checker
            ;; accepts, so they are in the key.
            "expressions" "sequents"
            "wff"                                  ; every checker reads its formulas through it (2026-12-17)
            "rule-checkers-logic" "rule-checkers-schema" "rule-checkers-rewrite"
            "rule-checkers-oracle")))

(define *cert-kernel-hash* #f)            ; computed once per load; the suite binds it

;;; THE PRIOR KERNEL (the user, 2026-11-19: a kernel change is examined by the sliced exam
;;; at once, not by a 10-hour single exam).  After a kernel change every certificate carries
;;; the old hash.  A slice of the sliced exam runs ITS OWN files in off mode, every proof
;;; under the new kernel, and installs the files outside it from their certificates; with
;;; VNB_CERT_PRIOR_KERNEL=HASH it accepts, for those, records carrying HASH as well as this
;;; tree's.  Sound for the exam as a whole: every proof of the tree runs once, under the new
;;; kernel, in the slice that owns its file; a statement taken from a prior-kernel record is
;;; one whose own proof runs in another slice; the merge keeps each file's certificates
;;; from its owning slice only, and the strict build that follows accepts the merged store
;;; only if every record carries the NEW hash.  Refused outside a slice, and never in
;;; strict mode.
(define *cert-prior-kernel*
  (let ((v (get-environment-variable "VNB_CERT_PRIOR_KERNEL"))
        (s (get-environment-variable "VNB_EXAM_SLICE")))
    (cond ((or (not v) (string-null? v)) #f)
          ((or (not s) (string-null? s))
           (error "VNB_CERT_PRIOR_KERNEL is for a slice of the sliced exam only; VNB_EXAM_SLICE is unset"))
          ((not (and (= (string-length v) 32) (not (string-search-forward "," v 0))))
           (error "VNB_CERT_PRIOR_KERNEL names one kernel hash of 32 digits, not" v))
          (else
           (display (string-append ";VNB certificates: kernel change -- files outside this slice accept records of the prior kernel " v))
           (newline)
           v))))

;;; Is a record's kernel hash H acceptable in this load?  The prior kernel's: only while load.scm loads its
;;; list (not in a session on the band that the slice saved), and only in mode `on'.
(define (cert-prior-kernel? h)
  (and *cert-prior-kernel* (eq? (cert-mode) 'on) *cert-in-load-list* (equal? h *cert-prior-kernel*)
       (not (equal? h (cert-kernel-hash)))))
(define (cert-kernel-acceptable? h)
  (or (equal? h (cert-kernel-hash)) (cert-prior-kernel? h)))

;;; READING A RECORD OF THE PRIOR KERNEL (the user's decision, 2026-12-17: a slice may use the records of the
;;; renewal build for the files before its own).  Every hash in it is compared, as in any record; but it was
;;; written before two hashes got another form (a theorem and a functoid of one name, `B'; a definition that
;;; a theorem's or a functoid's name hid), and without the entry for its own name, `N'.  So both hashes are
;;; computed here in the form it was written in, and the missing entry is accepted only when the name means
;;; nothing here besides the theorem.
;;; THE FORM OF A RECORD (the user's ruling, 2026-12-24).  That reading is for a record in the RENEWAL FORM only;
;;; a record of the prior kernel in the current form is read as a record of this tree.  The form is told from
;;; the record itself, so no record is rewritten: since 12-17 every record lists its own name among its
;;; declarations (`cert--decls' writes the entry always); the renewal-form records list the declarations without
;;; it, and a record older than the list has none (and is refused).  The entry came with the other two forms, in
;;; the same version of this file, so a record that has it was written with the current hashes throughout.
(define *cert-read-as-prior?* #f)
(define (cert--current-form? rec)
  (let ((e (assq 'decls (cdddr rec)))) (and e (assq (cert-rec-name rec) (cdr e)) #t)))
(define (cert--prior-record? rec)              ; a record of the prior kernel, in the renewal form
  (and (cert-prior-kernel? (cert-rec-field1 rec 'kernel)) (not (cert--current-form? rec))))
(define (cert--read-as-written rec thunk)
  (with-mode (lambda () *cert-read-as-prior?*) (lambda (v) (set! *cert-read-as-prior?* v)) (cert--prior-record? rec) thunk))

(define (cert-kernel-hash)
  (or *cert-kernel-hash*
      (begin
        (set! *cert-kernel-hash*
              (cert-md5
               (apply string-append
                      (map (lambda (f)
                             (let ((p (string-append *prover-dir* f ".scm")))
                               (string-append f ":"
                                              (if (file-exists? p) (cert--hex (md5-file p)) "absent")
                                              ";")))
                           *cert-kernel-files*))))
        *cert-kernel-hash*)))

;;; End of load: *kernel-caller-files* (audit.scm) must be inside the key.  Since
;;; 2026-09-26 audit.scm binds that list to *cert-kernel-caller-files*, so this
;;; can fail only if someone gives audit.scm a literal list again.
(define (cert-kernel-files-audit)
  (filter (lambda (f) (not (member f *cert-kernel-files*))) *kernel-caller-files*))

;;; ---------------------------------------------------------------- the date and host
(define (cert--today)
  (let* ((d (local-decoded-time))
         (two (lambda (k) (if (< k 10) (string-append "0" (number->string k)) (number->string k)))))
    (string-append (number->string (decoded-time/year d)) "-"
                   (two (decoded-time/month d)) "-" (two (decoded-time/day d)))))

(define (cert--host)
  (let ((v (get-environment-variable "VNB_HOST")))
    (if (and v (not (string-null? v))) v
        (call-with-current-continuation
         (lambda (k) (with-exception-handler (lambda (e) (k "unknown"))
                       (lambda () (os/hostname))))))))

;;; ---------------------------------------------------------------- records
(define (cert-rec-name r) (car r))
(define (cert-rec-hash r) (cadr r))
(define (cert-rec-statement r) (caddr r))
(define (cert-rec-field r key)
  (let ((e (assq key (cdddr r)))) (if e (cdr e) '())))
(define (cert-rec-field1 r key)
  (let ((v (cert-rec-field r key))) (if (pair? v) (car v) #f)))

;;; The statement `qed' will install for the proof state PS -- cmd-qed's own
;;; computation (proof-commands.scm), repeated: the root's assumptions wrapped
;;; outermost first, destructuring quantifiers expanded.
(define (cert-qed-statement ps)
  (let* ((root (proof-state-root ps))
         (asms (sequent-node-assumptions root))
         (assertion (wff-formula (sequent-node-assertion root)))
         (wrapped (let loop ((rest asms))
                    (if (null? rest) assertion
                        `(FORALL ,(wff-formula (car rest)) ,(loop (cdr rest)))))))
    (expand-destructuring-quantifiers wrapped)))

;;; ---------------------------------------------------------------- the definition closure
;;; THE DEFINED HEADS OF A RECORD (the user's decision of 2026-10-17, META-10 finding
;;; 1).  Until that date a record's `defs' were the defined heads its STATEMENT
;;; mentions, and a head's own definition was not looked into: the META statements
;;; name the def-functoid DERIVABLE, whose body names CORE-RULE; CORE-RULE was
;;; changed, and 415 theorems were installed from records that could not see it.
;;; One kind of head was invisible altogether: a `def-constant' whose defining
;;; axioms carry other names ((def-constant 'CLT '(clt-def ...)), CTX-SET, SENT)
;;; names neither a theorem nor a functoid.
;;;
;;; A DEFINED HEAD is a symbol that names an installed theorem, a def-functoid, or a
;;; `library-definitions' entry (def-constant, structures.scm's def-predicate, the
;;; def-*-recursion forms).  THE DEFINITION of a head is
;;;   - a def-functoid: its body;
;;;   - a library-definitions entry: the installed statement of each defining axiom;
;;;   - otherwise, a theorem NAMED like the head whose provenance is `definitional'
;;;     (library.scm's class-membership def-predicate, which installs its IFF under
;;;     the head's own name by add-axiom!): its statement.
;;; A head with none of these has no definition and is a leaf of the closure.  In
;;; particular a PROVEN, asserted or primitive theorem whose name happens to be the
;;; head is not its definition and is not followed: a proven statement that
;;; mentions a head says something ABOUT the head, it does not fix what the head
;;; means, and a change in it is caught where it matters, by the `cites' of the
;;; records that use it.  Following it would make every record depend on every
;;; theorem reachable through mentions, which is most of the library.
;;;
;;; A record's `defs' are the TRANSITIVE CLOSURE: the defined heads of the
;;; statement, and the defined heads of the definition of each, recursively, NAME
;;; itself excepted; cycle-safe (a recursive definition names its own head).  Each
;;; carries `cert-def-hash'.  The writer (`cert-make-record') and the validity test
;;; (`cert-record-invalid-reason') compute the closure with the same procedure, and
;;; the test demands that every name of the closure computed NOW be in the record
;;; with the hash it has now: a record written before this code lacks the deeper
;;; names and is invalid once.
;;;
;;; The per-head step (the head's definition and the defined heads it mentions) is
;;; memoised on the definition OBJECTS, compared by eq?, so a reinstall or a
;;; redefinition cannot answer from a stale entry (the discipline of
;;; *cert-hash-memo*); the closure itself is recomputed per record.

;;; name -> the NEWEST library-definitions entry of that name (the alist is consed
;;; at the front, so the first entry is the newest, as `assq' reads it).  Rebuilt
;;; when the alist object changes.
(define *cert-libdefs-cache* (cons 'none #f))
(define (cert--libdef-entry h)
  (let ((defs (library-definitions *library*)))
    (if (not (eq? (car *cert-libdefs-cache*) defs))
        (let ((t (make-strong-eqv-hash-table)))
          (for-each (lambda (e)
                      (if (and (pair? e) (not (hash-table-ref/default t (car e) #f)))
                          (hash-table-set! t (car e) e)))
                    defs)
          (set! *cert-libdefs-cache* (cons defs t))))
    (hash-table-ref/default (cdr *cert-libdefs-cache*) h #f)))

(define (cert--defined-head? x)
  (and (symbol? x)
       (or (hash-table-ref/default *theorem-table* x #f)
           (hash-table-ref/default *functoid-registry* x #f)
           (cert--libdef-entry x)
           (pair? (cert--declaration-parts x)))
       #t))

;;; WHAT ELSE IS DECLARED OF A NAME (KREPAIR, 2026-12-17).  Until this date a record knew nothing of the
;;; structures: with (op uqf RR NN) changed to (op uqf NN NN) a theorem proved by the typing of the slot
;;; was installed from its old record, and FALSITY followed (agent U).  A checker looks a name up in the
;;; tables below, besides the theorems, the functoids and the definitions; each entry found is one part
;;; of what the name means.
;;;   *declared-structures*   the predicate IS-X or the class X: slots, domains, parent.  (The laws are in
;;;                           the definition of IS-X, a statement, and IS-X is followed from here.)
;;;   *accessor-index*        a slot: its number
;;;   *projection-names*      a projection of a functor: the functor and the slot
;;;   *defined-operators*     the axiom of def-operator, when no definition of the library holds it
;;;   *checked-definitions*   the axioms of its definition, when the library's definitions do not give them
;;;                           (the class X of a structure, IS-HOM-X, MAGNITUDE, ..); also when a theorem or a
;;;                           functoid has the name, which hid them until 2026-12-17 (agent X)
;;;   -1                      the definition is lost: a statement of it was retracted or overwritten
;;;   -2                      the statement of that name is asserted only (a predicate is then not read)
;;; `cert-kernel-tables-audit' below finds a table that a kernel file reads and that nobody placed.
(define (cert--declaration-parts h)
  (append
   (let ((e (hash-table-ref/default *declared-structures* h #f))) (if e (list e) '()))
   (let ((e (hash-table-ref/default *accessor-index* h #f))) (if e (list (car e)) '()))
   (let ((e (hash-table-ref/default *projection-names* h #f))) (if e (list e) '()))
   (let* ((e (and (constant-head? h) (assq h *defined-operators*))) (l (and e (cert--libdef-entry h))))
     (if (and e (not (and l (assq (cdr e) (filter pair? (cdr l))))))
         (list e (hash-table-ref/default *theorem-table* (cdr e) #f)) '()))
   (let ((e (hash-table-ref/default *checked-definitions* h #f)))
     (if (and e (not (cert--libdef-entry h))
              (not (and *cert-read-as-prior?* (or (hash-table-ref/default *theorem-table* h #f) (hash-table-ref/default *functoid-registry* h #f)))))
         (list e) '()))
   (if (lost-definition? h) (list -1) '())
   (if (and (hash-table-ref/default *theorem-table* h #f) (eq? (provenance-of h) 'asserted)) (list -2) '())))

(define (cert--part->datum p)
  (if (and (vector? p) (= (vector-length p) 4) (structure-def? (vector-ref p 2)))
      (list 'structure (vector-ref p 0) (vector-ref p 1) (structure-def-slots (vector-ref p 2)) (vector-ref p 3))
      p))

;;; The defined heads a formula (or a functoid body) mentions, in no order.  A
;;; functoid RECORD (a lambdoid) is walked through its bindings and body.
(define (cert--heads-in x)
  (let ((seen (make-strong-eqv-hash-table)) (acc '()))
    (let walk ((y x))
      (cond ((symbol? y)
             (if (and (not (hash-table-ref/default seen y #f)) (cert--defined-head? y))
                 (begin (hash-table-set! seen y #t) (set! acc (cons y acc)))))
            ((functoid? y) (walk (functoid-bindings y)) (walk (functoid-body y)))
            ((and (vector? y) (= (vector-length y) 4) (structure-def? (vector-ref y 2)))   ; a declared structure:
             (walk (vector-ref y 1)) (walk (vector-ref y 3))            ; its other name, its parent, and of each
             (for-each (lambda (s) (walk (car s)) (walk (cddr s)))      ; slot the name and the classes, not the kind
                       (structure-def-slots (vector-ref y 2))))
            ((pair? y) (walk (car y)) (walk (cdr y)))
            ((vector? y) (for-each walk (vector->list y)))))
    acc))

;;; The objects H's definition is made of (see above), '() when it has none.
(define (cert--definition-parts h)
  (let ((f (hash-table-ref/default *functoid-registry* h #f))
        (e (cert--libdef-entry h)))
    (append (if f (list (cadr f)) '())
            (if e
                (map (lambda (ax)
                       (or (hash-table-ref/default *theorem-table* (car ax) #f) (cdr ax)))
                     (filter pair? (cdr e)))
                '())
            (let ((thm (hash-table-ref/default *theorem-table* h #f)))
              (if (and thm (not e) (eq? (provenance-of h) 'definitional))
                  (list thm)
                  '()))
            (cert--declaration-parts h))))

;;; name -> #(parts children D-hash S-hash), valid while the parts are the same objects.
(define *cert-def-memo* (make-strong-eqv-hash-table))
(define (cert--def-entry h)
  (let* ((parts (cert--definition-parts h))
         (m (hash-table-ref/default *cert-def-memo* h #f)))
    ;; (the tree's `every' takes ONE list: deduction-graphs.scm)
    (if (and m
             (let same? ((a (vector-ref m 0)) (b parts))
               (cond ((null? a) (null? b))
                     ((null? b) #f)
                     (#t (and (eq? (car a) (car b)) (same? (cdr a) (cdr b)))))))
        m
        (let ((v (vector parts
                         (let ((acc '()))
                           (for-each (lambda (p)
                                       (for-each (lambda (c) (if (not (memq c acc)) (set! acc (cons c acc))))
                                                 (cert--heads-in p)))
                                     parts)
                           acc)
                         #f #f)))
          (hash-table-set! *cert-def-memo* h v)
          v))))

(define (cert--def-children h) (vector-ref (cert--def-entry h) 1))

;;; The closure computations of this image, and the CPU time they took (ms, from
;;; `runtime', seconds), for the load summary's measurement line.
(define *cert-closure-calls* 0)
(define *cert-closure-ms* 0)

;;; A record's defs: the closure, sorted by name.
(define (cert--defs-closure stmt name)
  (let ((t0 (runtime))
        (seen (make-strong-eqv-hash-table))
        (acc '()))
    (let visit ((hs (cert--heads-in stmt)))
      (for-each (lambda (x)
                  (if (and (not (eq? x name)) (not (hash-table-ref/default seen x #f)))
                      (begin (hash-table-set! seen x #t)
                             (set! acc (cons x acc))
                             (visit (cert--def-children x)))))
                hs))
    (let ((r (sort acc (lambda (a b) (string<? (symbol->string a) (symbol->string b))))))
      (set! *cert-closure-calls* (+ *cert-closure-calls* 1))
      (set! *cert-closure-ms* (+ *cert-closure-ms* (* 1000 (- (runtime) t0))))
      r)))

;;; The name the defs list had since 2026-09-25; now the closure.
(define (cert--defs-of stmt name) (cert--defs-closure stmt name))

;;; The hash of a DEFINED HEAD in a record's defs.  A library-definitions entry:
;;; `D'+ the hash of its defining axioms, names and installed statements (all of
;;; them: a def-constant may have several, and at most one carries the head's
;;; name).  Otherwise what `cert-name-hash' says: T for a theorem named like the
;;; head, F for a functoid.  When the name has declarations (`cert--declaration-parts'), `S'+ the hash of
;;; that and of them.
(define (cert-def-hash h)
  (let ((base (cert--def-hash-plain h)) (d (cert--declaration-parts h)))
    (if (null? d)
        base
        ;; reading a prior record, D has the form it was written in: computed, the memo neither read nor written
        (let ((s (if *cert-read-as-prior?*
                     (cert-md5 (cert-canon (cons h (map cert--part->datum d))))
                     (let ((m (cert--def-entry h)))
                       (if (not (vector-ref m 3))
                           (vector-set! m 3 (cert-md5 (cert-canon (cons h (map cert--part->datum d))))))
                       (vector-ref m 3)))))
          (string-append "S" (cert-md5 (string-append base s)))))))

(define (cert--def-hash-plain h)
  (let ((e (cert--libdef-entry h)))
    (if e
        (let ((m (cert--def-entry h)))
          (or (vector-ref m 2)
              (let ((hsh (string-append
                          "D" (cert-md5 (cert-canon
                                         (map (lambda (ax)
                                                (list (car ax)
                                                      (or (hash-table-ref/default *theorem-table* (car ax) #f)
                                                          (cdr ax))))
                                              (filter pair? (cdr e))))))))
                (vector-set! m 2 hsh)
                hsh)))
        (cert-name-hash h))))

;;; WHAT THE THEOREM'S OWN NAME MEANS BESIDES THE THEOREM (2026-12-17), `N': its functoid, its definition, its
;;; declarations and its kind as a constant; the statement itself is the record's.  A record left its
;;; own name out, and a proof could rest on a functoid or a structure of that name unseen (agent X).  It
;;; is computed before the theorem is installed, and after: nothing in it depends on that.
(define (cert--own-parts name)
  (let ((f (hash-table-ref/default *functoid-registry* name #f)) (e (cert--libdef-entry name))
        (c (hash-table-ref/default *checked-definitions* name #f)))
    (append (if f (list (list 'functoid (car f) (cadr f))) '())
            (if e (list (cons 'definition (filter pair? (cdr e)))) '())
            (if c (list (cons 'checked c)) '())
            (let ((s (hash-table-ref/default *declared-structures* name #f))) (if s (list s) '()))
            (let ((s (hash-table-ref/default *accessor-index* name #f))) (if s (list (list 'slot (car s))) '()))
            (let ((s (hash-table-ref/default *projection-names* name #f))) (if s (list (list 'projection s)) '()))
            (let ((s (and (constant-head? name) (assq name *defined-operators*)))) (if s (list (list 'operator s)) '()))
            (if (constant-symbol? name) (list (list 'constant (constant-head? name))) '()))))
(define (cert-own-hash name)
  (string-append "N" (cert-md5 (cert-canon (cons name (map cert--part->datum (cert--own-parts name)))))))

;;; Only the name itself (2026-12-16).  An asserted X-rev that the proof of X cited used to count as
;;; X's own companion, for it had become that by the time the record was written, and left the bill.
(define (cert--self? c name) (eq? c name))

;;; THE CITATIONS OF A RECORD: (NAME . HASH), the hash of the statement as it was CITED, which is not
;;; always the one the name has at the end of the proof.  A name cited with two statements gives two
;;; entries, and the record is then valid nowhere.  A name known from the typed commands alone has the
;;; hash it has now.
(define (cert--cites name)
  (append-map
   (lambda (c)
     (let ((hs (filter-map (lambda (e) (and (eq? (vector-ref e 0) c) (vector-ref e 4)
                                            (if (eq? (vector-ref e 4) (hash-table-ref/default *theorem-table* c #f))
                                                (cert-name-hash c)
                                                (string-append "T" (cert-statement-hash (vector-ref e 4))))))
                           *pd-last-entries*)))
       (map (lambda (h) (cons c h)) (if (pair? hs) (delete-duplicates hs equal?) (list (cert-name-hash c))))))
   *pd-last-citations*))          ; its own name too: such a record is good nowhere (2026-12-17)

;;; WHAT THE CITATIONS OWED.  `owed' lists (NAME . BILL) for the cited names that had a bill when they
;;; were cited, `billed' (NAME . HASH) for the names on the record's bill.  A name in neither owed
;;; nothing.  A record written before 2026-12-16 has no such fields, and is good only if its bill is empty.
;;; The answer is why the record does not fit what is installed here, or #f.
(define (cert--standing-fault rec)
  (define (syms l) (sort (map symbol->string l) string<?))
  (let ((bill (cert-rec-field rec 'bill)) (owed (cert-rec-field rec 'owed)) (billed (cert-rec-field rec 'billed)))
    (cond ((find-first (lambda (b) (let ((h (assq b billed))) (not (and h (cert-hash=? (cdr h) (cert-name-hash b)))))) bill)
           => (lambda (b) (string-append "the recorded bill names " (symbol->string b) ", which is another statement here")))
          ((find-first (lambda (p) (let ((o (assq (car p) owed)))
                                     (not (equal? (syms (debt-of (car p))) (if o (syms (cdr o)) '())))))
                       (cert-rec-field rec 'cites))
           => (lambda (p) (string-append "what " (symbol->string (car p)) " owes has changed")))
          (#t #f))))

;;; THE DECLARATIONS A PROOF RESTS ON (KREPAIR, 2026-12-17).  A checker looks a name up because it stands
;;; in a sequent of the proof or in the rule, or in the definition of such a name; so the record names
;;; every declared name of every sequent and rule of the proof, with the closure of their definitions and
;;; with the names the checkers noted (a declared structure is not noted: some readers go through all of them).  This does not ask the checkers to note what they read: a new
;;; reader, or one that answers from a memo, cannot leave a name out.  A registered constant without a
;;; definition is entered with its kind, the one thing the prover knows of it.  The names already in
;;; `defs' are not repeated.
(define (cert--vocabulary ps)
  (let ((syms (make-strong-eqv-hash-table)) (wffs (make-strong-eqv-hash-table)))
    (define (walk y)
      (cond ((symbol? y) (hash-table-set! syms y #t))
            ((pair? y) (walk (car y)) (walk (cdr y)))
            ((wff? y)
             (if (not (hash-table-ref/default wffs y #f))
                 (begin (hash-table-set! wffs y #t) (walk (wff-formula y)))))
            ((functoid? y) (walk (functoid-bindings y)) (walk (functoid-body y)))
            ((vector? y) (for-each walk (vector->list y)))))
    (define (walk-node n)
      (if (not (hash-table-ref/default wffs n #f))
          (begin (hash-table-set! wffs n #t)
                 (walk (sequent-node-assumptions n)) (walk (sequent-node-assertion n)))))
    (if ps
        (begin
          (walk-node (proof-state-root ps))
          (for-each (lambda (infn)
                      (walk (inference-node-rule infn))
                      (walk-node (inference-node-conclusion infn))
                      (for-each walk-node (inference-node-hypotheses infn)))
                    (dg-inference-nodes (proof-state-dg ps)))))
    (hash-table-keys syms)))

(define (cert-decl-hash h)
  (let ((x (cert-def-hash h)) (k (constant-head? h)))
    (cond ((not (equal? x "-")) x)
          (k (string-append "K" (cert-md5 (if (memq k '(functoid accessor)) (symbol->string k) "constant"))))
          (#t "-"))))

(define (cert--decls ps name uses defs)          ; -> ((NAME . HASH) ..), sorted
  (let* ((vs (pd-union (append-map cert--heads-in (cert--own-parts name))        ; what its own name means
                       (pd-union (map car uses) (cert--vocabulary ps))))
         (have (make-strong-eqv-hash-table)) (acc '()))
    (for-each (lambda (p) (hash-table-set! have (car p) #t)) defs)
    (hash-table-set! have name #t)                        ; its own entry is written apart: cert-own-hash
    (set! acc (list (cons name (cert-own-hash name))))
    (for-each (lambda (n)
                (if (not (hash-table-ref/default have n #f))
                    (let ((h (cert-decl-hash n)))
                      (hash-table-set! have n #t)
                      (if (not (equal? h "-")) (set! acc (cons (cons n h) acc))))))
              (append vs (cert--defs-closure vs name)))
    (sort acc (lambda (a b) (string<? (symbol->string (car a)) (symbol->string (car b)))))))

;;; Why the declarations of a record do not fit what is declared here, or #f.  A record without the list is
;;; refused, from whatever kernel it is.
(define (cert--declaration-fault rec) (cert--read-as-written rec (lambda () (cert--declaration-fault-1 rec))))
(define (cert--declaration-fault-1 rec)
  (let ((e (assq 'decls (cdddr rec))))
    (cond ((and e (not (assq (cert-rec-name rec) (cdr e)))
                (not (and (cert--prior-record? rec) (null? (cert--own-parts (cert-rec-name rec))))))
           "the record does not say what its own name means")
          (e (let ((p (find-first (lambda (p) (not (cert-hash=? (if (eq? (car p) (cert-rec-name rec)) (cert-own-hash (car p)) (cert-decl-hash (car p)))
                                                                (cdr p)))) (cdr e))))
               (and p (string-append "declaration of " (symbol->string (car p)) " changed"))))
          (#t "no list of the declarations the proof rests on"))))

;;; EVERY TABLE THAT A KERNEL FILE READS is in one of these two lists; the suite compares them with the
;;; sources, so a new one is placed or the suite fails.  First those whose entry for a name is part of
;;; its hash (theorems, provenance and constants included: cert-name-hash, `cites', `owed', cert-decl-hash).
(define *cert-recorded-tables*
  '(*theorem-table* *functoid-registry* *checked-definitions* *accessor-index* *projection-names*
    *declared-structures* *constant-registry* *provenance* *macete-table*))
;;; Then those that say nothing of what a name means: what an answer was once computed from a table above;
;;; what stops a command before it installs; what the reader is shown; counts.
(define *cert-unrecorded-tables*
  '(*pi--object-def-memo* *chk-theorem-index* *chk-objdef-index* *rkw--def-memo* *rkw--fv-memo* *lemma-fingerprint-memo* *dg-good-binders* *rule-checkers*
    *asserted-statements* *mark-licences* *definition-witnesses* *mentioned-symbols* *installed-binder-names*
    *installed-free-symbols* *rev-companion-source* *view-specialized-source* *theorem-source*
    *accessor-display* *books* *glosses* *pss-topics* *reference-anchors* *rests-on-graph* *theorem-aliases* *warrants*
    *rules-applied* *def-audit-hits*
    ;; names retracted and not installed again: provenance-of says `retracted' of a name no record can cite
    *retracted-theorem-names*))
;;; The tables that the kernel files reach through procedures of OTHER files, and why no record names them.
(define *cert-reached-tables*
  '(;; they choose which theorem or rewrite rule a command applies; the proof then uses it by name, and that name is
    ;; recorded (`uses': the statement of a slot equation, the component of a projection)
    *structure-instances* *functor-projections* *ambiguous-accessors* *operators*
    ;; the bill of a cited name: a record holds the bill itself (`owed'), and it is compared when it is read.
    ;; *view-obligations*: a companion whose view is not proved owes the typing
    *view-obligations* *view-as-table* *view-companion-view* *proof-debt* *proof-debt-statement* *proof-oracles*
    *proof-all-citations* *proof-citation-graph*
    ;; the declared structures by name, read for the names of their slots; the command that writes an entry writes
    ;; the same declaration into *declared-structures*, which is recorded
    *structure-table*
    ;; reached through sp and qed, which vnb-create-num-theorem of arith-eval runs: what a finished proof leaves
    ;; behind, and values computed from recorded tables; no rule reads them
    *cc-graph-mints* *cc-graph-records* *cc-kernel-bill* *cc-kernel-citations* *cc-kernel-oracles* *cert-def-memo*
    *cert-fhash-memo* *cert-hash-memo* *certified-theorems* *dk-owed-typing-cache* *inference-citations* *ps-closed-names* *started-proofs*
    *statement-names* *proof-mints-table* *proof-script-table* *proof-start-counter* *proof-live-trace* *certifications*
    ;; the kernel binding snapshot (kernel-snapshot.scm), reached through qed's core replay hook: names -> the
    ;; procedure objects and tables the kernel files bound; compared, never read by a rule
    *ks-table* *ks-kernel-assigned*
    ;; display
    *notation-profiles*))
;;; Every table a kernel file names, or reaches through the procedures it calls, the procedures those call, and so on
;;; (2026-12-17: until then only the tables it names).  By the program's text: a name stands for every top-level
;;; definition of it outside the proof files, and *HOOK* for every assignment; a quoted name is not followed.
;;; Lists held in a variable are not looked for.
(define (cert-kernel-tables-audit)                ; -> the tables read and not placed, '() when all are
  (define texts (make-strong-eqv-hash-table))     ; name -> the top-level forms that define or assign it
  (define (read-forms f use)
    (call-with-input-file (string-append *prover-dir* f ".scm")
      (lambda (p) (let loop () (let ((x (read p))) (if (not (eof-object? x)) (begin (use x) (loop))))))))
  (for-each (lambda (f)
              (if (and (string? f) (not (string-prefix? "theorem-library/" f)) (not (member f *cert-kernel-files*))
                       (file-exists? (string-append *prover-dir* f ".scm")))
                  (read-forms f (lambda (x)
                    (if (and (pair? x) (memq (car x) '(define set! define-integrable)) (pair? (cdr x)))
                        (let ((n (if (pair? (cadr x)) (caadr x) (cadr x))))
                          (if (and (symbol? n) (or (not (eq? (car x) 'set!)) (char=? (string-ref (symbol->string n) 0) #\*)))
                              (hash-table-set! texts n (cons (cdr x) (hash-table-ref/default texts n '()))))))))))
            (environment-lookup *driver-kit-env* '*vnb-files*))
  (let ((seen (make-strong-eqv-hash-table)))
    (define (table? s)
      (let ((n (symbol->string s)))
        (and (> (string-length n) 2) (char=? (string-ref n 0) #\*) (environment-bound? *driver-kit-env* s)
             (environment-assigned? *driver-kit-env* s)
             (hash-table? (environment-lookup *driver-kit-env* s)))))
    (define (walk x)
      (cond ((and (pair? x) (eq? (car x) 'quote)) 'data)
            ((pair? x) (walk (car x)) (walk (cdr x)))
            ((and (symbol? x) (not (hash-table-ref/default seen x #f)))
             (hash-table-set! seen x (if (table? x) 'table 'name))
             (for-each walk (hash-table-ref/default texts x '())))))
    (for-each (lambda (f) (read-forms f walk)) *cert-kernel-files*)
    (filter (lambda (s) (and (eq? (hash-table-ref seen s) 'table)
                             (not (or (memq s *cert-recorded-tables*) (memq s *cert-unrecorded-tables*) (memq s *cert-reached-tables*)))))
            (hash-table-keys seen))))

;;; The hash of a USED macete name: cert-name-hash (T / F) when it is a theorem
;;; or a functoid; else `M'+ the hash of the rule the macete checker reads for it
;;; (rule-checkers-rewrite.scm: an accessor's (ACC s) -> (NTH k s), a functor
;;; projection's component), computed WITHOUT the checker's memo, which keys a
;;; non-theorem on #f and would answer a redefinition from the old reading.
(define (cert-use-hash name)
  (let ((h (if (hash-table-ref/default *declared-structures* name #f) (cert-def-hash name) (cert-name-hash name))))
    (if (not (equal? h "-"))
        h
        (let ((d (rkw--macete-definition/compute name #f)))
          (if d
              (string-append "M" (cert-md5 (cert-canon (cons name d))))
              "-")))))

;;; A -rev companion is recorded as its SOURCE (the user's decision, 2026-11-12, EXAM-SLICE
;;; finding): which of a definition and its -rev the rewriter reaches first depends on what
;;; ran earlier in the image, so recording the name that fired made the uses list a function
;;; of the load's history (130 records flipped between a sliced night and the single exam).
;;; The companion's statement is minted from its source's, so the source's hash covers it.
;;; A record written before this change still lists the -rev with the -rev's hash; it stays
;;; valid (the validator hashes the names recorded) until an exam rewrites it.
(define (cert--uses-of name)
  (let loop ((cs *proof-used-defs*) (acc '()))
    (if (null? cs)
        (sort acc (lambda (a b) (string<? (symbol->string a) (symbol->string b))))
        (let ((c (or (rev-companion-source (car cs)) (car cs))))
          (loop (cdr cs)
                (if (or (cert--self? c name) (memq c acc)) acc (cons c acc)))))))

;;; The record for NAME, just proven (called by qed--guarded after the ledger).
(define (cert-make-record name bill)
  (let* ((stmt (hash-table-ref/default *theorem-table* name #f))
         (cites (cert--cites name))
         (defs (map (lambda (c) (cons c (cert-def-hash c))) (cert--defs-closure stmt name)))
         (uses (map (lambda (c) (cons c (cert-use-hash c))) (cert--uses-of name))))
    (list name (cert-statement-hash stmt) stmt
          (cons 'cites cites)
          (cons 'defs defs)
          (cons 'uses uses)
          (cons 'decls (cert--decls *ps* name uses defs))
          (cons 'own-oracles (graph-oracles *ps*))
          (cons 'bill bill)
          (cons 'owed (let loop ((es *pd-last-entries*) (acc '()))
                        (cond ((null? es) (reverse acc))
                              ((null? (vector-ref (car es) 3)) (loop (cdr es) acc))
                              (else (let* ((n (vector-ref (car es) 0)) (o (assq n acc)))
                                      (loop (cdr es)
                                            (cons (cons n (pd-union (if o (cdr o) '()) (vector-ref (car es) 3)))
                                                  (if o (delete o acc) acc))))))))
          (cons 'billed (map (lambda (c) (cons c (cert-name-hash c))) bill))
          (cons 'oracles (hash-table-ref/default *proof-oracles* name '()))
          (list 'kernel (cert-kernel-hash)))))
;;; No date and no host in a record or a file header (the user's decision, 2026-09-30):
;;; they made every exam rewrite all 482 files (insertions = deletions), so a changed
;;; certificate could not be told from an unchanged one in git.  The last exam and its
;;; host are in ~/mailbox/metrics/last-exam.json and the ledger.

;;; Why RECORD is not valid here, or #f when it is.  STMT is the statement `sp'
;;; computed in this load (it hashes to the record's); by default the record's own.
;;; The defs are read exactly as the writer computes them: every recorded def must
;;; hash as it does here (cert-def-hash), and every name of the definition closure
;;; of the statement computed HERE must be recorded (a record written before
;;; 2026-10-17 has only the heads the statement mentions).
(define (cert-record-invalid-reason rec #!optional stmt)
  (cert--read-as-written rec
    (lambda () (cert--record-invalid-reason-1 rec (if (default-object? stmt) (cert-rec-statement rec) stmt)))))
(define (cert--record-invalid-reason-1 rec stmt)
  (cond ((not (cert-kernel-acceptable? (cert-rec-field1 rec 'kernel))) "kernel changed")
        ((not (assq 'uses (cdddr rec))) "no uses list")
        ((find-first (lambda (p) (not (cert-hash=? (cert-name-hash (car p)) (cdr p))))
                     (cert-rec-field rec 'cites))
         => (lambda (p) (string-append "statement of " (symbol->string (car p)) " changed")))
        ((cert--standing-fault rec))
        ((find-first (lambda (p) (not (cert-hash=? (cert-def-hash (car p)) (cdr p))))
                     (cert-rec-field rec 'defs))
         => (lambda (p) (string-append "definition of " (symbol->string (car p)) " changed")))
        ((let ((recorded (cert-rec-field rec 'defs)))
           (find-first (lambda (n) (not (assq n recorded)))
                       (cert--defs-closure stmt
                                           (cert-rec-name rec))))
         => (lambda (n) (string-append "definition closure: " (symbol->string n) " not in the record")))
        (#t
         (let uloop ((us (cert-rec-field rec 'uses)))
           (cond ((null? us) (cert--declaration-fault rec))
                 ((not (cert-hash=? (cert-use-hash (caar us)) (cdar us)))
                  (string-append "uses changed: " (symbol->string (caar us))))
                 (#t (uloop (cdr us))))))))

;;; ---------------------------------------------------------------- the store
(define (cert--ensure-dir! dir)
  (if (not (file-directory? dir))
      (let ((parent (directory-namestring
                     (->pathname (substring dir 0 (- (string-length dir) 1))))))
        (if (and (> (string-length parent) 1) (not (string=? parent dir)))
            (cert--ensure-dir! parent))
        (if (not (file-directory? dir)) (make-directory dir)))))

;;; An inexact (floating) number anywhere in X.  No record written by a load holds one: a statement
;;; with one is refused by validate-wff! (wff.scm, 2026-12-19), and 0.1 read back is not 1/10.
(define (cert--inexact-in? x)
  (cond ((number? x) (not (exact? x)))
        ((pair? x) (or (cert--inexact-in? (car x)) (cert--inexact-in? (cdr x))))
        ((vector? x) (any cert--inexact-in? (vector->list x)))
        (else #f)))

;;; -> (header . records), or #f when the file has no certificate.
;;; A store holding an inexact number is refused whole, and says so (2026-12-19).
(define (cert-read-file f)
  (let ((p (cert-path f)))
    (and (file-exists? p)
         (let ((r (call-with-current-continuation
                   (lambda (k)
                     (with-exception-handler
                      (lambda (e) (k #f))                 ; an unreadable store is no store
                      (lambda ()
                        (call-with-input-file p
                          (lambda (port)
                            (let ((header (read port)))
                              (if (not (and (pair? header) (eq? (car header) 'vnb-certificate-file)))
                                  #f
                                  (let loop ((acc '()))
                                    (let ((r (read port)))
                                      (if (eof-object? r)
                                          (cons header (reverse acc))
                                          (loop (cons r acc)))))))))))))))
           (cond ((and r (cert--inexact-in? r))
                  (display ";VNB certificates: the store of ") (display f)
                  (display " holds an inexact (floating) number; it is not read.") (newline)
                  #f)
                 ((and r (any (lambda (rec) (and (pair? rec) (pair? (cdr rec)) (pair? (cddr rec))
                                                 (cert--accessor-arity-fault (caddr rec))))
                              (cdr r)))
                  (display ";VNB certificates: the store of ") (display f)
                  (display " states a structure accessor applied to other than one argument; it is not read.") (newline)
                  #f)
                 (else r))))))

;;; A structure accessor applied to other than one argument, in the statement E of a record (2026-12-19;
;;; validate-wff! refuses the same at every install).
(define (cert--accessor-arity-fault e)
  (and (pair? e)
       (or (and (symbol? (car e)) (eq? (hash-table-ref/default *constant-registry* (car e) #f) 'accessor)
                (not (and (list? e) (= (length e) 2))))
           (and (list? e) (any cert--accessor-arity-fault e)))))

(define (cert-write-file! f records)
  (let* ((p (cert-path f))
         (tmp (string-append p ".tmp")))
    (cert--ensure-dir! (directory-namestring (->pathname p)))
    (call-with-output-file tmp
      (lambda (port)
        (write-string ";;; VNB proof certificates for " port)
        (write-string f port)
        (write-string ".scm -- written by a load that proved them; do not edit.\n" port)
        (write (list 'vnb-certificate-file f
                     (list 'kernel (cert-kernel-hash))
                     (list 'count (length records)))
               port)
        (newline port)
        (for-each (lambda (r) (write r port) (newline port)) records)))
    (rename-file tmp p)
    p))

;;; ---------------------------------------------------------------- session state
(define *certified-theorems* (make-equal-hash-table))   ; name -> (file), the store file the record came from
(define *cert-session-proven* 0)         ; proofs that RAN in this session (load-list files)
(define *cert-session-certified* 0)      ; theorems installed from a certificate
(define *cert-uncovered* '())            ; strict: (name-or-hash . reason), newest first
(define *cert-fallbacks* '())            ; (file . reason), newest first
(define *cert-files-written* 0)
(define *cert-console* #f)               ; the load's real output port

(define (certified-theorem? name) (and (hash-table-ref/default *certified-theorems* name #f) #t))

;;; per file
(define *cert-file* #f)                  ; load-list key of the proof file being loaded
(define *cert-file-mode* 'off)
(define *cert-records* '())              ; ((record . used?) ...) read from the store
(define *cert-new-records* '())          ; the file's records in install order, reversed
(define *cert-changed?* #f)              ; a record was written anew in this pass
(define *cert-skip* #f)                  ; #f | (certified NAME) | (uncovered HASH NAME-or-#f)
(define *cert-escape* #f)                ; aborts the current top-level form
(define *cert-no-escape* #f)             ; set by a rewritten body around its `sp'
(define *cert-loader-error* #f)          ; why the certified pass failed, or #f
(define *cert-installed* '())            ; names installed by this pass (either path)

(define (cert-proof-running?) (not *cert-skip*))

(define (cert--say . parts)
  (let ((port (or *cert-console* (current-output-port))))
    (for-each (lambda (p) (display p port)) parts)
    (newline port)))

;;; ---------------------------------------------------------------- installing
;;; Install NAME : STMT (the statement `sp' computed in THIS load, which hashes
;;; to the record's) from RECORD.  Exactly what cmd-qed and qed--guarded do from
;;; the statement, minus the proof: the theorem through add-theorem!
;;; (install-theorem! mints the -rev companion and stamps both), the name on
;;; *proven-theorem-names*, and the ledger's three tables.  The bill and the
;;; oracles are recomputed from the recorded citations exactly as
;;; record-proof-debt! computes them, so a cited name whose provenance changed
;;; since the exam (proven -> asserted) shows on the bill; the recorded bill is
;;; compared and a difference is printed.  No script, no mint record, no live
;;; trace: the entry in *certified-theorems* is the mark that the proof is absent.
(define (install-from-certificate! rec stmt)
  (if (not (equal? (cert-rec-hash rec) (cert-statement-hash stmt)))      ; whoever calls (2026-12-15)
      (error "install-from-certificate!: the record is of another statement:" (cert-rec-name rec)))
  (let ((why (or (cert--standing-fault rec) (cert--declaration-fault rec))))
    (if why (error (string-append "install-from-certificate!: " why ":") (cert-rec-name rec))))
  (let* ((name  (cert-rec-name rec))
         (cites (map car (cert-rec-field rec 'cites))))
    (license-mark! name 'certified stmt)
    (fluid-let ((*current-provenance* 'certified))
      (add-theorem! *library* name stmt))
    (register-proven-theorem! name)
    (table-set! *proof-all-citations* name (filter (lambda (c) (not (eq? c name))) cites))
    (table-set! *proof-citation-graph* name
      (filter (lambda (c) (and (not (eq? c name))
                               (not (eq? (provenance-of c) 'definitional))))
              cites))
    (table-set! *proof-oracles* name
      (let loop ((cs cites) (ors (cert-rec-field rec 'own-oracles)))
        (if (null? cs) ors (loop (cdr cs) (pd-union ors (oracles-of (car cs)))))))
    ;; the cited names, and the installed statements among the names the kernel saw used (2026-12-16)
    (let ((bill (let loop ((cs (append cites
                                       (filter (lambda (c) (hash-table-ref/default *theorem-table* c #f))
                                               (map car (cert-rec-field rec 'uses)))
                                       ))
                           (bill (cert-rec-field rec 'bill)))         ; as it is: no name leaves it
                  (cond ((null? cs) bill)
                        ((eq? (pd-root-of (car cs)) name) (loop (cdr cs) bill))      ; no bill of its own yet
                        (else (loop (cdr cs) (pd-union bill (debt-of (car cs)))))))))
      (pd-store-bill! name bill)
      (table-set! *certified-theorems* name (list (or (cert-rec-field1 rec 'date) "the store")))
      (set! *cert-session-certified* (+ *cert-session-certified* 1))
      (let ((port (or *cert-console* (current-output-port))))
        (cert--with-output-to-port port
          (lambda ()
            (announce-proof-debt name bill "certified")
            (if (not (equal? (sort (map symbol->string bill) string<?)
                             (sort (map symbol->string (cert-rec-field rec 'bill)) string<?)))
                (begin (display ";;   (the exam's bill was ")
                       (pd-display-set (cert-rec-field rec 'bill))
                       (display "; a cited name changed provenance since)")
                       (newline))))))
      name)))

(define (cert--with-output-to-port port thunk)
  (parameterize ((current-output-port port)) (thunk)))

;;; THE GATED PORT (2026-10-17).  Writes reach *cert-gate-target* unless a
;;; skipped proof is IN PROGRESS -- *cert-skip* is (certified NAME) or (uncovered
;;; ...): its steps would print about a proof that is not there -- and are dropped
;;; while it is.  After the skipped proof's qed (the state (closed NAME)) the gate
;;; is open: what follows a qed is metadata (topic!, gloss!, warnings) and, under
;;; the load, no `show' dump.  The gate is read at every write, so a form that
;;; starts in a skip state and then runs a proof of its own shows that proof's
;;; output.
(define *cert-gate-target* #f)
(define (cert--gate-open?)
  (and *cert-gate-target*
       (or (not *cert-skip*) (eq? (car *cert-skip*) 'closed))))
(define cert--gated-port-type
  (make-textual-port-type
   `((write-char ,(lambda (port ch)
                    (if (cert--gate-open?) (write-char ch *cert-gate-target*))
                    1))
     (write-substring ,(lambda (port str start end)
                         (if (cert--gate-open?)
                             (write-string (substring str start end) *cert-gate-target*))
                         (- end start)))
     (flush-output ,(lambda (port)
                      (if (cert--gate-open?) (flush-output *cert-gate-target*)))))
   #f))

(define (cert--with-gated-output target thunk)
  (fluid-let ((*cert-gate-target* target))
    (parameterize ((current-output-port (make-textual-port cert--gated-port-type #f)))
      (thunk))))

;;; ---------------------------------------------------------------- the hooks
;;; interactive.scm calls these through *cert-sp-hook*, *cert-qed-hook* and
;;; *cert-record-hook* (it loads before this file).

;;; End of `sp', with *ps* the fresh proof.  Returns normally when the proof is
;;; to be PROVED; otherwise installs (or, in strict, records) and escapes.
;;; FIRST, in every mode, the per-proof list of used macetes is emptied
;;; (deduction-graphs.scm): this hook runs at the end of every `sp', after
;;; start-proof, which applies no rule.
(define (cert--on-sp!)
  (set! *proof-used-defs* '())
  (if (and *cert-file* (memq *cert-file-mode* '(on strict)))
      ;; An error in here is the LOADER's, never the proof's: it fails the pass
      ;; (fallback), it is not swallowed by sp's vnb-guard.
      (call-with-current-continuation
       (lambda (k)
         (with-exception-handler
          (lambda (e)
            (set! *cert-loader-error*
                  (or *cert-loader-error*
                      (string-append "certificate install failed: " (cert--msg e))))
            (set! *ps* #f)
            (if *cert-escape* (*cert-escape* 'escaped) (k 'error)))
          cert--on-sp-1!)))))

(define (cert--on-sp-1!)
  (if #t
      (begin
        ;; A new sp ends any skip state: the skipped proof's qed was inside the
        ;; form the escape aborted.
        (cert--close-skip!)
        (let* ((stmt (cert-qed-statement *ps*))
               (h    (cert-statement-hash stmt))
               (cell (find-first (lambda (c) (and (not (cdr c)) (equal? (cert-rec-hash (car c)) h)))
                                 *cert-records*))
               (rec  (and cell (car cell)))
               (why  (if rec (cert-record-invalid-reason rec stmt) "no certificate for this statement")))
          (if cell (set-cdr! cell #t))
          (cond ((not why)
                 (install-from-certificate! rec stmt)
                 (set! *cert-installed* (cons (cert-rec-name rec) *cert-installed*))
                 (set! *cert-new-records* (cons rec *cert-new-records*))
                 (set! *cert-skip* (list 'certified (cert-rec-name rec)))
                 (set! *ps* *cert-finished-ps*)
                 (cert--escape!))
                ((eq? *cert-file-mode* 'strict)
                 (set! *cert-skip* (list 'uncovered h (and rec (cert-rec-name rec)) why))
                 (set! *ps* *cert-finished-ps*)
                 (cert--escape!))
                (#t
                 (if rec
                     (cert--say ";; certificate of " (cert-rec-name rec)
                                " not valid (" why "): proving it")
                     (cert--say ";; no certificate of " *cert-file*
                                " matches the statement this sp starts: proving it"))
                 'prove))))))

;;; WHAT *ps* HOLDS WHILE A PROOF IS SKIPPED: a FINISHED proof with no focus.
;;; A driver very often closes a proof through a helper -- (define (done! n)
;;; (if (proof-done? *ps*) (begin (qed n) (topic! n 'algebra)) (error ...))) --
;;; and with *ps* #f such a helper errors before its qed and, worse, before its
;;; topic!, gloss! or alias! (224 topics were lost that way in the first strict
;;; load).  With this state `proof-done?' answers #t as it would in off mode after
;;; the proof's last step, so the helper reaches its qed (which the hook handles)
;;; and its metadata; every TACTIC still fails at once, on the absent focus,
;;; before it can reach the kernel.  Built once per image, from a two-step proof
;;; (the only inferences this file causes).
(define *cert-finished-ps*
  (let ((ps (start-proof (make-wff '(IMPLIES (IN cert-dummy-x RR) (IN cert-dummy-x RR))))))
    (cmd-direct-inference ps)
    (cmd-assumption ps)
    (if (not (proof-done? ps))
        (error "certificates: the finished placeholder proof did not close"))
    (make-proof-state (proof-state-dg ps) (proof-state-root ps) #f)))
;;; The placeholder is not a trial: the files that are loaded while it stands in *ps* start proofs and install their
;;; theorems as ever.  `qed' still refuses the placeholder itself (trial-proof?, proof-commands.scm) (2026-12-17).
(set! *in-trial?* (lambda () (and (not (eq? *ps* *cert-finished-ps*)) (trial-proof? *ps*))))

;;; End a skip state whose qed was never evaluated.  An UNCOVERED proof (strict)
;;; is listed by its recorded name, else by its statement hash.
(define (cert--close-skip!)
  (let ((s *cert-skip*))
    (set! *cert-skip* #f)
    (if (and s (eq? (car s) 'uncovered))
        (set! *cert-uncovered*
              (cons (cons (or (caddr s) (string-append "statement " (cadr s)))
                          (string-append *cert-file* ": " (cadddr s)))
                    *cert-uncovered*)))))

(define (cert--escape!)
  (if (and (not *cert-no-escape*) *cert-escape*)
      (*cert-escape* 'escaped)
      'skip))

;;; Top of `qed'.  #t when the qed belongs to a skipped proof (and is handled).
;;; After it the state is (closed NAME): until the next sp, the forms that
;;; follow a skipped proof's qed are the ones that, in off mode, would see the
;;; FINISHED proof in *ps* (a leftover `(display (dk-goal))', a check of the
;;; closed state); here *ps* is #f, so their errors are swallowed too.
(define (cert--on-qed! name)
  (and *cert-file* *cert-skip*
       (let ((s *cert-skip*))
         (set! *cert-skip* #f)
         (case (car s)
           ((certified)
            (if (not (eq? name (cadr s)))
                (set! *cert-loader-error*
                      (or *cert-loader-error*
                          (string-append "qed " (symbol->string name)
                                         " closed the skipped proof of "
                                         (symbol->string (cadr s))))))
            (set! *cert-skip* (list 'closed name))
            #t)
           ((uncovered)
            (set! *cert-uncovered*
                  (cons (cons name (string-append *cert-file* ": " (cadddr s)))
                        *cert-uncovered*))
            (set! *cert-skip* (list 'closed name))
            #t)
           ;; a second qed after a skipped proof's own: in off mode it would install
           ;; the finished proof under another name; here it runs, fails for want of
           ;; a proof, and the qed-failure check sends the file to the fallback
           (else (set! *cert-skip* s) #f)))))

;;; After a qed has installed NAME and announced BILL.
(define (cert--on-record! name bill)
  (set! *cert-session-proven* (+ *cert-session-proven* 1))
  (if *cert-file*
      (begin
        (set! *cert-installed* (cons name *cert-installed*))
        (set! *cert-changed?* #t)
        (set! *cert-new-records* (cons (cert-make-record name bill) *cert-new-records*)))))

(set! *cert-sp-hook* cert--on-sp!)
(set! *cert-qed-hook* cert--on-qed!)
(set! *cert-record-hook* cert--on-record!)

;;; A certified theorem is proven for every purpose that asks: the definedness
;;; certificate's trust test reads provenance through this hook (it lives in
;;; primitive-inferences.scm, which this file does not edit).
(set! *pi-provenance-of*
      (lambda (name)
        (let ((p (provenance-of name)))
          (if (eq? p 'certified) 'proven p))))
(if (not (memq 'certified *provenance-kinds*))
    (set! *provenance-kinds* (append *provenance-kinds* '(certified))))

;;; ---------------------------------------------------------------- defining commands
;;; An error raised while a defining command runs is never swallowed (2026-12-15): it fails
;;; the pass.  In `on' mode the FALLBACK line names the definition and the file is reloaded
;;; with every proof run; in strict mode the load stops at once.  Before, a refused
;;; definition after a skipped proof left no trace but the failure of some later step.
(define *cert-defining* #f)              ; (COMMAND NAME) while a defining command runs
(define *cert-refused-definitions* '())  ; messages, newest first
(define (cert--defining who proc)
  (lambda args
    (fluid-let ((*cert-defining* (or *cert-defining* (list who (if (pair? args) (car args) '())))))
      (apply proc args))))
(define cert--defining-commands
  '(def-constant def-operator def-notation def-predicate def-functoid def-functor def-constructed-functor
    def-by-ord-recursion def-by-nn-recursion def-structure def-substructure
    def-structure-from-clauses def-structure-from-shape-clauses declare-structure
    declare-instance! declare-hom! declare-category! specialize-structure definition-witness!))
(set! def-constant (cert--defining 'def-constant def-constant))
(set! def-operator (cert--defining 'def-operator def-operator))
(set! def-notation (cert--defining 'def-notation def-notation))
(set! def-predicate (cert--defining 'def-predicate def-predicate))
(set! def-functoid (cert--defining 'def-functoid def-functoid))
(set! def-functor (cert--defining 'def-functor def-functor))
(set! def-constructed-functor (cert--defining 'def-constructed-functor def-constructed-functor))
(set! def-by-ord-recursion (cert--defining 'def-by-ord-recursion def-by-ord-recursion))
(set! def-by-nn-recursion (cert--defining 'def-by-nn-recursion def-by-nn-recursion))
(set! def-structure (cert--defining 'def-structure def-structure))
(set! def-substructure (cert--defining 'def-substructure def-substructure))
(set! def-structure-from-clauses (cert--defining 'declare-structure def-structure-from-clauses))
(set! def-structure-from-shape-clauses
      (cert--defining 'declare-structure def-structure-from-shape-clauses))
(set! declare-instance! (cert--defining 'declare-instance! declare-instance!))
(set! declare-hom! (cert--defining 'declare-hom! declare-hom!))
(set! declare-category! (cert--defining 'declare-category! declare-category!))
(set! specialize-structure (cert--defining 'specialize-structure specialize-structure))
(set! definition-witness! (cert--defining 'definition-witness! definition-witness!))

;;; What FORM, whose evaluation raised E, was defining: (COMMAND NAME), or #f.  The second
;;; case is an error in an argument, before the command itself runs.
(define (cert--refused-definition form)
  (or *cert-defining*
      (and (pair? form) (memq (car form) cert--defining-commands)
           (list (car form)
                 (let ((a (if (pair? (cdr form)) (cadr form) '())))
                   (if (and (pair? a) (eq? (car a) 'quote)) (cadr a) a))))))

;;; ---------------------------------------------------------------- the body rewrite
;;; In every BODY (the forms of a lambda, define, let-family, begin, when,
;;; unless, fluid-let) where `(sp X)' is followed, at the same level, by
;;; `(qed N)' with no other sp and no internal define between them, the forms
;;; between become (if (cert-proof-running?) (begin ...)) and the sp becomes
;;; (cert-sp/body X).  Nothing inside a quote is touched.
(define (cert--call? x head) (and (pair? x) (eq? (car x) head) (list? x)))

(define (cert--define-form? x)
  (and (pair? x) (memq (car x) '(define define-syntax define-record-type define-values define-integrable))))

(define (cert--contains-call? x head)
  (cond ((not (pair? x)) #f)
        ((memq (car x) '(quote quasiquote)) #f)
        ((eq? (car x) head) #t)
        (#t (let loop ((l x))
              (cond ((pair? l) (or (cert--contains-call? (car l) head) (loop (cdr l))))
                    (#t #f))))))

;;; The argument E of the one (qed E) inside X when there is exactly one and E is
;;; plain (no sp, qed, set! or define in it); else #f.
(define (cert--qed-arg-in x)
  (let ((found '()))
    (let walk ((y x))
      (cond ((not (pair? y)) 'done)
            ((memq (car y) '(quote quasiquote)) 'done)
            ((and (eq? (car y) 'qed) (list? y) (= (length y) 2))
             (set! found (cons (cadr y) found)))
            (#t (let loop ((l y))
                  (if (pair? l) (begin (walk (car l)) (loop (cdr l))))))))
    (and (= (length found) 1)
         (let ((e (car found)))
           (and (not (cert--contains-call? e 'sp))
                (not (cert--contains-call? e 'qed))
                (not (cert--contains-call? e 'set!))
                (not (cert--contains-call? e 'define))
                e)))))

;;; The forms that follow the qed in the innermost BODY that holds it as an
;;; element -- `(let (...) ... (qed name) (topic! name 'analysis))' gives
;;; ((topic! name 'analysis)) -- so the skipped branch keeps the metadata.  '()
;;; when the qed is not an element of a body (an `if' arm).
(define (cert--qed-tail x)
  (define (body-of y)
    (cond ((not (and (pair? y) (list? y))) #f)
          ((memq (car y) '(quote quasiquote)) #f)
          ((and (memq (car y) '(lambda named-lambda)) (>= (length y) 2)) (cddr y))
          ((and (eq? (car y) 'define) (>= (length y) 2) (pair? (cadr y))) (cddr y))
          ((and (eq? (car y) 'let) (>= (length y) 3) (symbol? (cadr y))) (cdddr y))
          ((and (memq (car y) '(let let* letrec letrec* fluid-let parameterize)) (>= (length y) 2)) (cddr y))
          ((eq? (car y) 'begin) (cdr y))
          ((and (memq (car y) '(when unless)) (>= (length y) 2)) (cddr y))
          (#t #f)))
  (call-with-current-continuation
   (lambda (return)
     (let walk ((y x))
       (if (and (pair? y) (list? y) (not (memq (car y) '(quote quasiquote))))
           (begin
             (let ((b (body-of y)))
               (if b
                   (let find ((l b))
                     (cond ((null? l) 'no)
                           ((cert--call? (car l) 'qed) (return (cdr l)))
                           (#t (find (cdr l)))))))
             (for-each walk y))))
     '())))

;;; The file's own helpers that close a proof: a top-level (define (H ...) ...)
;;; whose body calls qed, directly or through another such helper.
(define *cert-qed-helpers* '())
(define (cert-qed-helpers forms)
  (let loop ((known '()))
    (let ((more (filter-map
                 (lambda (f)
                   (and (pair? f) (eq? (car f) 'define) (pair? (cdr f)) (pair? (cadr f))
                        (symbol? (car (cadr f)))
                        (not (memq (car (cadr f)) known))
                        (or (cert--contains-call? (cddr f) 'qed)
                            (any (lambda (h) (cert--contains-call? (cddr f) h)) known))
                        (car (cadr f))))
                 forms)))
      (if (null? more) known (loop (append more known))))))

;;; The file's own helpers that OPEN a proof (a define whose body calls sp or
;;; another opener, and never qed: a helper that both opens and closes is a
;;; self-contained proof and is neither).
(define *cert-sp-helpers* '())
(define (cert-sp-helpers forms)
  (let ((closers (cert-qed-helpers forms)))
    (let loop ((known '()))
      (let ((more (filter-map
                   (lambda (f)
                     (and (pair? f) (eq? (car f) 'define) (pair? (cdr f)) (pair? (cadr f))
                          (symbol? (car (cadr f)))
                          (not (memq (car (cadr f)) known))
                          (not (memq (car (cadr f)) closers))
                          (not (cert--contains-call? (cddr f) 'qed))
                          (or (cert--contains-call? (cddr f) 'sp)
                              (any (lambda (h) (cert--contains-call? (cddr f) h)) known))
                          (car (cadr f))))
                   forms)))
        (if (null? more) known (loop (append more known)))))))

(define (cert--opener? x)
  (and (pair? x) (list? x)
       (or (and (eq? (car x) 'sp) (= (length x) 2))
           (memq (car x) *cert-sp-helpers*))))

(define (cert--contains-opener? x)
  (or (cert--contains-call? x 'sp)
      (any (lambda (h) (cert--contains-call? x h)) *cert-sp-helpers*)))

(define (cert--qed-helper-call? x)
  (and (pair? x) (memq (car x) *cert-qed-helpers*) #t))

;;; the opener as it runs in a rewritten body: its sp does not escape
(define (cert--opener-form x)
  (if (eq? (car x) 'sp)
      `(cert-sp/body ,(cadr x))
      `(cert-no-escape (lambda () ,x))))

(define (cert-no-escape thunk)
  (fluid-let ((*cert-no-escape* #t)) (thunk)))

;;; A BODY: find each OPENER -- (sp X), or a call of an opening helper -- and
;;; the proof steps after it up to its CLOSER: (qed E); an element containing
;;; the qed (kept when the proof runs, replaced by (begin (qed E) <what follows
;;; the qed in its body>) when it was skipped); or a call of a closing helper
;;; (kept: with the finished placeholder in *ps* it reaches its qed and its
;;; metadata).  Without a closer the steps run up to the next opener or the end
;;; of the body (an `open!' helper).  The steps become
;;; (if (cert-proof-running?) (begin ...)); the opener does not escape.  A body
;;; whose steps hold an internal define is left alone (the sp then escapes the
;;; top-level form, and the end-of-file check decides).
(define (cert--rewrite-seq xs)
  (let ((xs (map cert-rewrite xs)))
    (define (steps mid) (if (null? mid) '() (list `(if (cert-proof-running?) (begin ,@(reverse mid))))))
    (let loop ((xs xs) (acc '()))
      (cond ((null? xs) (reverse acc))
            ((cert--opener? (car xs))
             (let ((op (car xs)))
               (let scan ((ys (cdr xs)) (mid '()))
                 (cond ((any cert--define-form? mid) (loop (cdr xs) (cons op acc)))
                       ((or (null? ys) (cert--opener? (car ys)))
                        (loop ys (append (steps mid) (list (cert--opener-form op)) acc)))
                       ((cert--call? (car ys) 'qed)
                        (loop ys (append (steps mid) (list (cert--opener-form op)) acc)))
                       ((cert--qed-helper-call? (car ys))
                        (loop ys (append (steps mid) (list (cert--opener-form op)) acc)))
                       ((and (not (cert--contains-opener? (car ys)))
                             (cert--qed-arg-in (car ys)))
                        => (lambda (e)
                             (loop (cdr ys)
                                   (append (list `(if (cert-proof-running?) ,(car ys)
                                                      (begin (qed ,e) ,@(cert--qed-tail (car ys)))))
                                           (steps mid) (list (cert--opener-form op)) acc))))
                       ((cert--contains-opener? (car ys)) (loop (cdr xs) (cons op acc)))
                       (#t (scan (cdr ys) (cons (car ys) mid)))))))
            (#t (loop (cdr xs) (cons (car xs) acc)))))))

(define (cert-rewrite x)
  (cond ((not (pair? x)) x)
        ((not (list? x)) x)
        ((memq (car x) '(quote quasiquote define-syntax let-syntax letrec-syntax
                                syntax-rules er-macro-transformer rsc-macro-transformer
                                sc-macro-transformer))
         x)
        ((and (memq (car x) '(lambda named-lambda)) (>= (length x) 2))
         (cons* (car x) (cadr x) (cert--rewrite-seq (cddr x))))
        ((and (eq? (car x) 'define) (>= (length x) 2) (pair? (cadr x)))
         (cons* 'define (cadr x) (cert--rewrite-seq (cddr x))))
        ((and (eq? (car x) 'let) (>= (length x) 3) (symbol? (cadr x)))
         (cons* 'let (cadr x) (cert--map-bindings (caddr x)) (cert--rewrite-seq (cdddr x))))
        ((and (memq (car x) '(let let* letrec letrec* fluid-let parameterize let-values let*-values))
              (>= (length x) 2))
         (cons* (car x) (cert--map-bindings (cadr x)) (cert--rewrite-seq (cddr x))))
        ((eq? (car x) 'begin) (cons 'begin (cert--rewrite-seq (cdr x))))
        ((and (memq (car x) '(when unless)) (>= (length x) 2))
         (cons* (car x) (cert-rewrite (cadr x)) (cert--rewrite-seq (cddr x))))
        (#t (map cert-rewrite x))))

(define (cert--map-bindings bs)
  (if (list? bs)
      (map (lambda (b) (if (and (pair? b) (list? b)) (cons (car b) (map cert-rewrite (cdr b))) b)) bs)
      bs))

(define (cert-sp/body w)
  (fluid-let ((*cert-no-escape* #t))
    (sp w)))

;;; ---------------------------------------------------------------- the loader
;;; F is the load-list key, PATH what prover-load--do chose (.com or .scm),
;;; MAKE-ENV builds a fresh file environment.
(define (cert-load-proof-file! f path make-env)
  (let ((mode (if *cert-in-load-list* (cert-mode) 'off))
        (store (and *cert-in-load-list* (cert-read-file f))))
    (cond ((eq? mode 'off) (cert--load-off! f path make-env))
          ((and (eq? mode 'on)
                (or (not store)
                    (not (cert-kernel-acceptable?
                          (let ((k (assq 'kernel (cddr (car store))))) (and k (cadr k)))))))
           ;; nothing in the store can be used: prove the file the fast way
           (cert--load-off! f path make-env))
          (#t (cert--load-certified! f path make-env mode (if store (cdr store) '()))))))

(define (cert--load-off! f path make-env)
  (fluid-let ((*cert-file* (and *cert-in-load-list* f))
              (*cert-file-mode* 'off)
              (*cert-new-records* '())
              (*cert-installed* '())
              (*cert-skip* #f))
    (load path (make-env))
    (if (and *cert-file* *vnb-write-certs*)
        (if (pair? *cert-new-records*)
            (begin (cert-write-file! f (reverse *cert-new-records*))
                   (set! *cert-files-written* (+ *cert-files-written* 1)))
            (if (file-exists? (cert-path f)) (delete-file (cert-path f)))))))

;;; The global lists a failed certified pass must give back.
(define (cert--snapshot)
  (list *vnb-qed-failures* *vnb-qed-holes* *install-duplicates*
        *install-validation-failures* *inert-macetes* *proven-theorem-names*
        *support-theorem-names* (library-axioms *library*)
        *cert-session-proven* *cert-session-certified* *session-log*))

(define (cert--restore! s)
  (set! *vnb-qed-failures* (list-ref s 0))
  (set! *vnb-qed-holes* (list-ref s 1))
  (set! *install-duplicates* (list-ref s 2))
  (set! *install-validation-failures* (list-ref s 3))
  (set! *inert-macetes* (list-ref s 4))
  (set! *proven-theorem-names* (list-ref s 5))
  (set! *support-theorem-names* (list-ref s 6))
  (set-library-axioms! *library* (list-ref s 7))
  (set! *cert-session-proven* (list-ref s 8))
  (set! *cert-session-certified* (list-ref s 9))
  (set! *session-log* (list-ref s 10)))

(define (cert--msg e)
  (if (condition? e) (condition/report-string e)
      (call-with-output-string (lambda (p) (write e p)))))

(define (cert--load-certified! f path make-env mode records)
  (let* ((scm (cert-source-path f))
         (before (hash-table-copy *theorem-table*))
         (snap (cert--snapshot))
         (views *view-typing-pending*)      ; a (view-typing-flush!) of the file empties the queue
         (env (make-env))
         (refused *cert-refused-definitions*)
         (console (current-output-port))
         (result
          (fluid-let ((*cert-file* f)
                      (*cert-file-mode* mode)
                      (*cert-records* (map (lambda (r) (cons r #f)) records))
                      (*cert-new-records* '())
                      (*cert-changed?* #f)
                      (*cert-installed* '())
                      (*cert-skip* #f)
                      (*cert-loader-error* #f)
                      (*cert-console* console))
            (let ((nfail (length *vnb-qed-failures*)))
              (let ((forms (call-with-input-file scm
                             (lambda (port)
                               (let rd ((acc '()))
                                 (let ((x (read port)))
                                   (if (eof-object? x) (reverse acc) (rd (cons x acc)))))))))
                (fluid-let ((*cert-qed-helpers* (cert-qed-helpers forms))
                            (*cert-sp-helpers* (cert-sp-helpers forms)))
                  ;; the pathname `load' would report for PATH (the .com's base
                  ;; name when it is fresh): *theorem-source*, the functoid,
                  ;; operator and structure registries record it
                  (parameterize ((current-load-pathname (merge-pathnames (->pathname path))))
                    (let loop ((k 1) (forms forms))
                      (let ((form (if (pair? forms) (car forms) (eof-object))))
                        (if (and (not (eof-object? form)) (not *cert-loader-error*))
                            ;; A form that STARTS in a skip state (the steps of a
                            ;; skipped proof, or the forms after its qed) runs with
                            ;; its output GATED (cert--gate-open?): dropped while a
                            ;; skipped proof is in progress, shown otherwise -- in
                            ;; particular once a proof of its own runs (a new sp
                            ;; cleared the state); and an error is swallowed only
                            ;; when it is raised while a skip state holds (META-10
                            ;; finding 2, 2026-10-17: the whole form used to be
                            ;; captured and every error of it swallowed, so the proof
                            ;; that ran in the form right after a certified one lost
                            ;; its `;; qed' line).
                            (let* ((skipping *cert-skip*)
                                   (run (lambda ()
                                          (call-with-current-continuation
                                           (lambda (esc)
                                             (fluid-let ((*cert-escape* esc))
                                               (with-exception-handler
                                                (lambda (e)
                                                  (let ((d (cert--refused-definition form)))
                                                    (if d
                                                        (set! *cert-refused-definitions*
                                                              (cons (string-append (write-to-string d) " in " f ": " (cert--msg e))
                                                                    *cert-refused-definitions*)))
                                                    (esc (list 'cert-error e (and *cert-skip* (not d))))))
                                                (lambda () (eval (cert-rewrite form) env) 'ok)))))))
                                   (r (if skipping
                                          (cert--with-gated-output console run)
                                          (run))))
                              (if (and (pair? r) (eq? (car r) 'cert-error)
                                       (not (and skipping (caddr r))))
                                  (set! *cert-loader-error*
                                        (string-append "form " (number->string k) " failed"
                                                       (if (eq? refused *cert-refused-definitions*) ": "
                                                           ", a definition is REFUSED: ")
                                                       (cert--msg (cadr r)))))
                              (loop (+ k 1) (cdr forms)))))))))
              (cert--close-skip!)
              (if (and (not *cert-loader-error*) (> (length *vnb-qed-failures*) nfail))
                  (set! *cert-loader-error* "a qed failed"))
              (if (not *cert-loader-error*)
                  (let ((missing (filter (lambda (c) (not (memq (cert-rec-name (car c)) *cert-installed*)))
                                         *cert-records*)))
                    (if (pair? missing)
                        (set! *cert-loader-error*
                              (string-append (number->string (length missing))
                                             " certified theorem(s) never reached, first "
                                             (symbol->string (cert-rec-name (car (car missing)))))))))
              (list *cert-loader-error* (reverse *cert-new-records*) *cert-changed?*
                    (map car (filter (lambda (c) (not (memq (cert-rec-name (car c)) *cert-installed*)))
                                     *cert-records*)))))))
    (let ((err (car result)) (recs (cadr result)) (changed? (caddr result)))
      (cond ((not err)
             (if (and *vnb-write-certs* changed?)
                 (begin (cert-write-file! f recs)
                        (set! *cert-files-written* (+ *cert-files-written* 1)))))
            ((and (eq? mode 'strict) (not (eq? refused *cert-refused-definitions*)))
             (error (string-append "certificates (strict): a definition is refused: "
                                   (car *cert-refused-definitions*)
                                   (if (pair? *cert-uncovered*)
                                       (string-append "  (" (number->string (length *cert-uncovered*))
                                                      " theorem(s) had no valid certificate so far, the last "
                                                      (write-to-string (car *cert-uncovered*)) ")")
                                       ""))))
            ((eq? mode 'strict)
             (set! *cert-fallbacks* (cons (cons f err) *cert-fallbacks*))
             (cert--say ";VNB certificates: " f " is NOT covered in strict mode -- " err)
             (for-each (lambda (r)
                         (if (not (assq (cert-rec-name r) *cert-uncovered*))
                             (set! *cert-uncovered*
                                   (cons (cons (cert-rec-name r) (string-append f ": " err))
                                         *cert-uncovered*))))
                       (cadddr result)))
            (#t
             (set! *cert-fallbacks* (cons (cons f err) *cert-fallbacks*))
             (cert--say ";VNB certificates: FALLBACK " f " -- " err
                        " -- retracting its theorems and reloading it in off mode")
             (cert--retract-new! before)
             (cert--restore! snap)
             (set! *view-typing-pending* views)
             (cert--load-off! f path make-env))))))

;;; Retract every name the failed pass added to the theorem table.
(define (cert--retract-new! before)
  (let ((new '()))
    (hash-table-walk *theorem-table*
      (lambda (n v) (if (not (hash-table-ref/default before n #f)) (set! new (cons n new)))))
    (for-each (lambda (n) (hash-table-delete! *certified-theorems* n)) new)
    (if (pair? new) (xb-retract-names! new 'reload))
    (set! *xb-alias-snapshot* '())
    new))

;;; ---------------------------------------------------------------- reports
;;; "2026-09-24 on worker-02" -- the exams the certified theorems come from.
(define (cert-exam-summary)
  (let ((tally '()))
    (hash-table-walk *certified-theorems*
      (lambda (n dh)
        (let* ((key (string-append (car dh) " on " (cadr dh)))
               (e (assoc key tally)))
          (if e (set-cdr! e (+ (cdr e) 1)) (set! tally (cons (cons key 1) tally))))))
    (let ((srt (sort tally (lambda (a b) (> (cdr a) (cdr b))))))
      (cond ((null? srt) "none")
            ((null? (cdr srt)) (car (car srt)))
            (#t (apply string-append
                       (car (car srt))
                       (map (lambda (e) (string-append "; " (number->string (cdr e)) " of "
                                                       (car e)))
                            (cdr srt))))))))

;;; The load-summary line: the two counts, apart.
(define (report-proof-counts)
  (display ";; proofs: ") (display *cert-session-proven*)
  (display " proven in this session, ") (display *cert-session-certified*)
  (display " certified")          ; no exam date: records carry none (2026-09-30)
  (display " [VNB_CERTIFIED=") (display (cert-mode)) (display "]")
  (newline)
  (display ";; certificates: definition closure computed ") (display *cert-closure-calls*)
  (display " time(s), ") (display (round->exact *cert-closure-ms*)) (display " ms") (newline)
  (if (> *cert-files-written* 0)
      (begin (display ";; certificates: ") (display *cert-files-written*)
             (display " file(s) written to ") (display (cert-dir)) (newline)))
  (if (pair? *cert-fallbacks*)
      (begin
        (display ";; certificates: ") (display (length *cert-fallbacks*))
        (display " file(s) could not be loaded from their certificates:\n")
        (for-each (lambda (e) (display ";;   ") (display (car e)) (display " -- ")
                          (display (cdr e)) (newline))
                  (reverse *cert-fallbacks*))))
  (let ((bad (cert-kernel-files-audit)))
    (if (pair? bad)
        (begin (display ";; certificates: *kernel-caller-files* names files outside the kernel hash: ")
               (write bad) (newline)
               (error "certificates: the kernel hash does not cover every kernel caller" bad)))))

;;; strict: list the uncovered theorems and exit non-zero.
(define (cert-strict-gate!)
  (if (eq? (cert-mode) 'strict)
      (if (null? *cert-uncovered*)
          (begin (display ";; certificates (strict): ok -- every theorem of the tree installed from its certificate, none proved\n"))
          (begin
            (display ";; certificates (strict): ") (display (length *cert-uncovered*))
            (display " theorem(s) WITHOUT a valid certificate:\n")
            (for-each (lambda (e) (display ";;   ") (display (car e)) (display " -- ")
                              (display (cdr e)) (newline))
                      (reverse *cert-uncovered*))
            (exit 4)))))

(set! install-from-certificate! (atomic install-from-certificate!))
