;;; deduction-graphs.scm -- deduction graph: sequent nodes and inference nodes
;;;
;;; A DEDUCTION GRAPH is a directed acyclic graph where:
;;;   - SEQUENT NODES hold sequents (hypotheses => goal)
;;;   - INFERENCE NODES connect a list of hypothesis sequent nodes
;;;     (the "hypotheses" of the inference) to a single conclusion sequent node
;;;
;;; An inference node represents: "the conclusion is justified by these hypotheses
;;; via this rule."
;;;
;;; A sequent node is GROUNDED when it has an inference node whose own
;;; hypothesis nodes are all grounded.  The root is grounded iff the proof
;;; is complete.
;;;
;;; Arrows:
;;;   sqn --out-arrow--> infn  means sqn is a hypothesis of infn
;;;   infn --in-arrow--> sqn   means infn is a justification of sqn
;;;
;;; (Following IMPS naming conventions.)

;;; -----------------------------------------------------------------------
;;; Sequent nodes

(define-record-type <sequent-node>
  (%make-sequent-node sequent)
  sequent-node?
  (sequent    sequent-node-sequent)
  (graph      sequent-node-graph      set-sequent-node-graph!)
  (out-arrows sequent-node-out-arrows set-sequent-node-out-arrows!) ; infns where this is hyp
  (in-arrows  sequent-node-in-arrows  set-sequent-node-in-arrows!)  ; infns that justify this
  (grounded?  sequent-node-grounded?  set-sequent-node-grounded?!)
  (number     sequent-node-number     set-sequent-node-number!))

(define (make-sequent-node sequent)
  (let ((sqn (%make-sequent-node sequent)))
    (set-sequent-node-out-arrows! sqn '())
    (set-sequent-node-in-arrows!  sqn '())
    (set-sequent-node-grounded?!  sqn #f)
    (set-sequent-node-graph!      sqn #f)
    (set-sequent-node-number!     sqn #f)
    sqn))

(define (sequent-node-assumptions sqn)
  (sequent-assumptions (sequent-node-sequent sqn)))

(define (sequent-node-assertion sqn)
  (sequent-assertion (sequent-node-sequent sqn)))

(define (sequent-node->string sqn)
  (string-append
   "[" (number->string (or (sequent-node-number sqn) -1)) "] "
   (sequent->string (sequent-node-sequent sqn))
   (if (sequent-node-grounded? sqn) "  [GROUNDED]" "")))

;;; -----------------------------------------------------------------------
;;; Inference nodes

(define-record-type <inference-node>
  (make-inference-node rule hypotheses conclusion)
  inference-node?
  (rule        inference-node-rule)
  (hypotheses  inference-node-hypotheses)   ; list of sequent-nodes
  (conclusion  inference-node-conclusion))  ; sequent-node

;;; -----------------------------------------------------------------------
;;; Deduction graphs

(define-record-type <deduction-graph>
  (%make-deduction-graph)
  deduction-graph?
  (sequent-nodes  dg-sequent-nodes  set-dg-sequent-nodes!)
  (inference-nodes dg-inference-nodes set-dg-inference-nodes!)
  (node-counter   dg-node-counter   set-dg-node-counter!)
  ;; KREPAIR (2026-12-15): the eigenvariables accepted in this graph, and the value
  ;; of *constant-generation* at which they were last known to be variables.
  (eigenvariables dg-eigenvariables set-dg-eigenvariables!)
  (generation     dg-generation     set-dg-generation!))

(define (make-deduction-graph)
  (let ((dg (%make-deduction-graph)))
    (set-dg-sequent-nodes!   dg '())
    (set-dg-inference-nodes! dg '())
    (set-dg-node-counter!    dg 0)
    (set-dg-eigenvariables!  dg '())
    (set-dg-generation!      dg *constant-generation*)
    dg))

(define (dg-add-sequent-node! dg sqn)
  (set-sequent-node-graph!  sqn dg)
  (set-sequent-node-number! sqn (dg-node-counter dg))
  (set-dg-node-counter!     dg (+ 1 (dg-node-counter dg)))
  (set-dg-sequent-nodes!    dg (append (dg-sequent-nodes dg) (list sqn)))
  sqn)

(define (dg-add-inference-node! dg infn)
  (set-dg-inference-nodes! dg (cons infn (dg-inference-nodes dg)))
  infn)

;;; -----------------------------------------------------------------------
;;; THE UNDO JOURNAL  --  the mechanism under both `backup-one' and the
;;; inert-command notice.
;;;
;;; The graph is mutated in exactly four places, and nowhere else:
;;;
;;;   dg-add-sequent-node!    -- appends to dg-sequent-nodes, bumps the counter
;;;   dg-add-inference-node!  -- conses onto dg-inference-nodes
;;;   dg-apply-rule!          -- writes out-arrows on the hypothesis nodes and
;;;                              an in-arrow on the conclusion node
;;;   dg-propagate-grounding! -- sets grounded? on a node and its ancestors
;;;
;;; The two node LISTS are rebuilt, never destructively spliced (`append' copies
;;; and `cons' shares a tail), so each is restorable in O(1) from a value read
;;; before the command -- a pointer for the inference list, and for the sequent
;;; list the node COUNTER, which is its length (see the mark below for why the
;;; pointer is the wrong thing to hold there).  The PER-NODE fields are the part
;;; that is overwritten in place, so those are journalled: old value recorded
;;; before the write.
;;;
;;; A `proof-state' is NOT a snapshot of anything.  There is exactly one of them
;;; per proof (start-proof is its only constructor) and every cmd-* mutates it
;;; through set-proof-state-focus! and returns THAT SAME OBJECT.  So an undo
;;; built by pushing the old *ps* on a stack would push the object it is about to
;;; mutate and restore nothing; the graph is where the state lives.
;;;
;;; Journalling costs one vector and one cons per field write and is on whenever
;;; a proof is running.  It is bounded by (sp), which clears it.

(define *dg-journal* '())        ; grows by cons; each entry #(field node old)
(define *dg-journaling?* #t)

(define (dg-journal-in! sqn)
  (if *dg-journaling?*
      (set! *dg-journal*
            (cons (vector 'in sqn (sequent-node-in-arrows sqn)) *dg-journal*))))

(define (dg-journal-out! sqn)
  (if *dg-journaling?*
      (set! *dg-journal*
            (cons (vector 'out sqn (sequent-node-out-arrows sqn)) *dg-journal*))))

(define (dg-journal-grounded! sqn)
  (if *dg-journaling?*
      (set! *dg-journal*
            (cons (vector 'grounded sqn (sequent-node-grounded? sqn)) *dg-journal*))))

;;; A reset is counted, and a mark holds the count (2026-12-17).  Emptied inside a transaction that had
;;; begun with an empty journal, the journal looked as if nothing had happened: the rollback took the
;;; inferences away and left the root grounded, and `qed' installed FALSITY with an empty bill (agent V).
(define *dg-journal-resets* 0)
(define (dg-journal-reset!)
  (set! *dg-journal-resets* (+ *dg-journal-resets* 1))
  (set! *dg-journal* '()))

(define (dg-undo-entry! e)
  (case (vector-ref e 0)
    ((in)       (set-sequent-node-in-arrows!  (vector-ref e 1) (vector-ref e 2)))
    ((out)      (set-sequent-node-out-arrows! (vector-ref e 1) (vector-ref e 2)))
    ((grounded) (set-sequent-node-grounded?!  (vector-ref e 1) (vector-ref e 2)))
    (else (error "dg-undo-entry!: unknown journal field" (vector-ref e 0)))))

;;; A MARK is everything needed to put the graph back exactly as it stood: the
;;; inference list, the node counter, and the journal tail.
;;;
;;; The sequent-node list is NOT held here, and deliberately.  `dg-node-counter'
;;; is bumped once per dg-add-sequent-node! and by nothing else, so it IS the
;;; length of that list, and holding the number instead of the list keeps a
;;; live mark from pinning a whole copy of the node list (`append' rebuilds it
;;; on every post, so each held pointer is a distinct copy).  Rollback rebuilds
;;; the prefix with list-head, once, at rollback time.  The INFERENCE list is
;;; held directly: it is cons-built, so its old value is a shared tail and
;;; costs nothing to keep.
(define-record-type <dg-mark>
  (%make-dg-mark dg infs counter journal resets)
  dg-mark?
  (dg      dg-mark-dg)
  (infs    dg-mark-infs)
  (counter dg-mark-counter)
  (journal dg-mark-journal)
  (resets  dg-mark-resets))

(define (dg-take-mark dg)
  (%make-dg-mark dg
                 (dg-inference-nodes dg)
                 (dg-node-counter    dg)
                 *dg-journal*
                 *dg-journal-resets*))

;;; #t exactly when nothing in the graph has moved since the mark was taken:
;;; no node posted, no inference recorded, no arrow written, no node grounded.
(define (dg-mark-unchanged? m)
  (let ((dg (dg-mark-dg m)))
    (and (eqv? *dg-journal-resets*    (dg-mark-resets m))
         (eq? *dg-journal*            (dg-mark-journal m))
         (eq? (dg-inference-nodes dg) (dg-mark-infs m))
         (eqv? (dg-node-counter   dg) (dg-mark-counter m)))))

;;; Roll the graph back to M.  Undo the journalled field writes newest-first,
;;; then restore the two lists and the counter -- which drops every node and
;;; inference posted since the mark, so no orphan survives to be counted as an
;;; open leaf.
(define (dg-rollback! m)
  ;; before anything is changed: what was done since the mark is no longer written down
  (if (not (eqv? *dg-journal-resets* (dg-mark-resets m)))
      (error (string-append "dg-rollback!: the proof cannot be put back as it was: another proof was begun, or this one"
                            " was dropped, inside the step that is to be undone.  Nothing was changed.")))
  ;; and the graph still holds all that the mark names: an `undo' inside the step that goes back past the
  ;; mark used to be found out half-way, with the proof half undone (2026-12-17)
  (let ((dg (dg-mark-dg m)))
    (define (tail? t l) (let loop ((l l)) (cond ((eq? t l) #t) ((pair? l) (loop (cdr l))) (else #f))))
    (if (not (and (tail? (dg-mark-journal m) *dg-journal*)
                  (tail? (dg-mark-infs m) (dg-inference-nodes dg))
                  (<= (dg-mark-counter m) (dg-node-counter dg))))
        (error (string-append "dg-rollback!: the proof cannot be put back as it was: an undo inside the step that"
                              " is to be undone went back to before its beginning.  Nothing was changed; the"
                              " proof is where that undo, and what came after it, left it."))))
  (let loop ()
    (if (not (eq? *dg-journal* (dg-mark-journal m)))
        (begin
          (dg-undo-entry! (car *dg-journal*))
          (set! *dg-journal* (cdr *dg-journal*))
          (loop))))
  (let ((dg (dg-mark-dg m)))
    (set-dg-sequent-nodes!   dg (list-head (dg-sequent-nodes dg)
                                           (dg-mark-counter m)))
    (set-dg-inference-nodes! dg (dg-mark-infs m))
    (set-dg-node-counter!    dg (dg-mark-counter m)))
  m)

;;; Post a new sequent into the graph (or find an existing alpha-equivalent one).
(define (dg-post! dg sequent)
  (or (dg-find-sequent-node dg sequent)
      (dg-add-sequent-node! dg (make-sequent-node sequent))))

;;; Find the sequent node alpha-equivalent to SEQUENT, or #f.
;;;
;;; This is a LINEAR SCAN over every node in the graph, so posting the n-th
;;; sequent of a proof costs n comparisons and a proof of n steps costs O(n^2).
;;; Measured over a full library load on 2026-08-21: 39,288 posts, 3,616,694
;;; nodes visited, 14.7 s of a 59 s load.
;;;
;;; A digest index over `formula-hash' (expressions.scm) was built and MEASURED
;;; here, then removed on the user's decision the same day.  The numbers, same
;;; binary, only the lookup differing: linear 59.44 / 61.32 s, indexed 55.68 /
;;; 56.34 s -- a 7% load, not the 25% the scan cost, because computing an
;;; alpha-invariant digest for every wff is itself about three times a full
;;; alpha-equiv? traversal and almost every wff needs one.
;;;
;;; It was dropped for the SILENT FAILURE it introduced, not for the size of the
;;; win.  With an index, `alpha-equiv?' stops being the single source of truth:
;;; a digest that is wrong about some form -- a new binder head, or a shape the
;;; walk treats generically when it should bind -- sends the lookup to the wrong
;;; bucket, hash-consing quietly stops, `ass' can fail where it used to close,
;;; and none of that is an error.  `binder-walker-audit' catches a DECLARED head
;;; a walker forgot; it cannot catch a head nobody declared.  The digest itself
;;; is kept (it is what `formula-canon' and the wff print form are built on);
;;; nothing that can change an answer depends on it.
(define (dg-find-sequent-node dg sequent)
  (let ((asms  (sequent-assumptions sequent))
        (assrt (sequent-assertion   sequent)))
    (find-first
     (lambda (sqn)
       (and (wff-equiv? assrt (sequent-node-assertion sqn))
            (context-same? asms (sequent-node-assumptions sqn))))
     (dg-sequent-nodes dg))))

(define (context-same? asms1 asms2)
  (and (= (length asms1) (length asms2))
       (every (lambda (f) (context-contains? asms2 f)) asms1)))

(define (find-first pred lst)
  (cond ((null? lst) #f)
        ((pred (car lst)) (car lst))
        (else (find-first pred (cdr lst)))))

(define (every pred lst)
  (cond ((null? lst) #t)
        ((pred (car lst)) (every pred (cdr lst)))
        (else #f)))

;;; -----------------------------------------------------------------------
;;; Recording an inference in the graph
;;;
;;; (dg-apply-rule! dg rule hyp-sequents conclusion-sqn)
;;;   hyp-sequents: list of raw sequents (will be posted into graph)
;;;   conclusion-sqn: the sequent node being justified
;;;
;;; Returns the list of hypothesis sequent nodes (new or existing).

;;; Every rule tag this procedure ever stamps, recorded as it is stamped.
;;;
;;; The trusted base is exactly the set of these tags (tactics-help.scm's
;;; *tactic-kind* says so, and reference/KERNEL-RULES.md documents them), but
;;; nothing used to observe the set, so the prose drifted from the code -- by
;;; 2026-07-28 the file was missing the four ORACLE tags, both `macete' tags and
;;; the three `arith-' tags, and glossed transfinite induction as "tuple-function
;;; image".  `kernel-rules-audit' (tactics-help.scm) compares this table against
;;; the documented list at the end of every load.
;;;
;;; A computed tag -- `(macete <source> <replacement>)', `(union-intro k)' -- is
;;; recorded under its HEAD symbol only; the arguments are per-application data,
;;; not part of the trusted surface.
(define *rules-applied* (make-equal-hash-table))

(define (rule-tag-head rule) (if (pair? rule) (car rule) rule))

(define (rules-applied)
  (sort (hash-table-keys *rules-applied*)
        (lambda (a b) (string<? (symbol->string a) (symbol->string b)))))

;;; -----------------------------------------------------------------------
;;; THE INFERENCE CHECKER  (2026-09-20, the user's decision)
;;;
;;; `dg-apply-rule!' is the ONE write point of the graph, and until today it
;;; checked nothing: it recorded the rule name it was handed, and the trusted
;;; base was therefore the set of its CALLERS (kernel-callers-audit).  With the
;;; switch below ON, every inference is verified as a RELATION between the
;;; conclusion sequent and the hypothesis sequents, by a procedure registered
;;; for the rule's tag head and written independently of the pi-* procedure
;;; that built the hypotheses.  A checker never rebuilds the inference by
;;; calling the builder; it states the rule and tests it.
;;;
;;;   PROC : (lambda (rule hyps concl) ...)
;;;     RULE   the full tag (a symbol, or a list such as (union-intro 2))
;;;     HYPS   the hypothesis SEQUENTS, in the order handed over (raw sequents,
;;;            not yet posted into the graph)
;;;     CONCL  the conclusion SEQUENT
;;;     -> #t to accept; #f or a STRING (the reason) to refuse.
;;;
;;; Switch ON: no checker for the head is an ERROR; a refusal is an ERROR
;;; naming the rule, the reason and the two sequents.  NOTHING is written to
;;; the graph in either case -- the check runs before the hypotheses are
;;; posted.  Switch OFF: the behaviour of every day before 2026-09-20.
;;;
;;; The checkers live in rule-checkers-{logic,schema,rewrite,oracle}.scm and
;;; register themselves as those files load; load.scm arms the switch after the
;;; last of them and before the first proof.
;;; docs/rule-checkers-2026-09-20.md is the design note.

(define *dg-check-inferences?* #f)
(define *rule-checkers* (make-strong-eqv-hash-table))

(define (register-rule-checker! name proc)
  (hash-table-set! *rule-checkers* name proc)
  name)

(define (rule-checker-for name)
  (hash-table-ref/default *rule-checkers* name #f))

(define (registered-rule-checkers)
  (sort (hash-table-keys *rule-checkers*)
        (lambda (a b) (string<? (symbol->string a) (symbol->string b)))))

;;; How many inferences the switch has verified (a gate that accepts
;;; everything reads exactly like a clean library: this number is what says
;;; the checking actually ran), and every refusal it has raised.
(define *dg-checked-count* 0)
(define *dg-check-refusals* '())        ; (head . reason), newest first

(define (dg-check-refusals) (reverse *dg-check-refusals*))
(define (dg-check-refusal-count) (length *dg-check-refusals*))

;;; A REFUSAL MUST NEVER BE SILENT.  `dg-apply-rule!' raises, and a raise
;;; inside a driver's `quietly' is caught by `vnb-guard' whose report that
;;; wrapper has switched off -- so the tactic no-ops and the proof simply
;;; fails to close, with nothing in the log to say why.  That is what happened
;;; to rr-nvs-exemplification in the first switch-ON load (2026-09-20).  So the
;;; line is displayed HERE, before the raise, where nothing can suppress it,
;;; and the refusal is recorded for the count load.scm prints at the end.
(define (dg-check-report-refusal! head reason)
  (set! *dg-check-refusals* (cons (cons head reason) *dg-check-refusals*))
  (display ";VNB RULE CHECKER REFUSED ")
  (display head)
  (display " -- ")
  (display reason)
  (newline))

(define (dg-check-inference! rule hyp-sequents concl)
  (let* ((head (rule-tag-head rule))
         (chk  (hash-table-ref/default *rule-checkers* head #f)))
    (if (not chk)
        (begin
          (dg-check-report-refusal! head "NO CHECKER is registered for this rule")
          (error "dg-apply-rule!: NO CHECKER registered for rule" head)))
    (let ((verdict (chk rule hyp-sequents concl)))
      (set! *dg-checked-count* (+ *dg-checked-count* 1))
      (if (not (eq? verdict #t))
          (let ((reason (if (string? verdict) verdict "(no reason given)")))
            (dg-check-report-refusal! head reason)
            (error
             (string-append
              "dg-apply-rule!: rule checker REFUSED " (symbol->string head)
              " -- " reason
              "\n;   conclusion: " (sequent->string concl)
              (let loop ((hs hyp-sequents) (i 1) (acc ""))
                (if (null? hs)
                    acc
                    (loop (cdr hs) (+ i 1)
                          (string-append acc "\n;   hypothesis " (number->string i)
                                         ": " (sequent->string (car hs)))))))
             rule))))))

;;; HIDDEN DEPENDENCIES (2026-09-26, the user's decision; certificates.scm).
;;; A proof certificate is keyed on the statements of the names the ledger reads
;;; off the script; a rewrite by a macete that is no theorem -- an accessor read
;;; by `slot', a def-constant or view macete, a functor projection -- or one
;;; fired where the script does not say so, is invisible there.  Every rewrite
;;; passes HERE, and its tag names the macete: (macete NAME L R) and
;;; (macete-hyp NAME L R).  The names are collected per proof (reset by `sp',
;;; through certificates.scm's hook) and the certificate records each with the
;;; hash of its definition.  The other rule tags name nothing: a functoid-beta,
;;; nth-reduce or lambda-beta contracts a redex that is literally in the goal,
;;; and whatever put it there (the statement, a cited theorem, a macete unfold)
;;; is already in the key.  Recorded AFTER the check, so a refused inference
;;; records nothing; the recording cannot raise and does not touch the verdict.
;;;
;;; DEFINITIONS THE CHECKER READ (2026-10-18, the user's decision "record beta in
;;; uses", CERT-KEY-2).  A functoid-beta contracts an ANONYMOUS lambdoid record
;;; (pi-functoid-beta!, chk-functoid-redex?: the head must be a functoid RECORD,
;;; never a registered name), so there is no name to record: the record came into
;;; the goal through the statement, a cited theorem or a named unfold, each in the
;;; key.  The place where a definition's BODY decides an inference without a
;;; named macete is the definedness certificate: the checkers re-run `pi--defined?'
;;; and walk def-functoid applications through their instantiated bodies
;;; (`chk-functoid-unfold', `chk-value-may-be-class?', R4-F), and read a
;;; predicate's defining IFF (`pi--pred-def-conjuncts').  While a checker runs,
;;; each such read notes the NAME here (*dg-defs-read*, #f outside a check); once
;;; the verdict is #t the names join *proof-used-defs*, and the certificate keys
;;; them like a named unfold (F + the body's fingerprint; T + the IFF's hash).
;;; Read off the CHECKER's relation, so the builder's own reads count only when
;;; the checker repeats them.  With checking off (VNB_NO_RULE_CHECK=1, the A/B
;;; control) nothing is noted.
(define *proof-used-defs* '())           ; macete names, newest first, no repeats
(define *dg-defs-read* #f)               ; names read by the running checker, or #f

(define (dg-note-read-def! name)
  (if (and *dg-defs-read* (symbol? name) (not (memq name *dg-defs-read*)))
      (set! *dg-defs-read* (cons name *dg-defs-read*))))

(define (dg-note-used-name! name)
  (if (not (memq name *proof-used-defs*))
      (set! *proof-used-defs* (cons name *proof-used-defs*))))

(define (dg-note-used-def! rule)
  (if (and (pair? rule)
           (memq (car rule) '(macete macete-hyp))
           (pair? (cdr rule))
           (symbol? (cadr rule))
           (not (eq? (cadr rule) '<anonymous>)))
      (dg-note-used-name! (cadr rule))))

;;; THE BILL READS THE INFERENCES (2026-12-16).  proof-debt.scm sets this procedure; it is called
;;; with every inference recorded, its raw sequents, and the definitions its checker read.
(define *dg-citation-recorder* #f)        ; (lambda (infn rule hyp-sequents conclusion names-read) ..)

;;; AN EIGENVARIABLE STAYS A VARIABLE WHILE ITS PROOF IS OPEN (KREPAIR, 2026-12-15).
;;; `constant-symbol?' is asked when the eigenvariable is taken; a statement or a
;;; definition installed LATER can make the name a constant, and citing it in the
;;; same proof would then use a fact about the variable.  So the graph keeps the
;;; eigenvariables its checkers accepted, and every inference, before anything else,
;;; asks again when some name has become a constant since the last one.  The list
;;; belongs to the graph: a proof set aside and resumed carries it, and a core replay
;;; builds its own.  An undo does not shorten it (that can only refuse).  The last
;;; inference needs no test after it: whatever is installed then is cited by nothing.
(define *dg-eigens-read* #f)             ; those the running checker took, or #f

(define (dg-note-eigenvariable! y)
  (if (and *dg-eigens-read* (symbol? y) (not (memq y *dg-eigens-read*)))
      (set! *dg-eigens-read* (cons y *dg-eigens-read*))))

;;; An eigenvariable is not the only name that may change its meaning: a name that is merely FREE
;;; in the proof (an object of which nothing is assumed) can become a functoid with a proper class as
;;; value, and a step made while it was an object is then read of the functoid (2026-12-16).  So no
;;; name of any sequent of the graph, free or bound, may have become a constant since the last test.
;;; The test is made before every inference and before a qed, hence for a proof set aside as well.
(define (dg-mentions? dg s)
  (define (in? w) (formula-mentions? s (wff-formula w)))
  (let loop ((ns (dg-sequent-nodes dg)))
    (and (pair? ns)
         (or (in? (sequent-node-assertion (car ns)))
             (let lp ((as (sequent-node-assumptions (car ns))))
               (and (pair? as) (or (in? (car as)) (lp (cdr as)))))
             (loop (cdr ns))))))

(define (dg-free-name? dg s)              ; S is not a constant, and is free in some sequent of DG
  (define (in? w) (and (memq s (free-vars (wff-formula w))) #t))
  (let loop ((ns (dg-sequent-nodes dg)))
    (and (pair? ns)
         (or (in? (sequent-node-assertion (car ns)))
             (let lp ((as (sequent-node-assumptions (car ns))))
               (and (pair? as) (or (in? (car as)) (lp (cdr as)))))
             (loop (cdr ns))))))

(define (dg-recheck-eigenvariables! dg)
  (if (not (eqv? (dg-generation dg) *constant-generation*))
      (begin
        (for-each
         (lambda (s)
           (if (dg-mentions? dg s)
               (error (string-append
                       "This proof uses the name `" (symbol->string s) "' as a variable, and the name has become a"
                       " constant since (a statement or definition that names it was installed).  A definition is an"
                       " implicit assumption of every sequent, so the variable would be free in the context.  The"
                       " proof cannot go on and cannot be installed; start it again."))))
         (constants-made-since (dg-generation dg)))
        (for-each
         (lambda (y)
           (if (constant-symbol? y)
               (error (string-append
                       "dg-apply-rule!: `" (symbol->string y) "' is an eigenvariable of this"
                       " proof and has become a constant since, hence free in the context (a statement"
                       " or definition that names it was installed).  The proof cannot go on; start it again."))))
         (dg-eigenvariables dg))
        (set-dg-generation! dg *constant-generation*))))

;;; THE BINDER GATE ON EVERY SEQUENT (2026-12-15).  `make-wff' refuses a formula that binds a
;;; constant; a lemma, witness, instance or macete result need not have passed it.  Every
;;; sequent of every proof, and of every core replay, is the conclusion or a hypothesis of a
;;; call of dg-apply-rule!, so the test is made here.  A formula is walked once (the table
;;; holds the formulas found good since a name last became a constant).
(define *dg-good-binders* (make-key-weak-eqv-hash-table))
(define *dg-good-binders-generation* -1)
(define (dg-refuse-ill-formed! f)
  (let ((m (call-with-current-continuation
            (lambda (k)
              (with-exception-handler
               (lambda (e) (k (if (condition? e) (condition/report-string e) "not a formula")))
               (lambda () (fluid-let ((*wff-warn?* #f)) (validate-wff! f)) #f))))))
    (if m (error (string-append "dg-apply-rule!: a rule was given an expression that is no formula: " m) f))))

(define *dg-check-binders?* #t)           ; the suite turns it off to reach the checkers behind it

(define (dg-check-binders! sequent)
  (define (check! w)
    (let ((f (wff-formula w)))
      (if (and (pair? f) (not (hash-table-ref/default *dg-good-binders* f #f)))
          (let ((hits (wff-constant-binders f)))
            (if (pair? hits)
                (error (string-append "dg-apply-rule!: "
                                      (bound-constant-message (cadr (car hits)) f))
                       f))
            ;; ... and it is a formula (2026-12-16): the rules are stated for formulas, and one
            ;; with an INTERSECTION of no sets, or a list binder that repeats a name, is none.
            (dg-refuse-ill-formed! f)
            (hash-table-set! *dg-good-binders* f #t)))))
  (if *dg-check-binders?*
      (begin
        (if (not (= *dg-good-binders-generation* *constant-generation*))
            (begin (set! *dg-good-binders* (make-key-weak-eqv-hash-table))
                   (set! *dg-good-binders-generation* *constant-generation*)))
        (check! (sequent-assertion sequent))
        (for-each check! (sequent-assumptions sequent)))))

(define (dg-apply-rule! dg rule hyp-sequents conclusion-sqn)
  (define names-read '())                  ; the definitions the checker read
  (dg-recheck-eigenvariables! dg)
  (dg-check-binders! (sequent-node-sequent conclusion-sqn))
  (for-each dg-check-binders! hyp-sequents)
  (if *dg-check-inferences?*
      (let ((read
             (fluid-let ((*dg-defs-read* '()) (*dg-eigens-read* '()))
               (dg-check-inference! rule hyp-sequents (sequent-node-sequent conclusion-sqn))
               (for-each (lambda (y)
                           (if (not (memq y (dg-eigenvariables dg)))
                               (set-dg-eigenvariables! dg (cons y (dg-eigenvariables dg)))))
                         *dg-eigens-read*)
               *dg-defs-read*)))
        ;; accepted (a refusal raised above): the definitions it read are used
        (set! names-read read)
        (for-each dg-note-used-name! (reverse read))))
  (dg-note-used-def! rule)
  (hash-table-set! *rules-applied* (rule-tag-head rule) #t)
  (let ((hyp-nodes (map (lambda (s) (dg-post! dg s)) hyp-sequents)))
    (let ((infn (make-inference-node rule hyp-nodes conclusion-sqn)))
      (if *dg-citation-recorder*
          (*dg-citation-recorder* infn rule hyp-sequents (sequent-node-sequent conclusion-sqn) names-read))
      (dg-add-inference-node! dg infn)
      (for-each (lambda (h)
                  (dg-journal-out! h)
                  (set-sequent-node-out-arrows!
                   h (cons infn (sequent-node-out-arrows h))))
                hyp-nodes)
      (dg-journal-in! conclusion-sqn)
      (set-sequent-node-in-arrows!
       conclusion-sqn
       (cons infn (sequent-node-in-arrows conclusion-sqn)))
      (dg-propagate-grounding! conclusion-sqn)
      hyp-nodes)))

;;; A sequent node is grounded when it has at least one inference node
;;; all of whose hypothesis nodes are themselves grounded.
(define (dg-propagate-grounding! sqn)
  (when (not (sequent-node-grounded? sqn))
    (when (any (lambda (infn)
                 (every sequent-node-grounded?
                        (inference-node-hypotheses infn)))
               (sequent-node-in-arrows sqn))
      (dg-journal-grounded! sqn)
      (set-sequent-node-grounded?! sqn #t)
      ;; Propagate upward to any inference nodes this sqn is a hypothesis of
      (for-each (lambda (infn)
                  (dg-propagate-grounding!
                   (inference-node-conclusion infn)))
                (sequent-node-out-arrows sqn)))))

;;; -----------------------------------------------------------------------
;;; Status

(define (dg-ungrounded-nodes dg)
  ;; Leaf nodes (no in-arrows = not yet justified) come first —
  ;; these are the actual open proof obligations.
  (let ((all (filter (lambda (sqn) (not (sequent-node-grounded? sqn)))
                     (dg-sequent-nodes dg))))
    (append (filter (lambda (sqn) (null? (sequent-node-in-arrows sqn))) all)
            (filter (lambda (sqn) (not (null? (sequent-node-in-arrows sqn)))) all))))

;;; PROVED IS READ FROM THE RECORDED INFERENCES (2026-12-17), the same list that the bill is read from.
;;; A node is proved when some recorded inference concludes it and all its hypotheses are proved; a
;;; circle of inferences proves nothing.  The mark `grounded?' on the nodes is for the tactics, which ask
;;; it at every step.
(define (dg-proved-by-inferences? dg root-sqn)
  (let ((proved (make-strong-eqv-hash-table))          ; node -> #t
        (waits  (make-strong-eqv-hash-table)))         ; node -> the inferences that wait for it, each #(count conclusion)
    (define (prove! start)
      (let loop ((todo (list start)))
        (if (pair? todo)
            (let ((n (car todo)))
              (if (hash-table-ref/default proved n #f)
                  (loop (cdr todo))
                  (begin
                    (hash-table-set! proved n #t)
                    (let next ((ws (hash-table-ref/default waits n '())) (more (cdr todo)))
                      (if (null? ws)
                          (loop more)
                          (let ((w (car ws)))
                            (vector-set! w 0 (- (vector-ref w 0) 1))
                            (next (cdr ws) (if (= (vector-ref w 0) 0) (cons (vector-ref w 1) more) more)))))))))))
    (let ((ready '()))
      (for-each (lambda (infn)
                  (let* ((hyps (delete-duplicates (inference-node-hypotheses infn) eq?))
                         (w    (vector (length hyps) (inference-node-conclusion infn))))
                    (if (null? hyps) (set! ready (cons (vector-ref w 1) ready)))
                    (for-each (lambda (h) (hash-table-set! waits h (cons w (hash-table-ref/default waits h '())))) hyps)))
                (dg-inference-nodes dg))
      (for-each prove! ready))
    (hash-table-ref/default proved root-sqn #f)))

;;; Asked by every door that installs a theorem or says that a proof is complete.  The mark and the
;;; inferences say the same, or nothing is installed.
(define (dg-proved? dg root-sqn)
  (and (sequent-node-grounded? root-sqn)
       (or (dg-proved-by-inferences? dg root-sqn)
           (error (string-append "The proof is marked as complete, but the inferences recorded in it do not prove its goal."
                                 "  It cannot be installed.  Start the proof again.")))))

(define (dg-print dg)
  (display "Deduction graph:\n")
  (for-each (lambda (sqn)
              (display "  ")
              (display (sequent-node->string sqn))
              (newline))
            (dg-sequent-nodes dg)))
