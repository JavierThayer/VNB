;;; proof-debt.scm -- the warrant / proof-debt ledger.
;;;
;;; When a proof is installed with (qed NAME), the kernel certifies it relative
;;; to whatever it cited.  But many citations are themselves `asserted' facts
;;; (PSS supports with a warrant, or bare axioms) rather than machine-checked
;;; theorems.  This module computes, for each proven theorem, the SET of
;;; asserted facts it ULTIMATELY rests on -- its "bill" -- so a finished proof
;;; can report `proven modulo {a, b, c}' instead of pretending it is
;;; unconditional.
;;;
;;; Core object -- debt(NAME), a SET (not a multiset, not a path):
;;;   provenance primitive / definitional -> {}           (trusted base)
;;;   provenance asserted                 -> { NAME }      (a debt leaf: rests
;;;                                                          on itself)
;;;   provenance proven                   -> debt(c) unioned over its citations
;;;                                          (inherited transitively; stored)
;;; Computed once at qed from the just-finished *proof-script* and memoized in
;;; *proof-debt*, so each qed is a single union over its directly-cited bills --
;;; no DAG re-walk.  A proven theorem cited by a later proof contributes its
;;; STORED bill, so debt resolves THROUGH proven lemmas down to asserted leaves.
;;;
;;; Citation source: *proof-script* (interactive.scm), the flat (cmd . args)
;;; log qed already saves.  We credit the verbs that carry a THEOREM NAME --
;;; `mac', `ta', `bc*'.  `bc', `subst' and `cut' carry a raw formula, not a
;;; name, so they are not credited (accepted gap; see the spec).  The
;;; deduction graph's `rule' slot holds only the primitive step (backchain /
;;; cut / eq-subst), never the cited lemma -- so we use the script, not the
;;; graph.

;;; --- small set helpers (avoid SRFI-1 dependency) ---------------------

(define (pd-uniq lst)
  ;; dedup, preserving first-seen order
  (let loop ((l lst) (seen '()))
    (cond ((null? l) (reverse seen))
          ((memq (car l) seen) (loop (cdr l) seen))
          (else (loop (cdr l) (cons (car l) seen))))))

(define (pd-union a b)
  (pd-uniq (append a b)))

;;; --- citation scan ---------------------------------------------------

;;; Proof-script verbs whose first argument is a cited theorem/axiom/macete
;;; name.  (bc / subst / cut take raw formulas; ass / di / rfl cite nothing.)
;;; mac-h cites the equivalence it applies to a hypothesis -- its FIRST arg is
;;; the macete/theorem name (the second is the assumption), so it is credited
;;; exactly like mac.  Omitting it would let a hypothesis-side use of a
;;; warranted support (e.g. preimage-complement) escape the debt ledger.
;;; fact cites a PSS theorem forward -- its FIRST arg is the theorem name (the
;;; rest are instantiation terms), so a forward-assembled proof (e.g.
;;; cauchy-subseq-proof) bills its cited supports honestly; crediting proven /
;;; definitional citations resolves to nothing, so only asserted leaves count.
;; 2026-11-23 (sum-expansion): `macm' (macete with minor premises, interactive.scm)
;; cites its theorem as `mac' does; left out, the ledger missed the oracles of a
;; theorem cited only through it.
(define *pd-citing-verbs* '(mac mac-h macm ta bc* fact))

;;; -----------------------------------------------------------------------
;;; THE ORACLE INVENTORY  (2026-08-04)
;;;
;;; A bill answers "which ASSERTED FACTS does this proof rest on".  It says
;;; nothing about the other half of the trust surface: the DECISION PROCEDURES.
;;; `ineq' (Fourier-Motzkin/Farkas), `arith', `crs'/`rs'/`simp' (ring
;;; normalisation) and `sos' are trusted CODE -- sound on their domain, but
;;; believed rather than checked, and they leave no leaf.  So
;;;
;;;     ;; qed rr-zero-lt-one: proven modulo 0
;;;
;;; read "unconditional", when what it means is "unconditional given that the
;;; Farkas engine is right" -- that proof IS one `ineq' call and nothing else.
;;; The bill now carries the oracles too, transitively, exactly as the debt is
;;; carried: a proof that cites a theorem closed by `ineq' inherits `ineq'.
;;;
;;; The verbs are listed HERE rather than read from *tactic-kind* (tactics-help)
;;; because that file loads near the END of *vnb-files*, long after the first
;;; theorem-library proof calls record-proof-debt!.  load.scm compares the two
;;; lists at the end of the load and complains if they have drifted -- the same
;;; arrangement as kernel-rules-audit.
(define *pd-oracle-verbs* '(arith rs crs simp ineq sos))

;;; --- names that are not facts of their own ---------------------------
;;;
;;; Two kinds of name in the theorem table stand for a fact stated ELSEWHERE:
;;;   * a view-specialized companion (X-module-vector-ag, def-functor), whose
;;;     transport is definitional but whose content is X's;
;;;   * an auto-minted -rev companion (X-rev, install-theorem!), which is X
;;;     with a symmetric core flipped -- the same fact, backwards.
;;; Neither carries its own proof, so neither carries its own debt, its own
;;; oracles or its own citations: all three resolve to the source.  Both tables
;;; are written where the companion's NAME is chosen, so nothing here keys on a
;;; name SHAPE.
(define (pd-source-of name)
  (or (view-specialized-source name)
      (rev-companion-source name)))

(define (pd-root-of name)                 ; through a companion of a companion
  (let ((src (pd-source-of name))) (if src (pd-root-of src) name)))

;;; --- the citations the INFERENCES record  (2026-12-16) -----------------
;;;
;;; The typed commands say what the user wrote; the inferences say what the proof uses.  A
;;; command outside *pd-citing-verbs* (`apply-thm', `minimize!'), a rewrite inside a tactic, a
;;; predicate read by the definedness certificate: each is an inference of the graph, and every
;;; inference passes dg-apply-rule!, which calls this recorder.  An installed statement enters a
;;; proof in three ways only: `theorem-assumption' adds it to the context, `macete' and
;;; `macete-hyp' carry its name, and a checker notes the definitions it read.
;;;
;;; What is cited is written down WHEN it is cited: the name, what it stands for, its
;;; provenance, its bill and its statement at that moment.  A name that is proved, restated or retracted before
;;; the qed changes nothing here.  The entry belongs to the inference, so an undo removes it and
;;; a proof set aside keeps it.
(define *inference-citations* (make-key-weak-eqv-hash-table))   ; infn -> (#(NAME ROOT PROV BILL STATEMENT) ..)

(define (pd-citation-entry name)
  (let ((root (pd-root-of name)))
    (vector name root (provenance-of root) (debt-of name) (hash-table-ref/default *theorem-table* name #f))))

;;; The formulas the first hypothesis has in its context and the conclusion has not.
(define (pd-formulas-added hyps concl)
  (if (not (pair? hyps))
      '()
      (let ((old (sequent-assumptions concl)))
        (let loop ((as (sequent-assumptions (car hyps))) (acc '()))
          (cond ((or (null? as) (eq? as old)) (reverse acc))
                ((memq (car as) old) (loop (cdr as) acc))
                (else (loop (cdr as) (cons (wff-formula (car as)) acc))))))))

;;; The names under which F is installed.  The rule hands over the table's own object, so
;;; identity finds it; the list per object is a cache, and every answer is tested against the
;;; table.  Failing that, all names whose statement is alpha-equivalent: more names, a larger bill.
(define *statement-names* (make-key-weak-eqv-hash-table))        ; formula object -> names
(define (pd-names-of-statement f)
  (define (holds? n) (eq? (hash-table-ref/default *theorem-table* n #f) f))
  (define (scan same?)
    (let ((acc '()))
      (hash-table-walk *theorem-table* (lambda (n g) (if (same? g f) (set! acc (cons n acc)))))
      acc))
  (if (not (pair? f))
      (scan alpha-equiv?)
      (let ((known (filter holds? (hash-table-ref/default *statement-names* f '()))))
        (if (pair? known)
            known
            (let ((l (scan eq?)))
              (if (pair? l)
                  (begin (hash-table-set! *statement-names* f l) l)
                  (scan alpha-equiv?)))))))

(define (pd-names-cited rule hyps concl names-read)
  (append
   (case (rule-tag-head rule)
     ((theorem-assumption)
      (append-map (lambda (f)
                    (let ((l (pd-names-of-statement f)))
                      (if (pair? l) l '(unidentified-theorem))))      ; billed as an assertion
                  (pd-formulas-added hyps concl)))
     ((macete macete-hyp) (if (and (pair? rule) (pair? (cdr rule))) (list (cadr rule)) '()))
     (else '()))
   names-read))

(define (pd-record-inference! infn rule hyps concl names-read)
  (let ((names (pd-names-cited rule hyps concl names-read)))
    (if (pair? names)
        (hash-table-set! *inference-citations* infn (map pd-citation-entry (pd-uniq names))))))
(set! *dg-citation-recorder* pd-record-inference!)

;;; Every citation of the graph of PS, abandoned branches included, oldest first.
(define (pd-graph-citations ps)
  (if ps
      (append-map (lambda (infn) (hash-table-ref/default *inference-citations* infn '()))
                  (reverse (dg-inference-nodes (proof-state-dg ps))))
      '()))

(define (pd-settled? prov) (and (memq prov '(primitive definitional)) #t))

;;; Is the citation a fact the ledger lists (a theorem, or anything that carries a bill)?  An
;;; accessor, a functoid and a functor's projection are definitions without a statement.
(define (pd-listed? e)
  (or (and (symbol? (vector-ref e 0)) (hash-table-ref/default *theorem-table* (vector-ref e 0) #f))
      (pair? (vector-ref e 3))))

;;; A THEOREM THAT RESTS ON ITSELF IS REFUSED (2026-12-16).  Called by qed before anything is
;;; installed, when NAME still is what the proof cited.  Citing NAME, one of its companions, or
;;; anything whose bill holds NAME proves nothing about NAME.  Two things are not circles and
;;; pass: an induction hypothesis (it is in the context, no statement is cited) and the unfold
;;; of a DEFINITION that has the theorem's name (it was definitional when it was cited).
(define (refuse-circular-proof! ps name)
  (for-each
   (lambda (e)
     (if (or (and (eq? (vector-ref e 1) name) (not (pd-settled? (vector-ref e 2))))
             (memq name (vector-ref e 3)))
         (error (string-append
                 "qed: the proof of `" (symbol->string name) "' rests on `" (symbol->string name) "' itself: it cites `"
                 (symbol->string (vector-ref e 0)) "'"
                 (if (eq? (vector-ref e 0) name) "" ", which comes from it or was proved with it")
                 ".  Nothing is installed; prove that step in another way."))))
   (pd-graph-citations ps)))

;;; A CITED NAME STILL STATES WHAT THE PROOF USED, OR THE QED IS REFUSED (2026-12-24, KRATTACK7 GG).
;;; Called by qed before anything is installed, beside refuse-circular-proof!.  Each citation entry
;;; holds the statement its name had in *theorem-table* when it was cited (pd-citation-entry, the
;;; table's own object).  A name retracted, restated or redefined since then, through any door, would
;;; leave a bill that names another statement (GG: cite gg1x-rev, close the goals, retract gg1x,
;;; def-predicate gg1x, qed: "proven modulo {gg1x}" with gg1x a definition).  The same statement
;;; installed again (alpha-equivalent) is no change.  An entry that recorded no statement (an accessor,
;;; a functoid, a functor projection, an unidentified theorem) is passed over.  Cost: one pass over the
;;; graph's citation entries, a table lookup and an eq? test each (alpha-equiv? only when the object
;;; changed) -- the pass record-proof-debt! makes anyway.
(define (refuse-stale-citations! ps name)
  (let ((stale
         (pd-uniq
          (filter-map
           (lambda (e)
             (let ((n (vector-ref e 0)) (then (vector-ref e 4)))
               (and then (symbol? n)
                    (let ((now (hash-table-ref/default *theorem-table* n #f)))
                      (and (not (eq? now then))
                           (not (and now (alpha-equiv? now then)))
                           n)))))
           (pd-graph-citations ps)))))
    (if (pair? stale)
        (error (string-append
                "qed: the proof of `" (symbol->string name) "' cites "
                (if (pair? (cdr stale)) "names that no longer state" "a name that no longer states")
                " what the proof used (retracted, restated or redefined after it was cited).  Nothing is"
                " installed; start the proof again:")
               stale))))

(define *proof-oracles* (make-equal-hash-table))   ; proven name -> (verb ...)

;;; The oracles of the proof in PS itself, read off its inferences (2026-12-16): a replayed proof has
;;; no typed command, and a typed command that did nothing has no inference.  The names are the verbs.
(define *oracle-rules*
  '((ineq . ineq) (arith-ground . arith) (arith-forsome . arith) (arith-simplify . arith)
    (comm-ring-simplify . crs) (ring-simplify . rs) (sos . sos)))
(define (graph-oracles ps)
  (if ps
      (pd-uniq (filter-map (lambda (infn) (let ((e (assq (rule-tag-head (inference-node-rule infn)) *oracle-rules*))) (and e (cdr e))))
                           (reverse (dg-inference-nodes (proof-state-dg ps)))))
      '()))

;;; The oracles a script invokes DIRECTLY.
(define (script-oracles script)
  (pd-uniq (filter (lambda (v) (memq v *pd-oracle-verbs*)) (map car script))))

;;; The oracles NAME rests on, transitively.  Mirrors debt-of: an asserted or
;;; primitive leaf invokes nothing, a proven citation contributes its own set.
(define (oracles-of name)
  (let ((src (pd-source-of name)))
    (if src
        (oracles-of src)
        (if (memq (provenance-of name) '(proven certified))
            (hash-table-ref/default *proof-oracles* name '())
            '()))))

;;; A macete verb records the name the USER TYPED, and `cmd-apply-macete'
;;; resolves that name before firing: `resolve-macete-name'
;;; (proof-commands.scm) falls back to NAME-def, because declare-structure and
;;; def-predicate install a predicate's unfold under NAME-def rather than under
;;; the bare name.  So `(mac 'IS-FIELD-RING)' fires the `is-field-ring-def'
;;; macete -- which is `definitional' and carries no debt.
;;;
;;; The ledger has to make the SAME move, and until 2026-09-15 it did not: it
;;; recorded `is-field-ring', which is not a fact in this tree at all (no
;;; axiom, no theorem, no provenance entry), so `debt-of' found nothing and
;;; billed it as an unwarranted leaf forever.  Two of the five unwarranted
;;; leaves in the library were phantoms of exactly this kind -- `is-field-ring'
;;; and `is-vector-space' -- charged against three bills for a name that names
;;; nothing.  The resolution can only redirect a name the macete table already
;;; redirects, so it cannot hide a real leaf.
(define (pd-resolve-citation verb name)
  (if (memq verb '(mac mac-h macm))
      (or (resolve-macete-name name) name)
      name))

;;; The set of names a proof script directly cites.  A compound-macete arg
;;; (e.g. (mac '(series m1 m2))) is NOT a bare name; we log it as an
;;; uncredited citation rather than silently dropping or mis-crediting it.
(define (proof-citations script)
  (let loop ((s script) (acc '()))
    (if (null? s)
        (pd-uniq (reverse acc))
        (let* ((entry (car s)) (verb (car entry)) (args (cdr entry)))
          (cond
            ((not (memq verb *pd-citing-verbs*)) (loop (cdr s) acc))
            ((and (pair? args) (symbol? (car args)))
             (loop (cdr s) (cons (pd-resolve-citation verb (car args)) acc)))
            ((pair? args)
             (display ";; proof-debt: uncredited compound ")
             (display verb) (display " citation ")
             (write (car args)) (newline)
             (loop (cdr s) acc))
            (else (loop (cdr s) acc)))))))

;;; --- the bill --------------------------------------------------------

(define *proof-debt* (make-equal-hash-table))   ; proven name -> bill (name list)
(define *proof-citation-graph* (make-equal-hash-table))  ; proven name -> immediate citations
;;; proven name -> EVERY name its proof cited, definitional ones included (D8,
;;; 2026-11-15).  The cycle graph above drops definitional citations, and a view
;;; companion is definitional; the view-obligation gate's circle test
;;; (structures.scm, view-typing-circles) needs to see them.
(define *proof-all-citations* (make-equal-hash-table))
(define (proof-all-citations-of name)
  (hash-table-ref/default *proof-all-citations* name '()))

;;; debt(NAME): the set of asserted facts NAME ultimately rests on.
;;;
;;; A view-specialized companion (X-module-vector-ag, produced by def-functor)
;;; is stamped `definitional' because the TRANSPORT is definitional -- but its
;;; content is exactly X's, so its debt is X's debt.  Without this case, citing
;;; an asserted structure law through its companion reported an empty bill:
;;; `module-act-neg-one' would read trust:none while resting on the asserted
;;; abelian-group-inverse-unique.  (71 companions had an asserted source.)
;;;
;;; The transport of X along a view V is definitional only where V is typed: V(r) is an IS-TARGET
;;; for every IS-SOURCE r.  That is a theorem, posted by def-functor (D8) and proved apart, so a
;;; companion also carries its debt; while the typing is not proven, its name is the leaf.
(define (pd-view-debt name)
  (let ((v (hash-table-ref/default *view-companion-view* name #f)))
    (cond ((or (not v) (not (hash-table-ref/default *view-obligations* v #f))) '())
          ((view--discharged? v) (debt-of (view-typing-name v)))
          (else (list (view-typing-name v))))))
(define (debt-of name)
  (let ((src (pd-source-of name)))
    (if src
        (pd-union (debt-of src) (pd-view-debt name))
        (case (provenance-of name)
          ((primitive definitional) (if (asserted-then-marked? name) (list name) '()))
          ;; `certified' (certificates.scm): proven by the exam, installed from
          ;; its certificate with the bill recomputed from the recorded citations
          ((proven certified) (pd-stored-bill name))
          (else (list name))))))    ; asserted (the bare default) -> leaf

;;; The bill written by qed or by the certificate, for the statement it was written for
;;; (2026-12-16).  `proven' without a bill is a stamp, not a proof, and a bill of another
;;; statement is not this one's: NAME is then an assertion.
(define *proof-debt-statement* (make-equal-hash-table))      ; name -> the formula billed
(define (pd-store-bill! name bill)
  (table-set! *proof-debt* name bill)
  (table-set! *proof-debt-statement* name (hash-table-ref/default *theorem-table* name #f)))
(define (pd-stored-bill name)
  (let ((bill (hash-table-ref/default *proof-debt* name #f))
        (stmt (hash-table-ref/default *proof-debt-statement* name #f))
        (now  (hash-table-ref/default *theorem-table* name #f)))
    (if (and bill (or (not stmt) (eq? stmt now) (and now (alpha-equiv? stmt now))))
        bill
        (list name))))

;;; Compute and store the bill for the proof just closed under NAME, from the
;;; current *proof-script*.  Returns the bill.  Called by qed AFTER install
;;; (so NAME's own provenance is already 'proven and won't self-cite).
(define (record-proof-debt! name)
  ;; *proof-hidden-citations*: the steps taken inside bc* handlers, which the
  ;; script holds only as quoted forms (interactive.scm, beside record-cmd!).
  ;; 2026-12-16: united with what the inferences of the graph cite.  ENTRIES carry the bill each
  ;; name had when it was cited.
  (let* ((entries (pd-graph-citations *ps*))
         (cits (pd-union (proof-citations
                          (append *proof-script* (reverse *proof-hidden-citations*)))
                         (map (lambda (e) (vector-ref e 0)) (filter pd-listed? entries)))))
    ;; kept for the certificate record (certificates.scm), which must name
    ;; exactly the citations this bill was computed from
    (set! *pd-last-citations* cits)
    (set! *pd-last-entries* entries)
    (table-set! *proof-all-citations* name (filter (lambda (c) (not (eq? c name))) cits))
    ;; The BILL (below) is computed over the FULL citation list and is unchanged
    ;; by the filter here.  The cycle GRAPH, however, must exclude two kinds of
    ;; edge that are never a real proof dependency, or a well-founded induction
    ;; reads as a cycle:
    ;;   (a) the proof's OWN name -- a `mac'/`mac-h' of the theorem's own name is
    ;;       its induction hypothesis / its own predicate's definitional unfold,
    ;;       not a dependence of the theorem on itself;
    ;;   (b) a citation that is DEFINITIONAL at record time -- unfolding a
    ;;       definition (e.g. `mac 'SMITH-STAIRCASE' unfolds the PREDICATE, which
    ;;       shares the case-folded name of the later-proven THEOREM) adds no
    ;;       dependency; debt-of already scores it 0.
    ;; Dropping both is debt-neutral: debt-of(self) is the not-yet-stored '() and
    ;; debt-of(definitional) is '().  It can only remove false cycles, never hide
    ;; a real one (a genuine circular DEPENDENCY runs through proven citations,
    ;; which are kept).
    (table-set! *proof-citation-graph* name
      (filter (lambda (c)
                (and (not (eq? c name))
                     (not (eq? (provenance-of c) 'definitional))))
              cits))
    ;; the ORACLE inventory, transitively -- own calls plus every citation's
    (table-set! *proof-oracles* name
      (let loop ((cs cits) (ors (graph-oracles *ps*)))
        (if (null? cs)
            ors
            (loop (cdr cs) (pd-union ors (oracles-of (car cs)))))))
    ;; NAME itself has no bill yet; what it was when it was cited is in ENTRIES.
    (let loop ((bs (append (map (lambda (c) (if (eq? (pd-root-of c) name) '() (debt-of c))) cits)
                           (map (lambda (e) (vector-ref e 3)) entries)))
               (bill '()))
      (if (null? bs)
          (begin (pd-store-bill! name bill) bill)
          (loop (cdr bs) (if (null? (car bs)) bill (pd-union bill (car bs))))))))

;;; --- circular-dependency detection -----------------------------------
;;; Bills (above) are FROZEN snapshots taken at qed time, so they go stale when
;;; an asserted leaf is later retired to proven -- they cannot be trusted to
;;; reveal a cycle.  This walks the LIVE citation graph instead.  Only proven
;;; theorems have outgoing edges; asserted / primitive / definitional are leaves.
(define (proof-citations-of name)
  (let ((src (pd-source-of name)))
   (if src
      ;; A companion has no proof of its own; its dependencies are its source's.
      ;; Note this adds no edge INTO the source, so a proof that cites both a
      ;; theorem and its own -rev companion gains no self-loop -- the companion
      ;; simply inherits the same out-edges the forward already has.
      (proof-citations-of src)
   (if (memq (provenance-of name) '(proven certified))
      (hash-table-ref/default *proof-citation-graph* name '())
      ;; A non-proven node is a leaf UNLESS it declared (rests-on ...): those
      ;; edges make the asserted reference base a checkable DAG.  A proven node
      ;; ignores any rests-on -- its real proof citations are the truth.
      (rests-on-of name)))))

;;; A path START -> ... -> START through proven-node citations, or #f.  `seen'
;;; is the current path's ancestors, so the walk always terminates.
(define (proof-cycle-from start)
  (let dfs ((node start) (path (list start)) (seen '()))
    (let loop ((cs (proof-citations-of node)))
      (cond
        ((null? cs) #f)
        ((eq? (car cs) start) (reverse (cons start path)))   ; back-edge to start
        ((memq (car cs) seen) (loop (cdr cs)))               ; ancestor already on path
        (else (or (dfs (car cs) (cons (car cs) path) (cons (car cs) seen))
                  (loop (cdr cs))))))))

;;; --- strongly-connected components over the citation graph -----------
;;;
;;; `start' lies on a cycle IFF `start' is in a NONTRIVIAL strongly-connected
;;; component, or cites itself.  So Tarjan decides exactly the predicate
;;; `proof-cycle-from' decides -- the same nodes flagged, no more and no fewer
;;; -- in O(V+E) instead of O(number of distinct paths).
;;;
;;; WHY, AND WHY IT IS NOT A WEAKENING OF THE GATE.  The version this replaces
;;; called `proof-cycle-from' once per name over ~930 proven names, and that
;;; DFS carries the current PATH's ancestors as `seen' rather than a visited
;;; set, so every node is re-explored once per distinct path reaching it.  The
;;; ACYCLIC case -- the normal one -- was the worst case: `covered' grew only
;;; when a cycle was FOUND, so a clean library got a full from-scratch DFS per
;;; name.  Measured 2026-08-27: 510 s of a 638 s library load, 80% of it, and
;;; the reason the full suite went from 3m12s to ~34 min on a 10% larger tree
;;; (the log/exp arc added DEPTH, and path count grows combinatorially in it).
;;;
;;; A visited-memo bolted onto that walk WOULD have been unsound: it asks "does
;;; START lie on a cycle" per start and deliberately ignores back-edges to
;;; non-START ancestors (proof-cycle-from, line 3 of the loop), so a node
;;; cleared under one start could suppress a cycle found under another.  Tarjan
;;; sidesteps that trap by not asking a per-start question at all -- it
;;; computes the components once and reads cycle-membership off them.
;;;
;;; `proof-cycle-from' is UNCHANGED and remains the single-start query (the
;;; suite uses it directly).  It is simply no longer what the gate calls.

(define (pd-sccs roots)
  (let ((index    (make-equal-hash-table))
        (lowlink  (make-equal-hash-table))
        (on-stack (make-equal-hash-table))
        (counter  0)
        (stack    '())
        (comps    '()))
    (define (idx n) (hash-table-ref/default index   n #f))
    (define (low n) (hash-table-ref/default lowlink n 0))
    (define (visit v)
      (hash-table-set! index   v counter)
      (hash-table-set! lowlink v counter)
      (set! counter (+ counter 1))
      (set! stack (cons v stack))
      (hash-table-set! on-stack v #t)
      (for-each
       (lambda (w)
         (cond ((not (idx w))
                (visit w)
                (hash-table-set! lowlink v (min (low v) (low w))))
               ((hash-table-ref/default on-stack w #f)
                (hash-table-set! lowlink v (min (low v) (idx w))))))
       (proof-citations-of v))
      (if (= (low v) (idx v))
          (let pop ((comp '()))
            (let ((w (car stack)))
              (set! stack (cdr stack))
              (hash-table-set! on-stack w #f)
              (if (eq? w v)
                  (set! comps (cons (cons w comp) comps))
                  (pop (cons w comp)))))))
    (for-each (lambda (r) (if (not (idx r)) (visit r))) roots)
    comps))

;;; A cycle v -> ... -> v with every intermediate node inside COMP.  COMP is
;;; strongly connected, so such a path exists, and the search is bounded by the
;;; component -- tiny even when the whole graph is not.
(define (pd-cycle-in comp v)
  (let dfs ((node v) (path (list v)) (seen '()))
    (let loop ((cs (proof-citations-of node)))
      (cond
        ((null? cs) #f)
        ((eq? (car cs) v) (reverse (cons v path)))
        ((or (not (memq (car cs) comp)) (memq (car cs) seen)) (loop (cdr cs)))
        (else (or (dfs (car cs) (cons (car cs) path) (cons (car cs) seen))
                  (loop (cdr cs))))))))

;;; Every distinct dependency cycle among proven theorems, each as a name path
;;; n -> ... -> n.  Empty list = acyclic = every proof is genuinely grounded.
;;;
;;; Seeded from every proven theorem AND every node that declared a rests-on --
;;; so a cycle living entirely in the ASSERTED base (A rests-on B, B rests-on A,
;;; neither proven) is caught, not just cycles through proofs.  Every node with
;;; an out-edge is one or the other, so every cycle carries a seed on it and no
;;; cycle can hide from the sweep.
(define (proof-cycle-check)
  (let loop ((comps (pd-sccs (append *proven-theorem-names*
                                     (rests-on-declared-names))))
             (cycles '()))
    (if (null? comps)
        (reverse cycles)
        (let* ((comp (car comps))
               (cyc  (cond ((pair? (cdr comp)) (pd-cycle-in comp (car comp)))
                           ((memq (car comp) (proof-citations-of (car comp)))
                            (list (car comp) (car comp)))
                           (else #f))))
          (loop (cdr comps) (if cyc (cons cyc cycles) cycles))))))

;;; --- trust level -----------------------------------------------------

;;; Warrant kinds ranked worst -> best for the ledger.  `none' = an asserted
;;; leaf with NO warrant recorded at all (scarier than a hand-wave: nothing was
;;; even claimed to justify it), prepended below the weakest real kind.
;;;
;;; The real kinds follow *warrant-kinds* (macetes.scm) IN ORDER -- which is the
;;; order the manual documents (ch-classification.tex, "weakest to strongest").
;;; This file used to invent its own order with `well-known' and `informal'
;;; swapped, and a comment calling *warrant-kinds* "not a ranking".  It is a
;;; ranking, and the swap was a bug: `informal' means a rigorous paper-proof
;;; exists (just not mechanised), which is STRONGER than `well-known' (a textbook
;;; fact asserted with no argument at all).  The disagreement flipped the
;;; reported tier of 13 theorems.  Fixed 2026-07-10; derived from *warrant-kinds*
;;; now so the two can never drift again.
(define *pd-trust-order* (cons 'none *warrant-kinds*))

(define (pd-rank kind)
  (let loop ((o *pd-trust-order*) (i 0))
    (cond ((null? o) 0)
          ((eq? (car o) kind) i)
          (else (loop (cdr o) (+ i 1))))))

(define (pd-leaf-trust name)
  (let ((w (warrant-of name)))
    (if w (car w) 'none)))

;;; Trust level of a bill = the WORST warrant kind over its leaves.
;;; An empty bill (modulo 0) is fully trusted -> 'proof.
(define (debt-trust-level bill)
  (if (null? bill)
      'proof
      (let loop ((b bill) (worst 'proof))
        (if (null? b)
            worst
            (let ((k (pd-leaf-trust (car b))))
              (loop (cdr b) (if (< (pd-rank k) (pd-rank worst)) k worst)))))))

;;; --- surfaces --------------------------------------------------------

;;; The glossary that heads PROOF-DEBT.md and is linked from THEOREMS.md.  One
;;; copy of the vocabulary, so a reader of any theorem-listing surface can
;;; decode `proven modulo {...} [trust: ...]' without reading the source.
(define (pd--legend)
  (display "## Reading an entry\n\n")
  (display "A proof's **bill** is the set of `asserted` facts it ultimately\n")
  (display "leans on -- resolved transitively: a cited *proven* lemma\n")
  (display "contributes its own bill, a *primitive* axiom or *definitional*\n")
  (display "fact contributes nothing, and an *asserted* fact contributes\n")
  (display "itself.  Each such fact is a **leaf** of the bill.\n\n")
  (display "- **`proven modulo 0`** (an *empty bill*) -- the proof rests only\n")
  (display "  on the trusted base (the fixed primitive axioms, the kernel\n")
  (display "  inference rules, and definitions).  Nothing asserted stands\n")
  (display "  between it and the kernel; this is the strongest thing a proof\n")
  (display "  can report, and it carries **no** trust tier.\n")
  (display "- **`proven modulo {a, b, ...}`** -- the proof is unconditional\n")
  (display "  *given* a, b, ...  Discharging every leaf (proving it, or making\n")
  (display "  it a definition) would collapse the bill to 0.\n\n")
  (display "The **trust tier** `[trust: K]` of a non-empty bill is the warrant\n")
  (display "of its **weakest** leaf -- one shaky leaf caps the whole proof.\n")
  (display "Tiers, weakest to strongest (from `*warrant-kinds*`; see the\n")
  (display "manual, ch. Classification):\n\n")
  (display "| tier | the weakest leaf is... |\n")
  (display "|------|------------------------|\n")
  (display "| **`none`** | asserted with **no warrant at all** -- a backlog item, not a category |\n")
  (display "| `hand-wave` | a heuristic / plausibility argument, not rigorous |\n")
  (display "| `well-known` | a standard textbook fact, asserted without argument |\n")
  (display "| `reference` | cites a specific named source |\n")
  (display "| `informal` | a rigorous paper-proof exists, just not mechanised in VNB |\n")
  (display "| `proof` | a machine-checked VNB proof exists |\n\n")
  (display "So `[trust: none]` is the **weakest** report (some leaf justifies\n")
  (display "nothing), and `modulo 0` -- no tier -- is the strongest.\n\n"))

(define (pd-display-set names)
  (display "{")
  (let loop ((n names) (first #t))
    (unless (null? n)
      (unless first (display ", "))
      (display (car n))
      (loop (cdr n) #f)))
  (display "}"))

;;; (1) inline at qed: always print the modulo line.  LABEL is `proven' for a
;;; proof that ran in this image; a theorem installed from its certificate
;;; (certificates.scm) passes "certified" -- `proven' alone means the
;;; proof ran here.
(define *pd-last-citations* '())
(define *pd-last-entries* '())           ; the same from the inferences, with statement and bill
(undoable-variable! (lambda () *pd-last-citations*) (lambda (v) (set! *pd-last-citations* v)))
(undoable-variable! (lambda () *pd-last-entries*) (lambda (v) (set! *pd-last-entries* v)))
(define (announce-proof-debt name bill #!optional label)
  (display ";; qed ") (display name) (display ": ")
  (display (if (default-object? label) "proven" label))
  (display " modulo ")
  (if (null? bill) (display "0") (pd-display-set bill))
  (unless (null? bill)
    (display "  [trust: ") (display (debt-trust-level bill)) (display "]"))
  ;; ... and the trusted CODE it leans on, which leaves no leaf in the bill.
  (let ((ors (hash-table-ref/default *proof-oracles* name '())))
    (unless (null? ors)
      (display "  [oracles: ")
      (let loop ((o ors) (first #t))
        (unless (null? o)
          (unless first (display " "))
          (display (car o))
          (loop (cdr o) #f)))
      (display "]")))
  (newline))

;;; (2) REPL query.
(define (debt-of-proof name)
  (let ((bill (debt-of name)))
    (display name) (display ": ")
    (case (provenance-of name)
      ((primitive definitional)
       (display "trusted (") (display (provenance-of name)) (display ") -- modulo 0"))
      ((proven certified)
       (display (if (eq? (provenance-of name) 'certified)
                    "certified (proof not run in this image) modulo "
                    "proven modulo "))
       (if (null? bill) (display "0") (pd-display-set bill))
       (unless (null? bill)
         (display "  [trust: ") (display (debt-trust-level bill)) (display "]")))
      (else
       (display "asserted leaf -- rests on itself")
       (let ((w (warrant-of name)))
         (display "  [warrant: ") (display (if w (car w) 'NONE)) (display "]"))))
    (let ((ors (oracles-of name)))
      (unless (null? ors)
        (display "\n  trusted code: ") (write ors)
        (display "  -- decision procedures the proof leans on; they leave no")
        (display "\n                leaf in the bill, so `modulo 0' means")
        (display " `modulo 0 AND these'")))
    (newline)
    bill))

;;; (2a) CERTIFICATION STAMP.  The VNB test (vnb-test: a periodic full run of
;;; every proof script in sequence) records, per proven theorem, the date its
;;; proof last re-ran to QED.  An at-load proof is certified by the load that
;;; runs it; a standalone proof script (e.g. calculus/*) is certified only when
;;; the VNB test runs it.  Stamps live in reference/certification.scm (a list of
;;; (certify! 'name "date") forms) which load.scm loads if present -- so (status)
;;; can show "certified <date>": the proof claim with a date behind it, not just
;;; the word "proven".  PSS members are NEVER certified here (excused by design).
(define *certifications* (make-equal-hash-table))   ; name -> date string
(define (certify! name date) (hash-table-set! *certifications* name date))
(define (certification-of name) (hash-table-ref/default *certifications* name #f))

;;; (2b) STATUS: one command, every axis.  Answers "what IS this result, and
;;;      is its proof complete?" without the user having to remember which of
;;;      provenance-of / warrant-of / debt-of-proof / *support-theorem-names*
;;;      to call.  "complete" is not a separate flag: a result is as complete
;;;      as its provenance + modulo line say it is.  The legend:
;;;        primitive    -- a kernel axiom; trusted by fiat, no proof expected.
;;;        definitional -- introduced by a definition; true by construction.
;;;        asserted     -- ASSUMED, not proved.  Its own justification is only
;;;                        the warrant (if any).  This is the "not complete" case.
;;;        proven       -- closed by qed.  "modulo 0" = unconditional relative
;;;                        to the trusted base (primitive + definitional); i.e.
;;;                        as complete as anything gets here.  "modulo {..}" =
;;;                        proven, but still leaning on those asserted leaves.
(define (status name)
  (let ((prov (provenance-of name))
        (pss? (memq name *support-theorem-names*))
        (w    (warrant-of name)))
    (display name) (display ":") (newline)
    (display "  provenance : ") (display prov)
    (case prov
      ((primitive)    (display "   (kernel axiom -- trusted by fiat)"))
      ((definitional) (display "   (true by construction)"))
      ((proven)       (display "   (closed by qed)"))
      ((certified)    (display "   (proven by the exam; installed from its certificate, no proof in this image)"))
      (else           (display "   (ASSUMED, not proved)")))
    (newline)
    (display "  PSS        : ") (display (if pss? "yes (curated support theorem)" "no"))
    (newline)
    (display "  warrant    : ")
    (if w (begin (display (car w)) (display " -- ") (display (cdr w)))
          (display "NONE"))
    (newline)
    (let ((cert (certification-of name)))
      (display "  completion : ")
      (cond
        ((memq prov '(primitive definitional))
         (display "n/a -- trusted base, modulo 0"))
        ((memq prov '(proven certified))
         (let ((bill (debt-of name)))
           (if (null? bill)
               (display "COMPLETE -- proven modulo 0 (unconditional)")
               (begin (display "proven modulo ") (pd-display-set bill)
                      (display "  [trust: ") (display (debt-trust-level bill))
                      (display "]")))))
        ;; asserted in the catalog (cached so the everyday load need not re-run
        ;; it) but its proof SCRIPT ran to QED in the last VNB test -- genuinely
        ;; proven, just not re-proved at load.  Certification makes this honest.
        (cert (display "PROVEN by a certified script (cached as asserted for load speed)"))
        (w    (display "asserted on a warrant -- no machine proof"))
        (else (display "INCOMPLETE -- asserted; rests on itself")))
      (newline)
      ;; A "certified" line wherever there is a proof claim to vouch for:
      ;; proven provenance, OR a certification stamp on an asserted entry.
      (when (or (memq prov '(proven certified)) cert)
        (display "  certified  : ")
        (if cert (begin (display "VNB test ") (display cert))
                 (display "NOT since last VNB test run -- proof unverified"))
        (newline)))))

;;; --- keystones: the ranking, as a VALUE ---------------------------------
;;;
;;; The reverse index below has always computed this and always buried it -- at
;;; line ~6000 of a 559 KB PROOF-DEBT.md that nobody opens.  The ranking IS the
;;; worklist: an asserted leaf cited by 63 bills is worth sixty-three times what
;;; a leaf cited by one is, and discharging `ord-well-ordered' (2026-08-03) moved
;;; 16 bills for an afternoon's work on exactly that basis.  So compute it
;;; separately and let the load print the head of it.
;;;
;;; Returns ((leaf count warrant-kind) ...), most-cited first.
(define (debt-keystones)
  (let ((rev (make-equal-hash-table)))
    (hash-table-walk *proof-debt*
      (lambda (p bill)
        (for-each (lambda (leaf)
                    (hash-table-set! rev leaf
                      (cons p (hash-table-ref/default rev leaf '()))))
                  bill)))
    (sort (map (lambda (leaf)
                 (let ((w (warrant-of leaf)))
                   (list leaf
                         (length (hash-table-ref/default rev leaf '()))
                         (if w (car w) 'NONE))))
               (hash-table-keys rev))
          (lambda (a b)
            (if (= (cadr a) (cadr b))
                (string<? (symbol->string (car a)) (symbol->string (car b)))
                (> (cadr a) (cadr b)))))))

;;; Print the head of the ranking.  Wired into load.scm beside the other
;;; end-of-load reports; (debt-keystones) at the REPL gives the whole list.
(define (report-keystones #!optional n)
  (let ((n (if (default-object? n) 15 n))
        (ks (debt-keystones)))
    (display ";; debt keystones -- the asserted facts the most proofs lean on\n")
    (display ";;   (discharge one and every bill below it improves; full list in\n")
    (display ";;    reference/PROOF-DEBT.md, or (debt-keystones) for the data)\n")
    (let loop ((ks ks) (i 0))
      (when (and (pair? ks) (< i n))
        (let ((e (car ks)))
          (display ";;   ") (display (cadr e))
          (display (if (< (cadr e) 10) "   " "  "))
          (display (car e))
          (display "  [warrant: ") (display (caddr e)) (display "]")
          (newline))
        (loop (cdr ks) (+ i 1))))))

;;; (3) PROOF-DEBT.md: forward map (each proven theorem -> outstanding base)
;;;     AND reverse keystone index (each asserted leaf -> proven dependents,
;;;     "discharge X -> unlocks N").
(define (proof-debt-ledger)
  (let* ((path  (string-append *reference-dir* "PROOF-DEBT.md"))
         (proven (sort (hash-table-keys *proof-debt*)
                       (lambda (a b) (string<? (symbol->string a)
                                               (symbol->string b)))))
         ;; reverse index: leaf -> list of proven dependents
         (rev   (make-equal-hash-table)))
    (for-each
      (lambda (p)
        (for-each
          (lambda (leaf)
            (hash-table-set! rev leaf
              (cons p (hash-table-ref/default rev leaf '()))))
          (hash-table-ref/default *proof-debt* p '())))
      proven)
    (with-output-to-file path
      (lambda ()
        (display "# Proof Debt Ledger\n\n")
        (display "Auto-generated by `(proof-debt-ledger)`.  ")
        (display (length proven))
        (display " proven theorem(s); each is certified by the kernel relative\n")
        (display "to the `asserted` facts listed as its outstanding base.\n\n")
        (pd--legend)
        ;; --- forward ---
        (display "## Forward: proven theorem -> outstanding base\n\n")
        (if (null? proven)
            (display "_No proofs installed via `qed` yet._\n\n")
            (for-each
              (lambda (p)
                (let ((bill (hash-table-ref/default *proof-debt* p '())))
                  (display "### ") (display p)
                  (display "  *(trust: ") (display (debt-trust-level bill))
                  (display ")*\n\n")
                  (let ((ors (hash-table-ref/default *proof-oracles* p '())))
                    (unless (null? ors)
                      (display "*trusted code: ")
                      (let lp ((o ors) (first #t))
                        (unless (null? o)
                          (unless first (display ", "))
                          (display "`") (display (car o)) (display "`")
                          (lp (cdr o) #f)))
                      (display "* -- decision procedures, sound on their domain")
                      (display " but believed rather than checked; they leave no leaf below.\n\n")))
                  (if (null? bill)
                      (display "proven **modulo 0** -- unconditional.\n\n")
                      (begin
                        (display "proven modulo:\n\n")
                        (for-each
                          (lambda (leaf)
                            (let ((w (warrant-of leaf)))
                              (display "- `") (display leaf) (display "` -- ")
                              (if w
                                  (begin (display "*warrant ") (display (car w))
                                         (display ":* ") (display (cdr w)))
                                  (display "**NO WARRANT**"))
                              (newline)))
                          bill)
                        (newline)))))
              proven))
        ;; --- reverse keystone index ---
        (display "## Reverse: asserted leaf -> proven dependents (keystones first)\n\n")
        (display "Prove a high-count leaf first: it helps the most proofs at once.\n\n")
        (let ((leaves (sort (hash-table-keys rev)
                            (lambda (a b)
                              (let ((na (length (hash-table-ref/default rev a '())))
                                    (nb (length (hash-table-ref/default rev b '()))))
                                (if (= na nb)
                                    (string<? (symbol->string a) (symbol->string b))
                                    (> na nb)))))))
          (if (null? leaves)
              (display "_No outstanding asserted leaves._\n\n")
              (for-each
                (lambda (leaf)
                  (let* ((deps (sort (hash-table-ref/default rev leaf '())
                                     (lambda (a b) (string<? (symbol->string a)
                                                             (symbol->string b)))))
                         (w    (warrant-of leaf)))
                    (display "- `") (display leaf) (display "` (")
                    (display (length deps)) (display ") ")
                    (display "[warrant: ") (display (if w (car w) 'NONE))
                    (display "] -> ")
                    (let loop ((d deps) (first #t))
                      (unless (null? d)
                        (unless first (display ", "))
                        (display (car d))
                        (loop (cdr d) #f)))
                    (newline)))
                leaves)))))
    path))


;;; --- (3b) DEBT-BUNDLE.md: the pile, raked into heaps -------------------
;;;
;;; PROOF-DEBT.md is a FLAT list -- every proven theorem with the set of
;;; asserted leaves under it, plus a reverse index ranked by citation count.
;;; Two things it cannot tell you, and this file is those two things.
;;;
;;; WHAT TO PROVE NEXT.  Citation count is the WRONG ranking and the tree has
;;; the scar to prove it: `nary-neg-1' headed `debt-keystones' with 14
;;; dependents and was worth NOTHING on its own, because every bill naming it
;;; also named `nary-minus-2'.  The tier of a bill is its WORST leaf, so
;;; discharging a leaf buys nothing until it is the LAST one in the bills that
;;; name it.  The ranking below is therefore a GREEDY WHAT-IF: repeatedly take
;;; the leaf that would empty the most bills outright, remove it from every
;;; bill, and go again.  It answers "prove these N, in this order, and N bills
;;; reach modulo 0", which is the question, and it re-measures itself on every
;;; load so it cannot go stale.
;;;
;;; WHERE A BILL COMES FROM.  A 115-leaf bill is not 115 problems; it is two or
;;; three arcs cited by name.  Each leaf is attributed to the DIRECT citation it
;;; entered through, so `free-length-le-generators' reads as "89 via
;;; smith-diagonalization, 42 via free-transport" rather than as a wall of
;;; symbols.  Attribution is by containment in `debt-of' of each direct
;;; citation, so a leaf reachable through two citations is counted under both --
;;; the columns are entry routes, not a partition, and they do not sum to the
;;; bill.
(define (db--bill-list)                  ; ((name . leaves) ...), non-empty only
  (let ((out '()))
    (hash-table-walk *proof-debt*
      (lambda (p bill) (when (pair? bill) (set! out (cons (cons p bill) out)))))
    out))

;;; One greedy round: the leaf that empties the most bills, and how many.
(define (db--best-leaf bills)
  (let ((h (make-equal-hash-table)) (best #f) (bn 0))
    (for-each (lambda (b)
                (when (= 1 (length (cdr b)))
                  (hash-table-set! h (cadr b)
                    (+ 1 (hash-table-ref/default h (cadr b) 0)))))
              bills)
    (hash-table-walk h
      (lambda (k v)
        (when (or (> v bn)
                  (and (= v bn) best (string<? (symbol->string k)
                                               (symbol->string best))))
          (set! best k) (set! bn v))))
    (cons best bn)))

;;; The ranking, as DATA: ((leaf cleared-count warrant-kind) ...), in order.
;;; Ties broken by name so the file is reproducible across loads.
(define (debt-greedy-order #!optional limit)
  (let ((limit (if (default-object? limit) 40 limit)))
    (let loop ((bills (db--bill-list)) (i 0) (acc '()))
      (let ((r (db--best-leaf bills)))
        (if (or (not (car r)) (>= i limit))
            (reverse acc)
            (let* ((leaf (car r))
                   (short (map (lambda (b) (cons (car b) (delete leaf (cdr b)))) bills))
                   (w     (warrant-of leaf)))
              (loop (filter (lambda (b) (pair? (cdr b))) short)
                    (+ i 1)
                    (cons (list leaf (cdr r) (if w (car w) 'NONE)) acc))))))))

;;; ((citation . how-many-of-NAME's-bill-it-accounts-for) ...), biggest first.
;;; --- re-proving a theorem honestly -----------------------------------
;;;
;;; To re-derive a proven theorem you must cite neither it NOR ANY CONSEQUENCE
;;; of it -- otherwise the argument is circular through a detour, and nothing in
;;; the tree will say so: a self-citation is filtered out of the cycle graph by
;;; `record-proof-debt!' (deliberately, for the induction-hypothesis case), and
;;; the recorded bill of a re-proof reproduces the original one exactly.
;;; Demonstrated 2026-09-05.
;;;
;;; THEOREM-CONSEQUENCES is that forbidden set: NAME together with every proven
;;; theorem whose proof transitively cites it.  Reverse reachability over the
;;; live citation graph, with companion names (`X-rev') folded onto their source
;;; so citing the companion counts as citing X.
(define (theorem-consequences name)
  (let ((rev (make-equal-hash-table)))
    (hash-table-walk *proof-citation-graph*
      (lambda (n cits)
        (for-each (lambda (c)
                    (let ((tgt (or (pd-source-of c) c)))
                      (hash-table-set! rev tgt
                        (cons n (hash-table-ref/default rev tgt '())))))
                  cits)))
    (let loop ((frontier (list (or (pd-source-of name) name))) (seen '()))
      (cond ((null? frontier)
             (sort seen (lambda (a b) (string<? (symbol->string a) (symbol->string b)))))
            ((memq (car frontier) seen) (loop (cdr frontier) seen))
            (else
             (loop (append (hash-table-ref/default rev (car frontier) '()) (cdr frontier))
                   (cons (car frontier) seen)))))))

;;; What the CURRENT proof script cites that it must not, if the goal is to
;;; re-derive NAME independently.  Returns the offending citations (a list);
;;; '() means the proof so far is independent of NAME.  Run it BEFORE `qed' --
;;; afterwards the bill will not tell you.
(define (check-independent name)
  (let* ((forbidden (theorem-consequences name))
         (cited     (proof-citations *proof-script*))
         (bad       (filter (lambda (c)
                              (memq (or (pd-source-of c) c) forbidden))
                            cited)))
    (if (null? bad)
        (begin (display ";; independent of ") (display name)
               (display ": nothing cited from its ")
               (display (length forbidden))
               (display "-theorem consequence set\n"))
        (begin (display ";; NOT INDEPENDENT -- cites ") (write bad) (newline)))
    bad))

(define (debt-entry-routes name)
  (let* ((bill (debt-of name))
         (cits (delete-duplicates
                (hash-table-ref/default *proof-citation-graph* name '())))
         (rows (map (lambda (c)
                      (cons c (length (filter (lambda (l) (member l bill))
                                              (debt-of c)))))
                    cits)))
    (sort (filter (lambda (r) (> (cdr r) 0)) rows)
          (lambda (a b)
            (if (= (cdr a) (cdr b))
                (string<? (symbol->string (car a)) (symbol->string (car b)))
                (> (cdr a) (cdr b)))))))

(define (debt-bundle-md)
  (let* ((path  (string-append *reference-dir* "DEBT-BUNDLE.md"))
         (bills (db--bill-list))
         (all   (length (hash-table-keys *proof-debt*)))
         (order (debt-greedy-order 40))
         (big   (sort (filter (lambda (b) (>= (length (cdr b)) 10)) bills)
                      (lambda (a b)
                        (if (= (length (cdr a)) (length (cdr b)))
                            (string<? (symbol->string (car a)) (symbol->string (car b)))
                            (> (length (cdr a)) (length (cdr b))))))))
    (with-output-to-file path
      (lambda ()
        (display "# The Debt Bundle\n\n")
        (display "Auto-generated by `(debt-bundle-md)` at load.  ")
        (display all) (display " proven result(s); ")
        (display (- all (length bills)))
        (display " bill `modulo 0`, ")
        (display (length bills)) (display " carry a bill.\n\n")
        (display "`PROOF-DEBT.md` lists every bill flat.  This file answers four\n")
        (display "questions that list cannot: **what is worth proving next**,\n")
        (display "**where a long bill comes from**, **which asserted supports no\n")
        (display "bill names at all** (section 3), since the first two see only the\n")
        (display "leaves that some proven theorem leans on, and **which asserted names\n")
        (display "carry no warrant at all** (section 4), whether or not they are in the\n")
        (display "PSS.\n\n")
        ;; --- 1. the greedy ranking
        (display "## 1. What to prove next (greedy what-if)\n\n")
        (display "Ranked by bills CLEARED, not by citations: a leaf buys nothing\n")
        (display "until it is the last unproven one in the bills that name it.  Each\n")
        (display "row assumes every row above it is already discharged.\n\n")
        (display "| # | leaf | warrant | bills cleared | running total |\n")
        (display "|---|------|---------|---------------|---------------|\n")
        (let loop ((o order) (i 1) (run 0))
          (unless (null? o)
            (let ((run (+ run (cadr (car o)))))
              (display "| ") (display i)
              (display " | `") (display (car (car o)))
              (display "` | ") (display (caddr (car o)))
              (display " | ") (display (cadr (car o)))
              (display " | ") (display run) (display " |\n")
              (loop (cdr o) (+ i 1) run))))
        (newline)
        ;; --- 2. entry-route attribution for the long bills
        (display "## 2. Where the long bills come from\n\n")
        (display "Every bill of ten leaves or more, with each leaf attributed to the\n")
        (display "direct citation it entered through.  Routes OVERLAP -- a leaf\n")
        (display "reachable two ways is counted twice -- so the columns do not sum to\n")
        (display "the bill.  A route carrying most of a bill is the arc to attack.\n\n")
        (if (null? big)
            (display "_No bill has ten or more leaves._\n\n")
            (for-each
             (lambda (b)
               (display "### ") (display (car b))
               (display "  *(") (display (length (cdr b)))
               (display " leaves, trust: ") (display (debt-trust-level (cdr b)))
               (display ")*\n\n")
               (let ((routes (debt-entry-routes (car b))))
                 (if (null? routes)
                     (display "_Leaves are cited directly; no intermediate route._\n\n")
                     (begin
                       (for-each (lambda (r)
                                   (display "- ") (display (cdr r))
                                   (display " via `") (display (car r)) (display "`\n"))
                                 (if (> (length routes) 8) (list-head routes 8) routes))
                       (newline)))))
             big))
        ;; --- 3. the supports no bill names (the user, 2026-09-17: the greedy
        ;; ranking above scores these ZERO, so two-thirds of the PSS was
        ;; invisible to "what to prove next"; `ball-is-set' was one of them)
        (display "## 3. Asserted supports on NO bill\n\n")
        (let* ((pss  (collapse-rev-names
                      (filter (lambda (n) (memq n *support-theorem-names*))
                              (sort (hash-table-keys *theorem-table*)
                                    (lambda (a b) (string<? (symbol->string a)
                                                            (symbol->string b)))))))
               (onb  (let ((h (make-equal-hash-table)))
                       (for-each (lambda (b) (for-each (lambda (l) (hash-table-set! h l #t))
                                                       (cdr b)))
                                 bills)
                       h))
               (off  (filter (lambda (n) (not (hash-table-ref/default onb n #f))) pss))
               (tier (lambda (n) (let ((w (warrant-of n))) (if w (car w) 'NONE))))
               (tiers '(proof none hand-wave well-known reference informal)))
          (display "The PSS has ") (display (length pss))
          (display " entries; ") (display (- (length pss) (length off)))
          (display " are a leaf of some bill and appear in sections 1-2; these ")
          (display (length off))
          (display " are cited by nothing proven, so no bill moves when one is\n")
          (display "discharged -- and nothing above lists them.  Grouped by warrant tier;\n")
          (display "a `proof` warrant on an asserted fact claims a machine-checked proof\n")
          (display "that does not exist, so that group comes first.\n\n")
          (for-each
           (lambda (t)
             (let ((mem (filter (lambda (n) (eq? (tier n) t)) off)))
               (when (pair? mem)
                 (display "### warrant `") (display t) (display "`  (")
                 (display (length mem)) (display ")\n\n")
                 (for-each (lambda (n)
                             (display "- `") (display n) (display "`")
                             (let ((c (topic-of n)))
                               (when c (display "  _") (display c) (display "_")))
                             (newline))
                           mem)
                 (newline))))
           tiers)
          (let ((other (filter (lambda (n) (not (memq (tier n) tiers))) off)))
            (when (pair? other)
              (display "### other warrant kinds  (") (display (length other)) (display ")\n\n")
              (for-each (lambda (n) (display "- `") (display n) (display "`\n")) other)
              (newline))))
        ;; --- 4. asserted names with NO warrant (the user's decision, 2026-09-18:
        ;; the survey scratchpad/r7p/r7p-survey.scm becomes a generated section).
        ;; Sections 1-3 start from bills and from the PSS; a bare
        ;; `add-axiom!' with no `warrant!' is in neither unless some proof
        ;; happens to cite it, so no generated document listed these.
        (display "## 4. Asserted names with NO warrant\n\n")
        (let* ((billed (let ((h (make-equal-hash-table)))
                         (for-each (lambda (b)
                                     (for-each (lambda (l)
                                                 (hash-table-update!/default
                                                  h l (lambda (k) (+ k 1)) 0))
                                               (cdr b)))
                                   bills)
                         h))
               (bare  (collapse-rev-names
                       (sort (filter (lambda (n)
                                       (and (eq? (provenance-of n) 'asserted)
                                            (not (warrant-of n))
                                            (not (view-specialized-source n))))
                                     (hash-table-keys *theorem-table*))
                             (lambda (a b) (string<? (symbol->string a)
                                                     (symbol->string b))))))
               (file-of (lambda (n)
                          (let ((src (hash-table-ref/default *theorem-source* n #f)))
                            (if src
                                (let ((pn (->pathname src)))
                                  (string-append
                                   (let ((d (pathname-directory pn)))
                                     (if (and (pair? d) (pair? (cdr d)))
                                         (string-append (car (last-pair d)) "/")
                                         ""))
                                   (pathname-name pn)))
                                "(no source recorded)"))))
               (files (let loop ((ns bare) (acc '()))
                        (cond ((null? ns)
                               (sort acc (lambda (a b) (string<? a b))))
                              ((member (file-of (car ns)) acc) (loop (cdr ns) acc))
                              (#t (loop (cdr ns) (cons (file-of (car ns)) acc)))))))
          (display "Provenance `asserted`, no `warrant!`, not a view companion: ")
          (display (length bare))
          (display " name(s).  Each is debt that says nothing about why it is\n")
          (display "believed; a bill that names one reads `trust: none`.  The number after\n")
          (display "a name is the count of bills naming it (absent: on no bill).  Several\n")
          (display "carry a comment that sketches a derivation nobody ran: read the source\n")
          (display "before choosing between a proof, a definition and a warrant.\n\n")
          (for-each
           (lambda (f)
             (let ((mem (filter (lambda (n) (string=? (file-of n) f)) bare)))
               (display "### ") (display f) (display "  (")
               (display (length mem)) (display ")\n\n")
               (for-each (lambda (n)
                           (display "- `") (display n) (display "`")
                           (let ((k (hash-table-ref/default billed n 0)))
                             (when (> k 0)
                               (display "  **") (display k) (display " bill(s)**")))
                           (newline))
                         mem)
               (newline)))
           files))
        (display "---\n\n_Regenerated on every library load; do not hand-edit._\n")))
    path))

;;; --- asserted-duplicate-audit (2026-09-19) ------------------------------
;;; An ASSERTED statement that is alpha-equivalent to a statement settled under ANOTHER
;;; name (proven, primitive or definitional).  Such a leaf is discharged by one citation,
;;; and no ranking can see it, because bills and rankings go by NAME.  The two cases that
;;; prompted the gate, both found by proving agents on 2026-09-19: `rr-prod-pos' was
;;; `rr-mul-pos' with other binder names, and `fun-codomain-superset' was the proven
;;; `fun-codomain-subset'.  Returns a list of (asserted-name . settled-name); candidates
;;; are bucketed by tree size, so the cost is a couple of seconds on the whole table.
(define (asserted-duplicate-audit)
  (let* ((names (hash-table-keys *theorem-table*))
         (raw   (lambda (n)
                  (let ((f (hash-table-ref/default *theorem-table* n #f)))
                    (and f (call-with-current-continuation
                            (lambda (k)
                              (with-exception-handler
                               (lambda (e) (k #f))
                               (lambda () (if (wff? f) (wff-formula f) f)))))))))
         (size  (lambda (e) (let walk ((e e))
                              (if (pair? e) (+ 1 (walk (car e)) (walk (cdr e))) 1))))
         (index (make-equal-hash-table))
         (hits  '()))
    (for-each
     (lambda (n)
       (if (memq (provenance-of n) '(proven primitive definitional))
           (let ((r (raw n)))
             (if r (hash-table-update!/default
                    index (size r) (lambda (l) (cons (cons n r) l)) '())))))
     names)
    (for-each
     (lambda (a)
       (if (and (eq? (provenance-of a) 'asserted)
                (not (view-specialized-source a)))
           (let ((ra (raw a)))
             (if ra
                 (for-each
                  (lambda (cand)
                    (if (and (not (eq? (car cand) a))
                             (call-with-current-continuation
                              (lambda (k)
                                (with-exception-handler
                                 (lambda (e) (k #f))
                                 (lambda () (alpha-equiv? ra (cdr cand)))))))
                        (set! hits (cons (cons a (car cand)) hits))))
                  (hash-table-ref/default index (size ra) '()))))))
     names)
    (sort hits (lambda (x y) (string<? (symbol->string (car x))
                                       (symbol->string (car y)))))))

;;; --- proven-duplicate-audit (2026-09-20) --------------------------------
;;; The sibling of asserted-duplicate-audit, for PROVEN statements: groups of two or more
;;; proven names whose statements are alpha-equivalent.  Harmless to soundness; it costs
;;; work (the same fact proven two or three times -- 17 groups were found by a text scan on
;;; 2026-09-19, among them three lemmas a driver re-proved 900 lines below itself) and it
;;; clutters search.  Companions minted by the system are not duplicates and are skipped:
;;; a `-rev' companion has a rev-companion-source, a view companion a
;;; view-specialized-source.  Candidates are bucketed by `formula-hash', which is invariant
;;; under renaming of bound variables, so alpha-equiv? runs only inside a bucket.
;;; Returns a list of groups, each a list of names sorted by name.
(define (proven-duplicate-audit)
  (let* ((raw   (lambda (n)
                  (let ((f (hash-table-ref/default *theorem-table* n #f)))
                    (and f (call-with-current-continuation
                            (lambda (k)
                              (with-exception-handler
                               (lambda (e) (k #f))
                               (lambda () (if (wff? f) (wff-formula f) f)))))))))
         (same? (lambda (a b)
                  (call-with-current-continuation
                   (lambda (k)
                     (with-exception-handler
                      (lambda (e) (k #f))
                      (lambda () (alpha-equiv? a b)))))))
         (index (make-equal-hash-table))
         (groups '()))
    (for-each
     (lambda (n)
       (if (and (memq (provenance-of n) '(proven certified))
                (not (rev-companion-source n))
                (not (view-specialized-source n)))
           (let ((r (raw n)))
             (if r
                 (let ((h (call-with-current-continuation
                           (lambda (k)
                             (with-exception-handler
                              (lambda (e) (k #f))
                              (lambda () (formula-hash r)))))))
                   (if h
                       ;; each bucket is a list of CLASSES, a class a list of (name . formula)
                       (let* ((classes (hash-table-ref/default index h '()))
                              (hit (let loop ((cs classes))
                                     (cond ((null? cs) #f)
                                           ((same? r (cdr (car (car cs)))) (car cs))
                                           (#t (loop (cdr cs)))))))
                         (hash-table-set!
                          index h
                          (if hit
                              (map (lambda (c) (if (eq? c hit) (cons (cons n r) c) c)) classes)
                              (cons (list (cons n r)) classes))))))))))
     (hash-table-keys *theorem-table*))
    (hash-table-walk
     index
     (lambda (h classes)
       (for-each
        (lambda (c)
          (if (pair? (cdr c))
              (set! groups
                    (cons (sort (map car c)
                                (lambda (x y) (string<? (symbol->string x) (symbol->string y))))
                          groups))))
        classes)))
    (sort groups (lambda (x y) (string<? (symbol->string (car x))
                                         (symbol->string (car y)))))))

;;; --- (4) status audit ------------------------------------------------
;;; Survey the WHOLE catalog on the status axes and surface the hygiene
;;; questions behind "what is, and what SHOULD be, the status of each":
;;;   - provenance census (primitive/definitional/asserted/proven);
;;;   - the asserted pile broken down by warrant quality -- `none' is the
;;;     scary tier (assumed AND unjustified);
;;;     NB asserted is NOT itself a defect in library-build phase; an
;;;     asserted leaf with NO warrant is the thing to chase;
;;;   - PSS supports that are asserted-with-no-warrant (rewrite rules the
;;;     prover trusts yet nothing justifies);
;;;   - proven theorems still modulo a non-empty base (the keystones).
;;; Drift (a result we BELIEVE is proven but stored asserted) is not
;;; machine-detectable here -- it shows up as an asserted-trust-none entry
;;; whose name reads like a theorem; eyeball the list for those.
(define (sa--by name)            ; classify into a coarse bucket symbol
  (let ((p (provenance-of name)))
    (case p
      ((primitive definitional proven) p)
      ((certified) 'proven)            ; proven by the exam
      (else 'asserted))))

(define (status-audit)
  (let* ((all   (hash-table-keys *theorem-table*))
         (prim  (filter (lambda (n) (eq? (sa--by n) 'primitive)) all))
         (defn  (filter (lambda (n) (eq? (sa--by n) 'definitional)) all))
         (prov  (filter (lambda (n) (eq? (sa--by n) 'proven)) all))
         (asrt  (filter (lambda (n) (eq? (sa--by n) 'asserted)) all))
         ;; asserted, bucketed by warrant tier (pd-leaf-trust -> kind or 'none)
         (tiers (map (lambda (k)
                       (cons k (filter (lambda (n) (eq? (pd-leaf-trust n) k)) asrt)))
                     *pd-trust-order*))
         (none  (cdr (assq 'none tiers)))
         ;; PSS supports that are unjustified asserted leaves
         (pss-bad (filter (lambda (n) (and (memq n *support-theorem-names*)
                                           (memq n none)))
                          all))
         ;; asserted facts carrying a 'proof warrant: the warrant claims a
         ;; machine proof, so provenance OUGHT to be `proven'.  (The load-time
         ;; invariant misses these when they are PSS; we don't.)
         (claims-proof (filter (lambda (n)
                                 (let ((w (warrant-of n)))
                                   (and w (eq? (car w) 'proof))))
                               asrt))
         ;; proven theorems still resting on a non-empty base
         (keystone (filter (lambda (n) (not (null? (debt-of n)))) prov))
         (sym<  (lambda (a b) (string<? (symbol->string a) (symbol->string b))))
         (path  (string-append *reference-dir* "STATUS-AUDIT.md")))
    ;; --- REPL summary ---
    (display ";; status-audit: ") (display (length all)) (display " results -- ")
    (display (length prim)) (display " primitive, ")
    (display (length defn)) (display " definitional, ")
    (display (length prov)) (display " proven, ")
    (display (length asrt)) (display " asserted\n")
    (display ";;   asserted by warrant: ")
    (for-each (lambda (t) (unless (null? (cdr t))
                            (display (length (cdr t))) (display " ")
                            (display (car t)) (display "  ")))
              tiers)
    (newline)
    (display ";;   FLAGS: ") (display (length none))
    (display " asserted-no-warrant, ")
    (display (length pss-bad)) (display " PSS-unjustified, ")
    (display (length claims-proof)) (display " asserted-claims-proof, ")
    (display (length keystone)) (display " proven-modulo-nonzero\n")
    (display ";;   full report -> ") (display path) (newline)
    ;; --- the report ---
    (with-output-to-file path
      (lambda ()
        (display "# Status Audit\n\n")
        (display "Auto-generated by `(status-audit)`.  Census of every named ")
        (display "result on the status axes, and the hygiene flags behind ")
        (display "\"what *should* the status be\".\n\n")
        (display "Per-result detail: `(status 'name)` at the REPL.\n\n")
        (display "## Census\n\n")
        (display "| provenance | count | meaning |\n|---|---|---|\n")
        (display "| primitive | ") (display (length prim))
        (display " | kernel axiom, trusted by fiat |\n")
        (display "| definitional | ") (display (length defn))
        (display " | true by construction |\n")
        (display "| proven | ") (display (length prov))
        (display " | closed by `qed` |\n")
        (display "| asserted | ") (display (length asrt))
        (display " | assumed, not proved |\n\n")
        (display "## Asserted, by warrant tier\n\n")
        (display "Worst -> best.  `none` = assumed *and* unjustified.\n\n")
        (display "| tier | count |\n|---|---|\n")
        (for-each (lambda (t)
                    (display "| ") (display (car t)) (display " | ")
                    (display (length (cdr t))) (display " |\n"))
                  tiers)
        (newline)
        (display "## FLAG: asserted with no warrant (")
        (display (length none)) (display ")\n\n")
        (display "Each should get a `(warrant! ...)`, be proved, or be ")
        (display "retired if a definition now subsumes it.  Scan for names ")
        (display "that read like *theorems* -- those are status drift.\n\n")
        (for-each (lambda (n) (display "- `") (display n) (display "`\n"))
                  (sort none sym<))
        (newline)
        (display "## FLAG: PSS supports that are unjustified (")
        (display (length pss-bad)) (display ")\n\n")
        (display "Curated rewrite rules the prover trusts, yet nothing ")
        (display "justifies them.  Highest-priority warrants.\n\n")
        (if (null? pss-bad)
            (display "_None._\n\n")
            (for-each (lambda (n) (display "- `") (display n) (display "`\n"))
                      (sort pss-bad sym<)))
        (newline)
        (display "## FLAG: asserted, but warrant claims a proof (")
        (display (length claims-proof)) (display ")\n\n")
        (display "The `proof` warrant says machine-proven, so provenance ")
        (display "ought to be `proven` (or the warrant downgraded).  Drift.\n\n")
        (if (null? claims-proof)
            (display "_None._\n\n")
            (for-each (lambda (n) (display "- `") (display n) (display "`\n"))
                      (sort claims-proof sym<)))
        (newline)
        (display "## FLAG: proven, modulo a non-empty base (")
        (display (length keystone)) (display ")\n\n")
        (display "Proven by `qed` but still leaning on asserted leaves.  ")
        (display "See `PROOF-DEBT.md` for each bill.\n\n")
        (for-each (lambda (n)
                    (display "- `") (display n) (display "` modulo ")
                    (let ((bill (debt-of n)))
                      (let loop ((b bill) (first #t))
                        (unless (null? b)
                          (unless first (display ", "))
                          (display (car b)) (loop (cdr b) #f))))
                    (display "  *(trust: ") (display (debt-trust-level (debt-of n)))
                    (display ")*\n"))
                  (sort keystone sym<))))
    path))

;;; -----------------------------------------------------------------------
;;; COMP PREDICATIVITY AUDIT (2026-10-14, the user's decision (e) on the META
;;; design; docs/meta-k2-admissibility-2026-10-08.md s.15).
;;;
;;; WHY IT EXISTS.  The kernel accepts every comprehension term (COMP x p): it
;;; certifies the class DEFINED (pi--defined?) and comp-mem-intro / -elim read
;;; membership off p.  When p quantifies over CLASSES that is Morse-Kelley
;;; comprehension, which NBG does not have; the META core's CR-DEF-COMP says so.
;;; The user chose to MEASURE before restricting the kernel: this audit lists
;;; every COMP term whose condition holds a quantifier not confined to sets.  If
;;; the list stays empty, the kernel restriction to predicative comprehension and
;;; a fatal gate are the next step -- the user's decision, not this audit's.
;;; DONE 2026-10-15 (the user's decision (i)): comp-mem-intro / -elim REFUSE an
;;; impredicative COMP (primitive-inferences.scm, rule-checkers-schema.scm; IOTA
;;; in the condition is refused as well), and this audit is a FATAL gate in a
;;; strict load (comp-predicativity-gate!, load.scm).  It still catches what the
;;; kernel rules do not see: a COMP named in a proof's commands or an installed
;;; formula without ever being opened.
;;;
;;; WHAT COUNTS AS CONFINED TO SETS.  A bound variable is a set when the
;;; condition makes it a member of something:
;;;   (FORALL y (IMPLIES A _))   with (IN y C) among the conjuncts of A;
;;;   (FORSOME y B)              with (IN y C) among the conjuncts of B.
;;; Any other quantifier inside a COMP condition is reported.  The test is
;;; syntactic and conservative: a quantifier confined by some other route (a
;;; pair membership, a predicate implying sethood) is reported, for a reader to
;;; judge.  The comprehension variable itself is a set by comp-mem-intro's
;;; (IN y SET) obligation and is not tested.
;;;
;;; WHERE IT LOOKS.  A COMP term reaches a proof only through (1) the argument
;;; of a recorded command (a `fact' term, a `cut' / `have!' claim, an
;;; instantiation): `qed' passes the proof's script, the bc*-hidden steps
;;; included, to comp-predicativity-note!; (2) an installed formula; (3) a
;;; functoid body.  (2) and (3) are scanned at load end.  NOT seen: a COMP term
;;; typed inside a STRING argument (the surface parser), and the proofs of a
;;; CERTIFIED load, which do not run -- the exam (VNB_CERTIFIED=off) is the
;;; run that covers every proof.  The audit never raises; the GATE that reads
;;; it (load.scm) is fatal in a strict load since 2026-10-15.

(define *comp-impredicative-uses* '())   ; ((name . (COMP ...)) ...), newest first

(define (comp--conjuncts f)
  (if (and (pair? f) (eq? (car f) 'AND) (= (length f) 3))
      (append (comp--conjuncts (cadr f)) (comp--conjuncts (caddr f)))
      (list f)))

;;; VIAGAP (2026-10-29; VIAGAP-REPORT.md s.1): the audit's own statement of the
;;; widened guard and of the defined-head reading (the kernel's two copies are in
;;; primitive-inferences.scm and rule-checkers-schema.scm).  A guard of v: (IN v C);
;;; (P .. v ..) at a confining position of P; (IN s C) with v a list component of s;
;;; (= s t) with v a list component of s or t, or v = s / t with the other side a
;;; list term.  A defined head passes when every definiens passes.
(define (comp--member-guard? v f)
  (comp--any? (lambda (c) (cpa--guard? v c)) (comp--conjuncts f)))

(define cpa--defs (make-strong-eqv-hash-table))      ; head -> ((name kind params body) ..)
(define cpa--closures (make-strong-eqv-hash-table))  ; head -> ((arity . positions) ..)
(define cpa--stamp #f)
(define cpa--mstamp #f)
(define cpa--verdict (make-strong-eqv-hash-table))
(define cpa--conf (make-strong-eqv-hash-table))
(define cpa--lpos (make-strong-eqv-hash-table))
(define cpa--lterm (make-strong-eqv-hash-table))
(define cpa--logic '(AND OR NOT IMPLIES IFF FORALL FORSOME IOTA IN = == < <= SEP COMP BIG-UNION VNB-LAMBDA
                     LIST IF TRUTH FALSITY))

(define (cpa--refresh!)
  (let ((k (list *pi-via-generation* (hash-table-size *functoid-registry*))))
    (if (not (equal? k cpa--stamp))
        (begin
          (set! cpa--defs (make-strong-eqv-hash-table))
          (set! cpa--closures (make-strong-eqv-hash-table))
          (hash-table-walk *theorem-table*
            (lambda (name f)
              (let ((prov (provenance-of name)))
                ;; a `-rev' companion defines nothing (F-W1-1)
                (if (and (memq prov '(definitional primitive)) (not (rev-companion-source name)))
                    (let strip ((m f) (vs '()))
                      (cond ((and (pair? m) (eq? (car m) 'FORALL) (= (length m) 3) (symbol? (cadr m)))
                             (strip (caddr m) (cons (cadr m) vs)))
                            ((and (pair? m) (= (length m) 3) (memq (car m) '(IFF IMPLIES))
                                  (pair? (cadr m)) (symbol? (car (cadr m)))
                                  (not (memq (car (cadr m)) cpa--logic))
                                  (cpa--distinct-of? (cdr (cadr m)) vs))
                             (if (eq? (car m) 'IFF)
                                 (hash-table-update!/default cpa--defs (car (cadr m))
                                   (lambda (l) (cons (list name 'pred (cdr (cadr m)) (caddr m)) l)) '())
                                 (if (eq? prov 'primitive)
                                     (let ((pos (cpa--in-positions (cdr (cadr m)) (comp--conjuncts (caddr m)))))
                                       (if (pair? pos)
                                           (hash-table-update!/default cpa--closures (car (cadr m))
                                             (lambda (l) (cons (cons (length (cdr (cadr m))) pos) l)) '()))))))
                            (#t #f)))))))
          ;; constants: def-constant's recorded equations only
          (for-each
           (lambda (entry)
             (if (and (pair? entry) (symbol? (car entry)) (not (memq (car entry) cpa--logic)))
                 (for-each
                  (lambda (ax)
                    (let ((f (and (pair? ax) (symbol? (car ax)) (hash-table-ref/default *theorem-table* (car ax) #f))))
                      (if (and (pair? f) (memq (car f) '(= ==)) (= (length f) 3) (eq? (cadr f) (car entry))
                               (memq (provenance-of (car ax)) '(definitional primitive)))
                          (hash-table-update!/default cpa--defs (car entry)
                            (lambda (l) (cons (list (car ax) 'const '() (caddr f)) l)) '()))))
                  (cdr entry))))
           (let ((d (library-definitions *library*))) (if (list? d) d '())))
          (set! cpa--stamp k)))
    (let ((mk (list k (hash-table-size *theorem-table*))))
      (if (not (equal? mk cpa--mstamp))
          (begin (set! cpa--verdict (make-strong-eqv-hash-table))
                 (set! cpa--conf (make-strong-eqv-hash-table))
                 (set! cpa--lpos (make-strong-eqv-hash-table))
                 (set! cpa--lterm (make-strong-eqv-hash-table))
                 (set! cpa--mstamp mk))))))

(define (cpa--distinct-of? args vs)
  (and (= (length args) (length vs))
       (let loop ((as args))
         (or (null? as)
             (and (symbol? (car as)) (memq (car as) vs) (not (memq (car as) (cdr as))) (loop (cdr as)))))))

(define (cpa--in-positions args leaves)
  (let loop ((i 1) (as args) (out '()))
    (if (null? as) out
        (loop (+ i 1) (cdr as)
              (if (comp--any? (lambda (c) (and (pair? c) (eq? (car c) 'IN) (= (length c) 3) (eq? (cadr c) (car as))))
                              leaves)
                  (cons i out) out)))))

(define (cpa--fun h)
  (let ((e (hash-table-ref/default *functoid-registry* h #f)))
    (and (pair? e) (list? (car e)) (pair? (cdr e)) e)))

(define (cpa--definientia h)
  (let ((e (cpa--fun h)))
    (append (if e (list (list 'term (car e) (cadr e))) '())
            (let loop ((rs (hash-table-ref/default cpa--defs h '())) (out '()))
              (cond ((null? rs) out)
                    ((hash-table-ref/default *theorem-table* (car (car rs)) #f)
                     (loop (cdr rs) (cons (cdr (car rs)) out)))
                    (#t (loop (cdr rs) out)))))))

(define (cpa--head? h)
  (and (symbol? h) (not (memq h cpa--logic))
       (or (cpa--fun h) (pair? (hash-table-ref/default cpa--defs h '())))))

(define (cpa--list-term? t)
  (and (pair? t)
       (or (eq? (car t) 'LIST)
           (and (symbol? (car t))
                (let ((m (hash-table-ref/default cpa--lterm (car t) 'unk)))
                  (if (eq? m 'unk)
                      (begin (hash-table-set! cpa--lterm (car t) #f)
                             (let ((r (let ((e (cpa--fun (car t)))) (and e (cpa--list-term? (cadr e)) #t))))
                               (hash-table-set! cpa--lterm (car t) r) r))
                      m))))))

(define (cpa--listed f)
  (let ((m (hash-table-ref/default cpa--lpos f 'unk)))
    (if (not (eq? m 'unk)) m
        (begin (hash-table-set! cpa--lpos f '())
               (let ((r (let ((e (cpa--fun f)))
                          (if e
                              (let loop ((i 1) (ps (car e)) (out '()))
                                (if (null? ps) out
                                    (loop (+ i 1) (cdr ps) (if (cpa--component? (car ps) (cadr e)) (cons i out) out))))
                              '()))))
                 (hash-table-set! cpa--lpos f r) r)))))

(define (cpa--component? v t)
  (and (pair? t) (list? t)
       (cond ((eq? (car t) 'LIST)
              (comp--any? (lambda (a) (or (eq? a v) (cpa--component? v a))) (cdr t)))
             ((and (symbol? (car t)) (cpa--fun (car t)))
              (let ((pos (cpa--listed (car t))))
                (let loop ((i 1) (as (cdr t)))
                  (and (pair? as)
                       (or (and (memv i pos) (or (eq? (car as) v) (cpa--component? v (car as))))
                           (loop (+ i 1) (cdr as)))))))
             (#t #f))))

(define (cpa--confining p)
  (let ((m (hash-table-ref/default cpa--conf p 'unk)))
    (if (not (eq? m 'unk)) m
        (begin
          (hash-table-set! cpa--conf p '())
          (let ((r (append (hash-table-ref/default cpa--closures p '())
                           (let loop ((ds (cpa--definientia p)) (out '()))
                             (if (null? ds) out
                                 (let ((d (car ds)))
                                   (loop (cdr ds)
                                         (if (eq? (car d) 'pred)
                                             (let pl ((i 1) (ps (cadr d)) (pos '()))
                                               (if (null? ps)
                                                   (if (pair? pos) (cons (cons (length (cadr d)) pos) out) out)
                                                   (pl (+ i 1) (cdr ps)
                                                       (if (cpa--spine? (car ps) (caddr d)) (cons i pos) pos))))
                                             out))))))))
            (hash-table-set! cpa--conf p r)
            r)))))

(define (cpa--spine? v b)
  (cond ((and (pair? b) (eq? (car b) 'FORSOME) (= (length b) 3) (not (eq? (cadr b) v))) (cpa--spine? v (caddr b)))
        ((and (pair? b) (eq? (car b) 'AND) (= (length b) 3)) (or (cpa--spine? v (cadr b)) (cpa--spine? v (caddr b))))
        ((and (pair? b) (eq? (car b) 'OR) (= (length b) 3)) (and (cpa--spine? v (cadr b)) (cpa--spine? v (caddr b))))
        (#t (cpa--guard? v b))))

(define (cpa--guard? v c)
  (and (pair? c) (list? c)
       (cond ((eq? (car c) 'IN)
              (and (= (length c) 3) (or (eq? (cadr c) v) (cpa--component? v (cadr c)))))
             ((eq? (car c) '=)
              (and (= (length c) 3)
                   (or (cpa--component? v (cadr c)) (cpa--component? v (caddr c))
                       (and (eq? (cadr c) v) (cpa--list-term? (caddr c)))
                       (and (eq? (caddr c) v) (cpa--list-term? (cadr c))))))
             ((and (symbol? (car c)) (not (memq (car c) cpa--logic)))
              (let ((n (length (cdr c))) (confs (cpa--confining (car c))))
                (let loop ((i 1) (as (cdr c)))
                  (and (pair? as)
                       (or (and (eq? (car as) v) (comp--any? (lambda (x) (and (= (car x) n) (memv i (cdr x)) #t)) confs))
                           (loop (+ i 1) (cdr as)))))))
             (#t #f))))

;;; #f when every definiens of H passes the audit's relation, else an offender.
(define (cpa--verdict-of h)
  (let ((m (hash-table-ref/default cpa--verdict h 'unk)))
    (if (not (eq? m 'unk)) m
        (begin
          (hash-table-set! cpa--verdict h (list 'CYCLE h))
          (let ((r (let loop ((ds (cpa--definientia h)))
                     (cond ((null? ds) #f)
                           ((let ((u (comp--unconfined-quantifiers (caddr (car ds))))) (and (pair? u) (car u)))
                            => (lambda (o) o))
                           (#t (loop (cdr ds)))))))
            (hash-table-set! cpa--verdict h r)
            r)))))

(define (comp--any? pred l)
  (let loop ((l l)) (cond ((null? l) #f) ((pred (car l)) #t) (#t (loop (cdr l))))))

;;; The audit must never fail a qed or a load: an error inside it is printed and
;;; swallowed, and the caller gets DEFAULT.
(define (comp--safe default thunk)
  (call-with-current-continuation
    (lambda (k)
      (with-exception-handler
        (lambda (e)
          (display ";; comp-predicativity-audit: internal error, skipped: ")
          (display (condition/report-string e)) (newline)
          (k default))
        thunk))))

;;; Is this quantifier node confined to sets?
;;; NBGSEP (2026-10-25, the user's decision (ii) and option (b)): the relation of
;;; the kernel's two tests, stated a third time -- a DEFERRED guard confines (an
;;; antecedent on the universal's implicational spine, a leaf of the existential's
;;; conjunctive spine, the spines read through further binders of the same kind
;;; that do not rebind v), and an IOTA is confined by a top-level conjunct
;;; (IN v C) of its body; otherwise an IOTA is reported, as the kernel refuses it.
(define (comp--confined-quantifier? q)
  (let ((head (car q)) (v (cadr q)) (body (caddr q)))
    (define (forall-spine b)
      (cond ((and (pair? b) (eq? (car b) 'FORALL) (= (length b) 3) (not (eq? (cadr b) v)))
             (forall-spine (caddr b)))
            ((and (pair? b) (eq? (car b) 'IMPLIES) (= (length b) 3))
             (or (comp--member-guard? v (cadr b)) (forall-spine (caddr b))))
            ((and (pair? b) (eq? (car b) 'NOT) (= (length b) 2))      ; VIAGAP
             (comp--member-guard? v (cadr b)))
            (#t #f)))
    (define (forsome-spine b) (cpa--spine? v b))      ; VIAGAP: AND, FORSOME, OR (both sides)
    (case head
      ((FORALL) (forall-spine body))
      ((FORSOME) (forsome-spine body))
      ((IOTA) (comp--member-guard? v body))
      (else #t))))

;;; The unconfined quantifiers inside p (nested COMPs included: their own
;;; conditions are walked as part of p).  VIAGAP: and (VIA h inner) for each defined
;;; head of p, application or bare constant, whose definientia do not all pass.
(define (comp--unconfined-quantifiers p)
  (cpa--refresh!)
  (let walk ((e p) (acc '()))
    (cond ((symbol? e)
           (if (cpa--head? e)
               (let ((o (cpa--verdict-of e))) (if o (cons (list 'VIA e o) acc) acc))
               acc))
          ((functoid? e)
           (walk (functoid-body e) (walk (map cdr (functoid-bindings e)) acc)))
          ((not (pair? e)) acc)
          ((and (memq (car e) '(FORALL FORSOME IOTA)) (= (length e) 3) (symbol? (cadr e)))
           (walk (caddr e) (if (comp--confined-quantifier? e) acc (cons e acc))))
          (#t (let loop ((xs e) (acc acc))
                (if (pair? xs) (loop (cdr xs) (walk (car xs) acc)) acc))))))

;;; Every impredicative COMP subterm of an arbitrary S-expression.
(define (comp-impredicative-subterms e)
  (let walk ((e e) (acc '()))
    (cond ((not (pair? e)) acc)
          ((and (eq? (car e) 'COMP) (= (length e) 3))
           (let ((acc (if (pair? (comp--unconfined-quantifiers (caddr e))) (cons e acc) acc)))
             (walk (caddr e) acc)))
          (#t (let loop ((xs e) (acc acc))
                (if (pair? xs) (loop (cdr xs) (walk (car xs) acc)) acc))))))

;;; Called by qed with the proof's recorded commands.
(define (comp-predicativity-note! name script)
  (comp--safe #f (lambda () (comp-predicativity-note--raw! name script))))

(define (comp-predicativity-note--raw! name script)
  (for-each (lambda (t)
              (if (not (member (cons name t) *comp-impredicative-uses*))
                  (set! *comp-impredicative-uses* (cons (cons name t) *comp-impredicative-uses*))))
            (comp-impredicative-subterms script)))

;;; NBGSEP (2026-10-25): the same audit for the SET-BUILDING binders.  Every
;;; SEP(x, A, p), BIG-UNION(z, A, b) and VNB-LAMBDA(bs, A, b) subterm, of an
;;; installed formula or a functoid body, whose condition / body holds a binder
;;; not confined to sets by the relation above.  The kernel refuses such a term
;;; in every rule that builds or reads a set from it; this audit catches a
;;; STATEMENT that names one.  ((source . term) ...).  The gate that reads it
;;; (binder-predicativity-gate!, load.scm) is fatal in a strict load.
(define (binder-impredicative-subterms e)
  (let walk ((e e) (acc '()))
    (cond ((not (pair? e)) acc)
          ((and (memq (car e) '(SEP BIG-UNION VNB-LAMBDA)) (= (length e) 4))
           (let ((acc (if (pair? (comp--unconfined-quantifiers (cadddr e))) (cons e acc) acc)))
             (walk (cadddr e) (walk (caddr e) acc))))
          (#t (let loop ((xs e) (acc acc))
                (if (pair? xs) (loop (cdr xs) (walk (car xs) acc)) acc))))))

;;; VIAGAP F2 (2026-10-29; W2D, 2026-11-10).  A definitional or primitive MEMBERSHIP IFF
;;;      forall .. [guard =>] ( x IN T(..) <=> phi )
;;; (the NAME-class axioms `s in PID <=> IS-PID(s)', the constructor memberships) asserts the
;;; class { x | phi } exactly as a COMP would, and no audit above read it.  This returns the
;;; condition phi of such a formula (x bound by one of the leading FORALLs), else #f; the
;;; audit applies the one relation (comp--unconfined-quantifiers) to it.  The -rev companion
;;; (phi <=> x IN T) is not of this shape and is not read twice.
(define (membership-iff-condition f)
  (let loop ((m f) (vs '()))
    (cond ((and (pair? m) (eq? (car m) 'FORALL) (= (length m) 3) (symbol? (cadr m)))
           (loop (caddr m) (cons (cadr m) vs)))
          ((and (pair? m) (eq? (car m) 'IMPLIES) (= (length m) 3)) (loop (caddr m) vs))
          ((and (pair? m) (eq? (car m) 'IFF) (= (length m) 3)
                (pair? (cadr m)) (eq? (car (cadr m)) 'IN) (= (length (cadr m)) 3)
                (symbol? (cadr (cadr m))) (memq (cadr (cadr m)) vs))
           (caddr m))
          (#t #f))))

;;; ((name . iff-formula) ...) for the definitional / primitive membership IFFs whose
;;; condition quantifies beyond sets.
(define (impredicative-membership-iffs)
  (comp--safe '()
    (lambda ()
      (let ((found '()))
        (for-each (lambda (name)
                    (if (memq (provenance-of name) '(definitional primitive))
                        (let* ((f (hash-table-ref/default *theorem-table* name #f))
                               (phi (and f (membership-iff-condition f))))
                          (if (and phi (pair? (comp--unconfined-quantifiers phi)))
                              (set! found (cons (cons name f) found))))))
                  (hash-table-keys *theorem-table*))
        found))))

(define (binder-predicativity-audit)
  (comp--safe '() binder-predicativity-audit--raw))

(define (binder-predicativity-audit--raw)
  (let ((found '()))
    (for-each (lambda (name)
                (let ((f (hash-table-ref/default *theorem-table* name #f)))
                  (if f (for-each (lambda (t) (set! found (cons (cons name t) found)))
                                  (binder-impredicative-subterms f)))))
              (hash-table-keys *theorem-table*))
    (for-each (lambda (name)
                (let ((reg (hash-table-ref/default *functoid-registry* name #f)))
                  (if (and reg (pair? reg) (pair? (cdr reg)))
                      (for-each (lambda (t) (set! found (cons (cons name t) found)))
                                (binder-impredicative-subterms (cadr reg))))))
              (hash-table-keys *functoid-registry*))
    (append (impredicative-membership-iffs) found)))        ; VIAGAP F2

;;; ((source . term) ...): proofs noted so far, then installed formulas, then functoid bodies.
(define (comp-predicativity-audit)
  (comp--safe '() comp-predicativity-audit--raw))

(define (comp-predicativity-audit--raw)
  (let ((found (reverse *comp-impredicative-uses*)))
    (for-each (lambda (name)
                (let ((f (hash-table-ref/default *theorem-table* name #f)))
                  (if f (for-each (lambda (t) (set! found (cons (cons name t) found)))
                                  (comp-impredicative-subterms f)))))
              (hash-table-keys *theorem-table*))
    (for-each (lambda (name)
                (let ((reg (hash-table-ref/default *functoid-registry* name #f)))
                  (if reg (for-each (lambda (t) (set! found (cons (cons name t) found)))
                                    (comp-impredicative-subterms (cadr reg))))))
              (hash-table-keys *functoid-registry*))
    found))
