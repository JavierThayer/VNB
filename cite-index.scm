;;; cite-index.scm -- MEASURED citation affinity: P(theorem cited | head in goal).
;;;
;;; WHY THIS EXISTS.  Every ranking lane in `suggest.scm' orders candidates by a
;;; syntactic proxy for relevance -- fingerprint specificity, connective count,
;;; term size, "does the landed formula introduce a head the sequent does not
;;; mention".  Each proxy was written from ONE goal that provoked it, and each
;;; has a counterexample: specificity buries `class-extensionality', the
;;; vocabulary filter demotes a bridging lemma, and the ubiquitous-head list is
;;; a hand-maintained blacklist of thirteen symbols.  The harvester
;;; (`harvest.scm') put a number on the result: the move the author actually
;;; took is offered 23% of the time, and for `fact' -- the commonest citation
;;; tactic in the library, 3666 recorded steps -- 16%.
;;;
;;; The user's design for the fix: "there should be some kind of user-editable
;;; filter that excludes and includes stuff" (that is `*what-now-suppress*' /
;;; `*what-now-pin*'), and behind it, measured frequencies rather than more hand
;;; proxies.  This file is the measurement.
;;;
;;; THE DATA IS ALREADY IN MEMORY, and no replay is needed to read it.  Pair
;;; each proof with the STATEMENT of the theorem it proves, and one pass gives,
;;; exactly:
;;;
;;;     how many proofs whose statement mentions `dist' cite `metric-triangle'
;;;
;;; -- which is what the hand-written vocabulary filter is a crude guess at.
;;;
;;; THE SOURCES (2026-12-21, the user's approval of the four index defects).
;;; The index was built from `*proof-script-table*' alone, the command list that
;;; `qed' files.  A theorem installed from its certificate has no script, and
;;; the production band is a STRICT build: on the band of 2026-12-21 it held 152
;;; scripts, the proofs that build ran, beside 22195 proven theorems.  So the
;;; index counted the generated projections and nothing else, every score was
;;; near the neutral 1, and the forward lane's measured re-ranking was off
;;; without a word.  The proofs counted now are every name in
;;; `*proof-all-citations*' (proof-debt.scm), which `qed' and the certified
;;; install both fill (the ledger's citations: the citing tactics' names, a
;;; `mac' name resolved as the macete table resolves it, and what the proof's
;;; inferences cite), together with every name that has a script.  The names a
;;; proof cites are the ledger's, united with the naming steps of its script
;;; when it has one.  A script is a source, never the only one.  The statement
;;; comes from `*theorem-table*'.
;;;
;;; THE UNIT IS THE PROOF, NOT THE STEP, and that is a deliberate approximation
;;; rather than a limitation we failed to notice.  The exact per-step quantity
;;; would be P(cited here | heads of THIS sequent), and computing it needs the
;;; sequent at each step, i.e. replay.  The proof-level quantity needs no replay
;;; at all, so it covers every proof, and the vocabulary of a proof is largely
;;; set by its statement.  What it CANNOT see: that a citation is characteristic
;;; of the SECOND half of a proof, after the unfolds have brought in vocabulary
;;; the statement never had.  A count is still "how many proofs": a proof citing
;;; a name nine times is one piece of evidence.
;;;
;;; WHAT IT IS NOT.  Not a model, not learned, no parameters.  It is a set of
;;; tables and a ratio, recomputed from the live tables, so it cannot drift from
;;; the library the way a written-out data file would.  It is built lazily on
;;; first use -- the library proofs load long after this file, so there is
;;; nothing to count at load time -- and built again when the library has
;;; changed since (`cite--ready!').
;;;
;;; SELECTION BIAS, stated once and inherited from the harvester: the library
;;; was written by someone who already knew which lemma to cite.  This measures
;;; what an expert cited, not what is objectively relevant, and a lemma nobody
;;; has yet had occasion to use scores as no-evidence rather than as bad.

;;; The tactics whose first argument NAMES a library fact.  `inst+' and `subst'
;;; are excluded on purpose: their first argument is an assumption index or a
;;; formula, not a name.
(define *cite--naming-tactics* '(fact bc bc* ta mac mac-h wbc))

;;; A recorded step is `(fact metric-self-zero m a)' -- the arguments are
;;; VALUES, already evaluated.  A hand-written or emitted one may carry the
;;; quote.  Accept both; anything else contributes no name.
(define (cite--step-name step)
  (and (pair? step)
       (memq (car step) *cite--naming-tactics*)
       (pair? (cdr step))
       (let ((a (cadr step)))
         (cond ((symbol? a) a)
               ((and (pair? a) (eq? (car a) 'quote) (pair? (cdr a))) (cadr a))
               (else #f)))))

;;; The name a step CITES: a `mac' / `mac-h' name resolved as `cmd-apply-macete'
;;; resolves it (`pd-resolve-citation', proof-debt.scm), so a script's
;;; `(mac 'is-field-ring)' and the ledger's `is-field-ring-def' are one name.
(define (cite--step-citation step)
  (let ((c (cite--step-name step)))
    (and (symbol? c)
         (let ((r (pd-resolve-citation (car step) c)))
           (if (symbol? r) r c)))))

;;; ---- the tables ------------------------------------------------------
;;; Filled in one pass by `cite--build!'; #f until then.  A proof is counted by
;;; its INDEX; a posting is the sorted vector of the indices of the proofs that
;;; have the property, so every count is the length of a posting or the size of
;;; the intersection of two.  The pair tables of the old build, (head . thm) and
;;; (u . t) keyed, would hold millions of entries over 22195 proofs; the
;;; postings hold one entry per (proof, head) and per (proof, citation).

(define *cite--nscripts*   #f)   ; proofs counted (the name is the old one)
(define *cite--proofs*     #f)   ; index -> proof name
(define *cite--parts*      #f)   ; index -> (HEADS . CITED)
(define *cite--index-of*   #f)   ; proof name -> index
(define *cite--head-post*  #f)   ; head -> indices of the proofs whose statement mentions it
(define *cite--thm-post*   #f)   ; thm  -> indices of the proofs citing it
(define *cite--nwith-script* #f) ; of the proofs counted, those with a script
(define *cite--gen*        #f)   ; the library generation the tables were built at
(define *cite--memo*       #f)   ; (kind a . b) -> intersection size, for this build

;;; name -> #(statement ledger-citations script parts): a proof's parts are
;;; computed again only when one of the three objects it came from is replaced.
(define *cite--parts-cache* #f)

;;; TOPIC HOLD-OUT.  Leave-one-out removes one PROOF, which is enough to stop
;;; the index reading its own notes back, and NOT enough to answer the sharper
;;; objection: `border-is-diagonal' still has its sibling `border-*' proofs in
;;; the table, so the index may be memorising a neighbourhood rather than
;;; generalising.  The test that settles it is holding out a whole FAMILY --
;;; rebuild the index with every `cc-*' proof removed, then measure on those
;;; proofs.  A gain that survives that is a gain on unseen subject matter,
;;; which is the only kind that would help on a proof in a new area.
;;;
;;; A predicate, not a list, so the caller says what a family is.  #f counts
;;; everything, which is the normal case.  The filter is part of the generation
;;; `cite--ready!' compares, so setting it rebuilds the tables at the next use.
(define *cite-script-filter* #f)

;;; The parts (HEADS . CITED) of proof NAME from its statement STMT, its ledger
;;; citations CITES and its script SCRIPT, or #f without a statement.  CITED is
;;; distinct and leaves out NAME itself, as the ledger does: a proof citing
;;; `nn-in-rr' nine times is one piece of evidence that the lemma belongs to
;;; this vocabulary, not nine.
(define (cite--compute-parts name stmt cites script)
  (and (pair? stmt)
       (let loop ((cs (append (if (list? cites) cites '())
                              (filter-map cite--step-citation (if (list? script) script '()))))
                  (acc '()))
         (cond ((null? cs) (cons (what-now--heads-of stmt) (reverse acc)))
               ((or (not (symbol? (car cs))) (eq? (car cs) name) (memq (car cs) acc))
                (loop (cdr cs) acc))
               (else (loop (cdr cs) (cons (car cs) acc)))))))

(define (cite--parts-of name)
  (if (not *cite--parts-cache*) (set! *cite--parts-cache* (make-strong-eqv-hash-table)))
  (let ((stmt   (hash-table-ref/default *theorem-table* name #f))
        (cites  (hash-table-ref/default *proof-all-citations* name #f))
        (script (hash-table-ref/default *proof-script-table* name #f))
        (c      (hash-table-ref/default *cite--parts-cache* name #f)))
    (if (and c (eq? (vector-ref c 0) stmt) (eq? (vector-ref c 1) cites) (eq? (vector-ref c 2) script))
        (vector-ref c 3)
        (let ((p (cite--compute-parts name stmt cites script)))
          (hash-table-set! *cite--parts-cache* name (vector stmt cites script p))
          p))))

;;; Every name with a proof: the ledger's, then those with a script and no
;;; ledger entry.
(define (cite--proof-names)
  (append (hash-table-keys *proof-all-citations*)
          (filter (lambda (n) (not (hash-table-ref/default *proof-all-citations* n #f)))
                  (hash-table-keys *proof-script-table*))))

;;; What the tables are built from, each read in constant time.  A second
;;; proof of a name changes no count; every interactive `qed' replaces the head
;;; of *session-log*.
(define (cite--generation)
  (vector *proof-all-citations* (hash-table-size *proof-all-citations*)
          *proof-script-table* (hash-table-size *proof-script-table*)
          *theorem-table* (hash-table-size *theorem-table*)
          *session-log* *cite-script-filter*))

(define (cite--build!)
  (let ((gen    (cite--generation))
        (hpost  (make-strong-eqv-hash-table))
        (tpost  (make-strong-eqv-hash-table))
        (index  (make-strong-eqv-hash-table))
        (proofs '())
        (parts  '())
        (n 0)
        (nscript 0))
    (for-each
     (lambda (name)
       (if (and (not (hash-table-ref/default index name #f))
                (or (not *cite-script-filter*) (*cite-script-filter* name)))
           (let ((p (vnb-guard (lambda () (cite--parts-of name)))))
             (if (pair? p)
                 (begin
                   (hash-table-set! index name n)
                   (for-each (lambda (h) (hash-table-set! hpost h (cons n (hash-table-ref/default hpost h '()))))
                             (car p))
                   (for-each (lambda (c) (hash-table-set! tpost c (cons n (hash-table-ref/default tpost c '()))))
                             (cdr p))
                   (if (pair? (hash-table-ref/default *proof-script-table* name '()))
                       (set! nscript (+ nscript 1)))
                   (set! proofs (cons name proofs))
                   (set! parts (cons p parts))
                   (set! n (+ n 1)))))))
     (cite--proof-names))
    ;; the postings were built in decreasing index order
    (for-each (lambda (tbl)
                (for-each (lambda (k) (hash-table-set! tbl k (list->vector (reverse (hash-table-ref/default tbl k '())))))
                          (hash-table-keys tbl)))
              (list hpost tpost))
    (set! *cite--proofs* (list->vector (reverse proofs)))
    (set! *cite--parts* (list->vector (reverse parts)))
    (set! *cite--index-of* index)
    (set! *cite--head-post* hpost)
    (set! *cite--thm-post* tpost)
    (set! *cite--nwith-script* nscript)
    (set! *cite--memo* (make-equal-hash-table))
    (set! *cite--gen* gen)
    (set! *cite--nscripts* n)
    n))

;;; Built on first use, and built again when the library has changed since
;;; (2026-12-21): it used to be built once per session, so a proof finished in
;;; the session never reached it.
(define (cite--ready!)
  (if (not (and *cite--nscripts* (what-now--generation=? *cite--gen* (cite--generation))))
      (cite--build!))
  *cite--nscripts*)

;;; ---- postings ----------------------------------------------------------

(define (cite--posting tbl key)
  (hash-table-ref/default tbl key '#()))

(define (cite--vector-has? v i)
  (let loop ((lo 0) (hi (- (vector-length v) 1)))
    (and (<= lo hi)
         (let* ((mid (quotient (+ lo hi) 2)) (x (vector-ref v mid)))
           (cond ((= x i) #t)
                 ((< x i) (loop (+ mid 1) hi))
                 (else (loop lo (- mid 1))))))))

;;; |A n B| for two postings: each element of the shorter looked up in the longer.
(define (cite--meet a b)
  (let* ((s (if (<= (vector-length a) (vector-length b)) a b))
         (l (if (eq? s a) b a)))
    (let loop ((i 0) (k 0))
      (if (= i (vector-length s))
          k
          (loop (+ i 1) (if (cite--vector-has? l (vector-ref s i)) (+ k 1) k))))))

(define (cite--meet-memo kind tbl1 x tbl2 y)
  (let ((key (cons kind (cons x y))))
    (or (hash-table-ref/default *cite--memo* key #f)
        (let ((v (cite--meet (cite--posting tbl1 x) (cite--posting tbl2 y))))
          (hash-table-set! *cite--memo* key v)
          v))))

;;; ---- leave-one-out ---------------------------------------------------
;;;
;;; THE CONTAMINATION, and the reason this section exists.  The index is built
;;; from the library's own proofs, and the harvester measures the panel against
;;; the scripts among them.  Scoring a citation in `matmul-assoc' with an index
;;; that counted `matmul-assoc' citing it is not a measurement -- it is the
;;; index reading its own notes back, and it would report an improvement
;;; whatever the ranking did.
;;;
;;; So a caller may name ONE proof to leave out, and every count below is
;;; adjusted as if that proof had never been read.  The adjustment is exact,
;;; not approximate, because every count is an INDICATOR over proofs: leaving
;;; out proof S subtracts 1 from `n', from each head in S's statement, from
;;; each name S cites, and from each pair and co-pair S contributed.  A name
;;; the index did not count (no proof, or held out by the filter) adjusts
;;; nothing.
;;;
;;; It costs nothing in normal use: `*cite-exclude-script*' is #f in a live
;;; proof, and every adjustment is then skipped.
(define *cite-exclude-script* #f)

;;; (HEADS . CITED) for the counted proof NAME, or #f.  Same extraction as the build.
(define (cite--script-parts name)
  (cite--ready!)
  (let ((i (hash-table-ref/default *cite--index-of* name #f)))
    (and i (vector-ref *cite--parts* i))))

;;; The excluded proof's parts, or #f.
(define (cite--excluded)
  (and *cite-exclude-script* (cite--script-parts *cite-exclude-script*)))

(define (cite--n)
  (- *cite--nscripts* (if (cite--excluded) 1 0)))

(define (cite--nhead h)
  (let ((x (cite--excluded)))
    (- (vector-length (cite--posting *cite--head-post* h))
       (if (and x (memq h (car x))) 1 0))))

(define (cite--nthm t)
  (let ((x (cite--excluded)))
    (- (vector-length (cite--posting *cite--thm-post* t))
       (if (and x (memq t (cdr x))) 1 0))))

(define (cite--npair h t)
  (let ((x (cite--excluded)))
    (- (cite--meet-memo 'pair *cite--head-post* h *cite--thm-post* t)
       (if (and x (memq h (car x)) (memq t (cdr x))) 1 0))))

(define (cite--nco u t)
  (let ((x (cite--excluded)))
    (- (if (eq? u t) 0 (cite--meet-memo 'co *cite--thm-post* u *cite--thm-post* t))
       (if (and x (not (eq? u t)) (memq u (cdr x)) (memq t (cdr x))) 1 0))))

;;; Recompute from scratch, the proofs' parts included.  `cite--ready!' builds
;;; again by itself when the library changed; this is for a caller that changed
;;; something the generation does not see.
(define (cite-index-reset!)
  (set! *cite--nscripts* #f)
  (set! *cite--proofs* #f)
  (set! *cite--parts* #f)
  (set! *cite--index-of* #f)
  (set! *cite--head-post* #f)
  (set! *cite--thm-post* #f)
  (set! *cite--nwith-script* #f)
  (set! *cite--gen* #f)
  (set! *cite--memo* #f)
  (set! *cite--parts-cache* #f))

;;; ---- the ratio -------------------------------------------------------
;;;
;;; LIFT, not probability.  P(T | h) alone ranks the theorems everybody cites --
;;; `nn-in-rr' is cited in proofs about everything, so it wins every head.  The
;;; quantity that says "T BELONGS to the vocabulary of h" is
;;;
;;;     lift(h,T) = P(T cited | h in statement) / P(T cited)
;;;
;;; -- how much more often than usual.  1 is neutral, and a lemma nobody has
;;; cited yet has no evidence either way, which is 1 as well.  This is the
;;; standard pointwise ratio; nothing is estimated or fitted.

;;; Below this many co-occurrences the ratio is one proof's accident.  Two is
;;; the smallest number that can be a pattern; it is a floor, not a tuned knob.
(define *cite-support-floor* 2)

(define (cite-lift head thm)
  (cite--ready!)
  (let ((nh (cite--nhead head))
        (nt (cite--nthm thm)))
    (if (or (= nh 0) (< nt *cite-support-floor*))
        1
        (let ((np (cite--npair head thm)))
          (if (< np *cite-support-floor*)
              1
              (exact->inexact (/ (* np (cite--n)) (* nh nt))))))))

;;; The evidence for THM against a set of sequent HEADS, best head first:
;;; ((head lift co-occurrences head-proofs) ...).  Data, not print -- the panel
;;; renders it and `cite-why' is only its display form.
(define (cite-evidence thm heads)
  (cite--ready!)
  (sort
   (filter (lambda (e) (> (cadr e) 1))
           (map (lambda (h)
                  (list h (cite-lift h thm)
                        (cite--npair h thm)
                        (cite--nhead h)))
                heads))
   (lambda (a b) (> (cadr a) (cadr b)))))

;;; The single score the ranking lanes use: the BEST lift over the sequent's
;;; heads, 1 when no head has evidence.  Max rather than sum or mean, because a
;;; lemma characteristic of ONE head in the sequent is exactly the lemma the
;;; sequent's subject matter calls for; averaging it against the sequent's other
;;; heads dilutes precisely the signal we came for.
(define (cite-score thm heads)
  (cite--ready!)
  (let loop ((hs heads) (best 1))
    (if (null? hs)
        best
        (let ((l (cite-lift (car hs) thm)))
          (loop (cdr hs) (if (> l best) l best))))))

;;; How many proofs cite THM at all.  A lane wanting "has anyone ever used
;;; this" asks here rather than guessing from the name.
(define (cite-uses thm)
  (cite--ready!)
  (cite--nthm thm))

;;; ---- co-citation -----------------------------------------------------
;;;
;;; THE SECOND SIGNAL, and the one the panel can use DURING a proof.  The
;;; statement-head table above answers "what do proofs about `dist' cite", and
;;; it is thin wherever the head is rare.  Co-citation answers a different
;;; question with a much denser table:
;;;
;;;     of the proofs that cited `ball-membership', how many went on to cite
;;;     `metric-triangle' -- against how often anything cites it at all?
;;;
;;; and the panel knows the left-hand side at any moment, because the steps
;;; taken so far are in `*proof-script*' (interactive.scm).  It needs no replay,
;;; no sequent, and no head extraction: it is a fact about which lemmas travel
;;; together, which is exactly what a reader wants named after their first
;;; citation lands.
;;;
;;; NOT SYMMETRIC.  P(T | U) and P(U | T) have different denominators: a lemma
;;; cited in three proofs and a lemma cited in forty co-occur in three, which is
;;; everything the first one does and nothing much about the second.

(define (cite-co-lift u thm)
  (cite--ready!)
  (let ((nu (cite--nthm u))
        (nt (cite--nthm thm)))
    (if (or (< nu *cite-support-floor*) (< nt *cite-support-floor*))
        1
        (let ((nc (cite--nco u thm)))
          (if (< nc *cite-support-floor*)
              1
              (exact->inexact (/ (* nc (cite--n)) (* nu nt))))))))

;;; Best co-lift of THM over the names CITED so far, 1 when there is no
;;; evidence.  Max for the same reason `cite-score' takes a max: one lemma that
;;; strongly predicts THM is the whole signal, and averaging it against the
;;; other citations in the proof dilutes it away.
(define (cite-co-score thm cited)
  (cite--ready!)
  (let loop ((us cited) (best 1))
    (if (null? us)
        best
        (let ((l (cite-co-lift (car us) thm)))
          (loop (cdr us) (if (> l best) l best))))))

;;; The names cited so far in the LIVE proof, most recent first, deduplicated,
;;; resolved as the index resolves them.  `*proof-script*' is the running
;;; command list `qed' eventually files.
(define (cite-cited-so-far)
  (let loop ((s (if (list? *proof-script*) *proof-script* '())) (acc '()))
    (cond ((null? s) (reverse acc))
          ((let ((c (cite--step-citation (car s)))) (and c (not (memq c acc)) c))
           => (lambda (c) (loop (cdr s) (cons c acc))))
          (else (loop (cdr s) acc)))))

;;; (thm . count) over the proofs in POSTING, each proof's citations counted
;;; once, SKIP left out.  The candidates of `cite-next' and `cite-for'.
(define (cite--cited-over posting skip)
  (let ((tbl (make-strong-eqv-hash-table)))
    (vector-for-each
     (lambda (i)
       (for-each (lambda (t) (if (not (eq? t skip))
                                 (hash-table-set! tbl t (+ 1 (hash-table-ref/default tbl t 0)))))
                 (cdr (vector-ref *cite--parts* i))))
     posting)
    tbl))

;;; The counts COUNTS made over the posting of X are the intersection sizes the
;;; ratios need: file them in the memo, so the ranking below intersects nothing.
(define (cite--seed-memo! kind x counts)
  (hash-table-walk counts (lambda (t v) (hash-table-set! *cite--memo* (cons kind (cons x t)) v)))
  counts)

;;; What proofs citing U go on to cite, best lift first.  Returns the ranked
;;; alist (also printed).
(define (cite-next u #!optional n)
  (cite--ready!)
  (let* ((k (if (default-object? n) 12 n))
         (counts (cite--seed-memo! 'co u (cite--cited-over (cite--posting *cite--thm-post* u) u)))
         (cands (filter (lambda (t) (>= (cite--nco u t) *cite-support-floor*))
                        (hash-table-keys counts)))
         (ranked (sort (map (lambda (t) (cons t (cite-co-lift u t))) cands)
                       (lambda (a b) (> (cdr a) (cdr b))))))
    (display ";; after ") (display u)
    (display " -- cited in ") (display (cite-uses u))
    (display " of ") (display *cite--nscripts*) (display " proofs")
    (newline)
    (for-each (lambda (p)
                (display ";;   lift ") (display (/ (round (* 10 (cdr p))) 10.))
                (display "  ") (display (car p))
                (display "  (") (display (cite--nco u (car p)))
                (display " proofs together, ") (display (cite-uses (car p)))
                (display " overall)")
                (newline))
              (list-head ranked (min k (length ranked))))
    ranked))

;;; ---- reports ---------------------------------------------------------

(define (cite--pct n d) (if (= d 0) 0 (round (/ (* 100 n) d))))

;;; The heads of the statements of the proofs citing THM.
(define (cite--thm-heads thm)
  (let ((acc '()))
    (vector-for-each
     (lambda (i) (for-each (lambda (h) (if (not (memq h acc)) (set! acc (cons h acc))))
                           (car (vector-ref *cite--parts* i))))
     (cite--posting *cite--thm-post* thm))
    acc))

;;; What vocabulary is THM at home in?  Returns the evidence list (also printed).
(define (cite-why thm)
  (cite--ready!)
  (let* ((heads (cite--thm-heads thm))
         (ev    (cite-evidence thm heads)))
    (display ";; ") (display thm)
    (display " -- cited in ") (display (cite-uses thm))
    (display " of ") (display *cite--nscripts*) (display " proofs")
    (newline)
    (if (null? ev)
        (begin (display ";;   no head reaches the support floor of ")
               (display *cite-support-floor*)
               (display " -- no measured vocabulary") (newline))
        (for-each
         (lambda (e)
           (display ";;   ") (display (car e))
           (display "  lift ") (display (/ (round (* 10 (cadr e))) 10.))
           (display "  (") (display (caddr e))
           (display " of ") (display (cadddr e))
           (display " proofs mentioning it, vs ")
           (display (cite--pct (cite-uses thm) *cite--nscripts*))
           (display "% overall)")
           (newline))
         (list-head ev (min 6 (length ev)))))
    ev))

;;; The theorems most characteristic of HEAD, best lift first.  This is the
;;; answer to "what do proofs about `dist' actually cite", which nothing in the
;;; tree could say before.
(define (cite-for head #!optional n)
  (cite--ready!)
  (let* ((k     (if (default-object? n) 12 n))
         (counts (cite--seed-memo! 'pair head (cite--cited-over (cite--posting *cite--head-post* head) #f)))
         (cands (filter (lambda (t) (>= (cite--npair head t) *cite-support-floor*))
                        (hash-table-keys counts)))
         (ranked (sort (map (lambda (t) (cons t (cite-lift head t))) cands)
                       (lambda (a b) (> (cdr a) (cdr b))))))
    (display ";; ") (display head)
    (display " -- in ") (display (cite--nhead head))
    (display " of ") (display *cite--nscripts*) (display " proof statements")
    (newline)
    (for-each (lambda (p)
                (display ";;   lift ") (display (/ (round (* 10 (cdr p))) 10.))
                (display "  ") (display (car p))
                (display "  (") (display (cite--npair head (car p)))
                (display " proofs)")
                (newline))
              (list-head ranked (min k (length ranked))))
    ranked))

;;; The shape of the table itself -- run this before believing anything above.
;;; The pair counts are computed here, by one pass per head and per cited name.
(define (cite-index-report)
  (cite--ready!)
  (let ((npairs 0) (nfloor 0) (nco 0))
    (for-each (lambda (h)
                (let ((c (cite--cited-over (cite--posting *cite--head-post* h) #f)))
                  (set! npairs (+ npairs (hash-table-size c)))
                  (hash-table-walk c (lambda (t v) (if (>= v *cite-support-floor*) (set! nfloor (+ nfloor 1)))))))
              (hash-table-keys *cite--head-post*))
    (for-each (lambda (u)
                (set! nco (+ nco (hash-table-size (cite--cited-over (cite--posting *cite--thm-post* u) u)))))
              (hash-table-keys *cite--thm-post*))
    (let ((top (list-head (sort (map (lambda (t) (cons t (vector-length (cite--posting *cite--thm-post* t))))
                                     (hash-table-keys *cite--thm-post*))
                                (lambda (a b) (> (cdr a) (cdr b))))
                          (min 8 (hash-table-size *cite--thm-post*)))))
      (display ";; ==== CITATION INDEX ====") (newline)
      (display ";; proofs counted           : ") (display *cite--nscripts*) (newline)
      (display ";;   of them with a script  : ") (display *cite--nwith-script*) (newline)
      (display ";; distinct heads           : ") (display (hash-table-size *cite--head-post*)) (newline)
      (display ";; distinct cited theorems  : ") (display (hash-table-size *cite--thm-post*)) (newline)
      (display ";; co-citation pairs        : ") (display nco) (newline)
      (display ";; (head, theorem) pairs    : ") (display npairs) (newline)
      (display ";; pairs at/above the floor : ") (display nfloor) (newline)
      (display ";; most-cited theorems      : ") (display top) (newline)
      (list (cons 'scripts *cite--nscripts*)
            (cons 'with-script *cite--nwith-script*)
            (cons 'heads (hash-table-size *cite--head-post*))
            (cons 'theorems (hash-table-size *cite--thm-post*))
            (cons 'pairs npairs)))))
