;;; proof-reader.scm -- the HUMAN-READABLE proof sketch ("reader mode"), the
;;; companion of proof-tex.scm (which dumps every tactic as a numbered sequent).
;;;
;;; It collapses the mechanical bookkeeping -- runs of `di' / `ai' (the
;;; decompose-goal / unpack-hypothesis kernel rules) -- into a single
;;; "Assume ...; Show ..." opening, and renders only the CONTENT-bearing steps
;;; (ew witnesses, mac unfolds, fact / lemma citations, oracle / assumption
;;; closes) as bullets.  Each bullet carries the ORIGINAL step-number range in
;;; its margin, so the sketch stays auditable against the full machine proof.
;;;
;;; FAITHFUL, not fluent.  It cites lemma NAMES and shows the actual witness
;;; term / unfolded goal / instantiated hypothesis the machine produced; it does
;;; NOT paraphrase what a lemma "means" (that would need per-lemma NL templates,
;;; a later layer).  What you read is exactly what the checker did, minus the
;;; di/ai noise.
;;;
;;; Entry points mirror proof-tex:
;;;   (proof-reader name)            -> the LaTeX document as a string
;;;   (write-proof-reader name path) -> writes path, returns path
;;;   (view-proof-reader-pdf name)   -> write + pdflatex + open (best-effort)
;;;
;;; Loaded after proof-tex.scm (reuses its preamble, expr->tex sequent/align
;;; helpers, replay machinery, *proof-live-trace*, *session-log*).

;;; --- capture: per-step records that KEEP the raw entry -----------------
;;; proof-tex--steps stores a truncated LABEL string ("(ew ...)"); the reader
;;; needs the raw (tactic . args) so it can show the actual witness term.  A
;;; record is (entry goal asms new-ids); the first record's entry is (sp).
(define (proof-reader--records name)
  (or (proof-reader--records-from-live name)
      (proof-reader--records-by-replay name)))

(define (proof-reader--records-from-live name)
  (let ((trace (hash-table-ref/default *proof-live-trace* name #f)))
    (and (pair? trace)
         (let ((prev '()) (out '()))
           (for-each
            (lambda (rec)
              (let* ((entry (car rec)) (g (cadr rec)) (a (caddr rec)) (open (list-ref rec 4))
                     (added (sort (filter (lambda (k)(not (memv k prev))) open) <)))
                (set! prev open)
                (set! out (cons (list entry g a added open) out))))
            trace)
           (reverse out)))))

(define (proof-reader--records-by-replay name)
  (let ((rec (proof-tex--record name)))
    (if (not rec)
        (error "proof-reader: no proof named this in *session-log* (proofs run this session)" name)
        (let ((goal (cadr rec)) (script (caddr rec)) (acc '()) (prev '()))
          (define (new-ids)
            (let ((now (proof-tex--open-ids)))
              (let ((added (filter (lambda (k)(not (memv k prev))) now)))
                (set! prev now) (sort added <))))
          (quietly
           (lambda ()
             (fluid-let ((*fresh-counter*
                          (hash-table-ref/default *proof-start-counter* name *fresh-counter*)))
               (sp (make-wff goal))
               (set! acc (list (list (list 'sp) (proof-tex--focus-goal)
                                     (proof-tex--focus-asms) (new-ids) (proof-tex--open-ids))))
               (fluid-let ((*replaying?* #t))
                 (for-each
                  (lambda (entry)
                    (apply-recorded-cmd! (car entry) (cdr entry))
                    (let ((added (new-ids)))
                      (set! acc (cons (list entry (proof-tex--focus-goal)
                                            (proof-tex--focus-asms) added (proof-tex--open-ids)) acc))))
                  script)))))
          (reverse acc)))))

;;; --- classification ----------------------------------------------------
;; `wk' / `keep' only shrink the context: bookkeeping, folded like di / ai
;; into the step they prepare (a run of them never gets a bullet of its own).
(define *proof-reader-structural* '(di ai wk keep))         ; folded into prose
(define *proof-reader-closer*     '(ass rfl qrfl crs rs simp ineq sos arith))
;; fact-family tactics that merely DISCHARGE side-conditions (introduce a
;; hypothesis).  When everything such a step introduces is a typing/membership
;; predicate, it is BOOKKEEPING -- the in-carrier plumbing an oracle needs, not
;; something a human reader wants a bullet for.  A run of them collapses to one line.
(define *proof-reader-fact-tacs* '(fact ta inst inst+ pi-detach! detach))
(define (proof-reader--tac r) (car (car r)))
(define (proof-reader--structural? r) (memq (proof-reader--tac r) *proof-reader-structural*))
(define (proof-reader--closer? r)     (memq (proof-reader--tac r) *proof-reader-closer*))
(define (proof-reader--content? r)
  (and (not (eq? (proof-reader--tac r) 'sp)) (not (proof-reader--structural? r))))
;; a wff is TYPING if it is (or curries/quantifies down to) a membership `IN'.
(define (proof-reader--typing-wff? w)
  (and (pair? w)
       (case (car w)
         ((IN) #t)
         ((FORALL FORSOME) (proof-reader--typing-wff? (caddr w)))
         ((IMPLIES) (proof-reader--typing-wff? (caddr w)))
         (else #f))))
;; a wff is TRIVIAL (the user, 2026-10-04: "Clearly 0 in NN, is-ring(r), one(r) in
;; carr(r)"; "trivial structure specializations can be omitted") when it is a
;; typing, or a STRUCTURE PREDICATE applied to terms -- is-ring(r) from
;; commutative-ring-is-ring -- with no connective in it.  A run of steps that
;; establish only trivial facts collapses to one "Clearly ..." line.
(define (proof-reader--structure-atom? w)
  ;; READER-SURVEY class A: a STRUCTURE predicate is looked up in the structure
  ;; registry, not guessed from the "is-" prefix -- is-closed, is-countable,
  ;; is-souslin, is-diff-on are properties a lemma proves, and "Clearly" hid them
  (and (pair? w) (symbol? (car w))
       (let ((n (symbol->string (car w))))
         (and (> (string-length n) 3) (string-ci=? (substring n 0 3) "is-")
              (let ((base (string->symbol (substring n 3 (string-length n)))))
                (or (lookup-structure base) (lookup-definitional-structure base)))))
       (not (find-first (lambda (x) (and (pair? x) (memq (car x) '(AND OR NOT IMPLIES IFF FORALL FORSOME))))
                      (cdr w)))))
;; an ordering between ground numerals and arithmetic on them: 0 < 1, 2 <= 3
(define (proof-reader--ground-arith? e)
  (cond ((number? e) #t)
        ((pair? e) (and (memq (car e) '(+ - * /)) (proof-reader--all? proof-reader--ground-arith? (cdr e))))
        (else #f)))
(define (proof-reader--trivial-wff? w)
  ;; READER-SURVEY class A: trivial = a typing (possibly under a quantifier or an
  ;; implication down to a typing), a structure predicate, or a ground ordering.  An
  ;; inequality between terms, a property predicate or a quantified lemma instance is
  ;; a CITATION row, named ("By Proposition k (name), ..."), never "Clearly".
  (and (pair? w)
       (case (car w)
         ((IN) #t)
         ((FORALL FORSOME IMPLIES) (proof-reader--typing-wff? w))
         ((< <=) (proof-reader--all? proof-reader--ground-arith? (cdr w)))
         (else (proof-reader--structure-atom? w)))))

;;; --- grouping ----------------------------------------------------------
;; Attach a 0-based step index to each record: (idx entry goal asms new-ids).
(define (proof-reader--index records)
  (let loop ((rs records) (i 0) (out '()))
    (if (null? rs) (reverse out)
        (loop (cdr rs) (+ i 1) (cons (cons i (car rs)) out)))))
(define (ir-idx r)(car r))
(define (ir-rec r)(cdr r))

;;; --- footprint collapse: recognise a composite tactic's PRIMITIVE trace and
;;; fold it back to its intent.  The excluded-middle helper (cc-em / bm-em /
;;; cc-cases) always emits the SAME deterministic 13-step block; it introduces
;;; NO new inference rule (every step is a kernel cut/pbc/oi/ai/ass), it is pure
;;; case analysis on a formula P.  We match that block and replace it with a
;;; single synthetic record (CASE-SPLIT P hi) so the sketch reads "split on P"
;;; instead of a cut/pbc/oi soup.  The margin still spans the original step range.
(define (proof-reader--orneg f)          ; (or P (not P)) -> P, else #f
  (and (pair? f) (= (length f) 3) (memq (car f) '(or OR))
       (let ((a (cadr f)) (b (caddr f)))
         (and (pair? b) (memq (car b) '(not NOT)) (equal? (cadr b) a) a))))
(define (proof-reader--em-match irecs)   ; irecs from a candidate anchor -> P or #f
  (and (>= (length irecs) 13)
       (let ((es (map (lambda (ir) (car (ir-rec ir))) (list-head irecs 13))))
         (let* ((e0 (car es))
                (orn (and (pair? e0) (eq? (car e0) 'cut) (cadr e0)))
                (P   (and orn (proof-reader--orneg orn))))
           (and P
                (let ((notP (caddr orn)))            ; (not P), with the recorded `not'
                  ;; READER-SURVEY class D: `use-em' (driver-kit, use-cases + em-prove!)
                  ;; records the SPLIT (ai orn) right after the cut, before the
                  ;; obligation's pbc; cc-em records it last.  Same 13 steps otherwise.
                  (if (equal? (list-ref es 1) (list 'ai orn))
                      (and (equal? (list-ref es 2)  '(pbc))
                           (equal? (list-ref es 3)  (list 'cut notP))
                           (equal? (list-ref es 4)  '(di))
                           (equal? (list-ref es 5)  (list 'cut orn))
                           (equal? (list-ref es 6)  '(oi-l))
                           (equal? (list-ref es 7)  '(ass))
                           (equal? (list-ref es 8)  (list 'ai (list (car notP) orn)))
                           (equal? (list-ref es 9)  (list 'cut orn))
                           (equal? (list-ref es 10) '(oi-r))
                           (equal? (list-ref es 11) '(ass))
                           (equal? (list-ref es 12) (list 'ai (list (car notP) orn)))
                           P)
                  (and (equal? (list-ref es 1)  '(pbc))
                       (equal? (list-ref es 2)  (list 'cut notP))
                       (equal? (list-ref es 3)  '(di))
                       (equal? (list-ref es 4)  (list 'cut orn))
                       (equal? (list-ref es 5)  '(oi-l))
                       (equal? (list-ref es 6)  '(ass))
                       (equal? (list-ref es 7)  (list 'ai (list (car notP) orn)))
                       (equal? (list-ref es 8)  (list 'cut orn))
                       (equal? (list-ref es 9)  '(oi-r))
                       (equal? (list-ref es 10) '(ass))
                       (equal? (list-ref es 11) (list 'ai (list (car notP) orn)))
                       (equal? (list-ref es 12) (list 'ai orn))
                       P))))))))
(define (proof-reader--collapse-em irecs)
  (let loop ((rs irecs) (out '()))
    (if (null? rs) (reverse out)
        (let ((P (proof-reader--em-match rs)))
          (if P
              (let* ((blk (list-head rs 13))
                     (fst (car blk)) (lst (list-ref blk 12)) (rec (ir-rec lst))
                     (nids (apply append (map (lambda (ir) (list-ref (ir-rec ir) 3)) blk)))
                     (syn (list (list 'CASE-SPLIT P (ir-idx lst)) (cadr rec) (caddr rec) nids
                                (if (> (length rec) 4) (list-ref rec 4) '()))))
                (loop (list-tail rs 13) (cons (cons (ir-idx fst) syn) out)))
              (loop (cdr rs) (cons (car rs) out)))))))

;;; --- elimination of a disjunction: one block per case (READER-CASES, 2026-12-09) ---
;;; `ai' on a hypothesis P or Q opens two leaves, one per disjunct (`use-cases',
;;; `dk-split!' on an OR, `dk-use-cases-open!', a bare `ai').  The rows of both
;;; branches used to run together and only the first case was named.  A split is
;;; found from the open sets the records carry: a node stays open until its whole
;;; subtree is closed, so a case ENDS at the step after which the number of the
;;; split's leaves still open drops.  `use-cases' flattens P or (Q or R) by an `ai' on
;;; the inner disjunction right after the outer one; that chain is one split with
;;; three cases.  A split is printed as cases only when every case ends this way, one
;;; after the other, and the ids opened inside a case are closed when it ends;
;;; otherwise the rows print as before.  Each case's disjunct is read off the context
;;; of the records inside it.
;;; A split: (first-idx last-idx F cases), a case (disjunct s e): the case's steps are
;;; s+1 .. e.  The split's records collapse to one synthetic record (OR-CASES F last-idx).
(define (proof-reader--or-form? f)
  (and (pair? f) (memq (car f) '(or OR)) (= (length f) 3)))
(define (proof-reader--rec-open r) (if (> (length r) 4) (list-ref r 4) '()))
(define (proof-reader--ai-or r)          ; (ai F), F a disjunction, two leaves opened -> F
  (let ((e (car r)))
    (and (pair? e) (eq? (car e) 'ai) (pair? (cdr e))
         (proof-reader--or-form? (cadr e))
         (= (length (list-ref r 3)) 2)
         (cadr e))))
(define (proof-reader--or-split irecs)
  (let ((F (proof-reader--ai-or (ir-rec (car irecs)))))
    (and F
         (let flat ((rest (cdr irecs)) (ds (list (cadr F) (caddr F)))
                    (C (list-ref (ir-rec (car irecs)) 3)) (h (car irecs)))
           (let ((G (and (pair? rest) (proof-reader--ai-or (ir-rec (car rest))))))
             (if (and G (member G ds))
                 (flat (cdr rest)
                       (apply append (map (lambda (d) (if (equal? d G) (list (cadr G) (caddr G)) (list d))) ds))
                       (append C (list-ref (ir-rec (car rest)) 3))
                       (car rest))
                 (let* ((count (lambda (r) (length (filter (lambda (k) (memv k C)) (proof-reader--rec-open r)))))
                        (ends (let scan ((rs rest) (prev (count (ir-rec h))) (later '()) (acc '()))
                                (if (null? rs) #f
                                    (let* ((r (ir-rec (car rs)))
                                           (later (append (list-ref r 3) later))
                                           (c (count r)))
                                      (cond ((>= c prev) (scan (cdr rs) prev later acc))
                                            ((proof-reader--any (lambda (k) (memv k later)) (proof-reader--rec-open r)) #f)
                                            ((= c 0) (reverse (cons (ir-idx (car rs)) acc)))
                                            (else (scan (cdr rs) c '() (cons (ir-idx (car rs)) acc)))))))))
                   (and ends (= (length ends) (length ds))
                        (let ((labels (proof-reader--case-labels irecs ds (ir-idx h) ends)))
                          (and labels
                               (list (ir-idx (car irecs)) (ir-idx h) F
                                     (map (lambda (d s e) (list d s e))
                                          labels (cons (ir-idx h) (except-last-pair ends)) ends))))))))))))
;; The disjunct of each case, read off the contexts of the records inside it: first
;; the cases whose inner records (s+1 .. e-1) favour one disjunct, then a one-step case
;; by the record before it, then what is left in order.  #f when two cases claim one.
(define (proof-reader--case-labels irecs ds h ends)
  (let* ((asms-at (lambda (i) (let ((ir (find-first (lambda (ir) (= (ir-idx ir) i)) irecs)))
                                (if ir (caddr (ir-rec ir)) '()))))
         (vote (lambda (lo hi)
                 (let ((scores (map (lambda (d)
                                      (let loop ((i lo) (n 0))
                                        (if (> i hi) n
                                            (let ((as (asms-at i)))
                                              (loop (+ i 1)
                                                    (if (and (member d as)
                                                             (not (proof-reader--any (lambda (o) (and (not (equal? o d)) (member o as))) ds)))
                                                        (+ n 1) n))))))
                                    ds)))
                   (let ((best (apply max 0 scores)))
                     (and (> best 0) (= 1 (length (filter (lambda (s) (= s best)) scores)))
                          (list-ref ds (- (length ds) (length (member best scores)))))))))
         (starts (cons h (except-last-pair ends)))
         (inner (map (lambda (s e) (vote (+ s 1) (- e 1))) starts ends))
         (taken (filter (lambda (x) x) inner)))
    (and (= (length taken) (length (proof-reader--uniq taken)))
         (let loop ((ins inner) (ss starts) (free (filter (lambda (d) (not (member d taken))) ds)) (acc '()))
           (cond ((null? ins) (reverse acc))
                 ((car ins) (loop (cdr ins) (cdr ss) free (cons (car ins) acc)))
                 (else
                  (let* ((v (vote (car ss) (car ss)))
                         (d (if (and v (member v free)) v (car free))))
                    (loop (cdr ins) (cdr ss) (filter (lambda (x) (not (equal? x d))) free) (cons d acc)))))))))
(define (proof-reader--uniq l)
  (let loop ((l l) (acc '()))
    (cond ((null? l) (reverse acc))
          ((member (car l) acc) (loop (cdr l) acc))
          (else (loop (cdr l) (cons (car l) acc))))))
;; every split of the proof, in order; a split's chain records are not tried again
(define (proof-reader--or-splits irecs)
  (let loop ((rs irecs) (out '()))
    (if (null? rs) (reverse out)
        (let ((sp (proof-reader--or-split rs)))
          (if sp
              (loop (let skip ((rs (cdr rs))) (if (and (pair? rs) (<= (ir-idx (car rs)) (cadr sp))) (skip (cdr rs)) rs))
                    (cons sp out))
              (loop (cdr rs) out))))))
(define (proof-reader--collapse-or irecs splits)
  (if (null? splits) irecs
      (let loop ((rs irecs) (out '()))
        (if (null? rs) (reverse out)
            (let ((sp (find-first (lambda (sp) (= (car sp) (ir-idx (car rs)))) splits)))
              (if (not sp)
                  (loop (cdr rs) (cons (car rs) out))
                  (let* ((blk (filter (lambda (ir) (<= (car sp) (ir-idx ir) (cadr sp))) rs))
                         (rec (ir-rec (car (last-pair blk))))
                         (syn (list (list 'OR-CASES (caddr sp) (cadr sp)) (cadr rec) (caddr rec)
                                    (apply append (map (lambda (ir) (list-ref (ir-rec ir) 3)) blk))
                                    (proof-reader--rec-open rec))))
                    (loop (list-tail rs (length blk)) (cons (cons (car sp) syn) out)))))))))
;; the cases of SPLITS as (k disjunct s e n), k counted from 1, n the split's case count
;; the text of a row of structural steps only that closes a case: `ai' on NOT P
;; closes the branch when P is in context
(define (proof-reader--structural-close-text g)
  (let* ((e (car (ir-rec (car (last-pair g)))))
         (f (and (pair? e) (eq? (car e) 'ai) (pair? (cdr e)) (cadr e))))
    (if (and (pair? f) (memq (car f) '(not NOT)) (pair? (cdr f)))
        (string-append "This contradicts the hypothesis" (proof-reader--display f))
        "\\emph{Closes by unpacking a hypothesis.}")))
(define (proof-reader--case-list splits)
  (apply append
         (map (lambda (sp)
                (let ((n (length (cadddr sp))))
                  (let loop ((cs (cadddr sp)) (k 1) (acc '()))
                    (if (null? cs) (reverse acc)
                        (loop (cdr cs) (+ k 1) (cons (cons k (append (car cs) (list n))) acc))))))
              splits)))

(define (proof-reader--all? p lst)
  (or (null? lst) (and (p (car lst)) (proof-reader--all? p (cdr lst)))))

;; new-asms of each record = its asms minus the immediately-preceding record's
;; asms (assumptions accumulate, so this is what the step introduced).  Returns a
;; hash idx -> (wff ...).  Used to tell a typing/bookkeeping step from a real one.
(define (proof-reader--annotate irecs)
  (let ((ht (make-equal-hash-table)) (prev '()))
    (for-each
     (lambda (ir)
       (let ((asms (caddr (ir-rec ir))))
         (hash-table-set! ht (ir-idx ir)
                          (filter (lambda (a) (not (member a prev))) asms))
         (set! prev asms)))
     irecs)
    ht))

;; kind of a group's MAIN record, given the new-asms hash.
(define (proof-reader--kind main-ir ht)
  (let* ((r (ir-rec main-ir)) (tac (proof-reader--tac r)))
    (cond ((proof-reader--closer? r) 'closer)
          ((and (memq tac *proof-reader-fact-tacs*)
                (let ((na (hash-table-ref/default ht (ir-idx main-ir) '())))
                  (and (pair? na) (proof-reader--all? proof-reader--trivial-wff? na))))
           'typing)
          (else 'content))))

;; Split into (setup-irecs . body-groups).  setup = the opening run [sp di* ai*]
;; up to (not incl.) the first content step.  Each body group = a maximal
;; [structural* content] run (structural leads into the content step it sets up).
;; Then a group whose content is a pure CLOSER is merged into the preceding
;; group (so "by lemma L" and "which holds" become one bullet).
;; STOPS (optional): step indices at which a claim's proof ends; no merge joins the
;; row ending there to the next one, so a claim's block closes where its proof does.
(define (proof-reader--group irecs #!optional stops flush)
  ;; FLUSH (optional): step indices after which a row always ends, even on a
  ;; structural step (the end of a case of a disjunction elimination)
  (let* ((ht (proof-reader--annotate irecs))
         (stops (if (default-object? stops) '() stops))
         (flush (if (default-object? flush) '() flush))
         (stop-after? (lambda (g) (and (pair? g) (memv (ir-idx (car (last-pair g))) stops) #t)))
         (first-content
          (let loop ((rs irecs))
            (cond ((null? rs) #f)
                  ((proof-reader--content? (ir-rec (car rs))) (car rs))
                  (else (loop (cdr rs))))))
         (c0 (if first-content (ir-idx first-content) (length irecs)))
         (setup (filter (lambda (ir) (< (ir-idx ir) c0)) irecs))
         (body  (filter (lambda (ir) (>= (ir-idx ir) c0)) irecs)))
    ;; raw groups: accumulate structural, flush on each content record
    (let ((groups '()) (buf '()))
      (for-each
       (lambda (ir)
         (set! buf (cons ir buf))
         (when (or (proof-reader--content? (ir-rec ir)) (memv (ir-idx ir) flush))
           (set! groups (cons (reverse buf) groups))
           (set! buf '())))
       body)
      (when (pair? buf) (set! groups (cons (reverse buf) groups)))  ; trailing structural
      (define (grp-kind g)
        (let ((p (proof-reader--group-primary g)))
          (and p (proof-reader--kind p ht))))
      (let ((glist (reverse groups)))
        ;; merge a pure-closer group into its predecessor
        (let ((merged '()))
          (for-each
           (lambda (g)
             (let ((main (proof-reader--group-main g)))
               (if (and main (proof-reader--closer? main) (pair? merged) (not (stop-after? (car merged))))
                   (set-car! merged (append (car merged) g))   ; fold into previous
                   (set! merged (cons g merged)))))
           glist)
          ;; merge a RUN of typing/bookkeeping groups into one collapsed line
          (let ((tmerged '()))
            (for-each
             (lambda (g)
               (if (and (eq? (grp-kind g) 'typing) (pair? tmerged)
                        (eq? (grp-kind (car tmerged)) 'typing) (not (stop-after? (car tmerged))))
                   (set-car! tmerged (append (car tmerged) g))
                   (set! tmerged (cons g tmerged))))
             (reverse merged))
            ;; then merge a RUN of inst/inst+ content groups (the IH specialization:
            ;; peel r, x, y, ... off one hypothesis) into one collapsed line.
            (define (inst-grp? g)
              (let ((m (proof-reader--group-main g)))
                (and m (memq (proof-reader--tac m) '(inst inst+))
                     (not (eq? (grp-kind g) 'typing)))))
            (let ((imerged '()))
              (for-each
               (lambda (g)
                 (if (and (inst-grp? g) (pair? imerged) (inst-grp? (car imerged)) (not (stop-after? (car imerged))))
                     (set-car! imerged (append (car imerged) g))
                     (set! imerged (cons g imerged))))
               (reverse tmerged))
              (cons setup (reverse imerged)))))))))

;; the CONTENT record of a group = its last content record (there is exactly one
;; per raw group; after a closer-merge there may be two -- main + the closer).
(define (proof-reader--group-main g)
  (let loop ((rs (reverse g)))
    (cond ((null? rs) #f)
          ((proof-reader--content? (ir-rec (car rs))) (ir-rec (car rs)))
          (else (loop (cdr rs))))))

;; the PRIMARY content of a possibly-merged group (first content record) and the
;; trailing closer (if the group was merged with one).
(define (proof-reader--group-primary g)
  (let loop ((rs g))
    (cond ((null? rs) #f)
          ((proof-reader--content? (ir-rec (car rs))) (car rs))
          (else (loop (cdr rs))))))
(define (proof-reader--group-closer g primary)
  ;; a content record AFTER the primary that is a closer
  (let loop ((rs g) (seen-primary #f))
    (cond ((null? rs) #f)
          ((eq? (car rs) primary) (loop (cdr rs) #t))
          ((and seen-primary (proof-reader--content? (ir-rec (car rs)))
                (proof-reader--closer? (ir-rec (car rs)))) (ir-rec (car rs)))
          (else (loop (cdr rs) seen-primary)))))

;; Did a group's CLOSER close a SIDE goal?  A record's goal is the focus goal
;; AFTER its step, so the goal the closer closed is the one the step before it
;; recorded.  That goal is a side goal when a `cut' opened it (the cut's own
;; record carries it: focus moves to the side goal) or when it is a typing or
;; definedness obligation posted by a tactic (`t in C', `t = t'); the
;; proposition's own goal (the setup goal) is never one.  Until 2026-10-05 the
;; test was "the primary is a cut, or the group is a typing run"; once the
;; collapse of trivial runs counted ordering facts as trivial, the LAST group of
;; nn-lt-double (two order-transitivity citations, then `ass') became a typing
;; run and the theorem's closer read "(the claim holds by assumption)".
;; The goal a group's CLOSER closed: the focus goal recorded by the step before it
;; (the group's entry goal when the closer is its first record).
(define (proof-reader--closed-goal g closer pre-goal)
  (let loop ((rs g) (prev pre-goal))
    (cond ((null? rs) prev)
          ((eq? (ir-rec (car rs)) closer) prev)
          (else (loop (cdr rs) (cadr (ir-rec (car rs))))))))
;; What a closing remark is ABOUT (the user, 2026-10-15, on fom-baire-approx: "it holds
;; by assumption -- say what the `it' refers to", and no parentheses): a claim whose
;; formula is the closed goal is named; otherwise the closed goal is written out, after
;; the noun KIND ("The goal", "The side condition").
(define (proof-reader--closed-subject goal claims kind)
  (let ((c (find-first (lambda (c) (equal? (caddr c) goal)) claims)))
    (cond (c (proof-reader--claims-text (list c)))
          (goal (string-append kind (proof-reader--display goal)))
          (else kind))))

;; A goal closed by `ass' right after an unfold whose result is a CONJUNCTION is
;; not "by assumption" in any sense a reader can follow: the split that made it a
;; hypothesis is not shown.  The user, 2026-10-16, on fom-baire-approx: "Claim 1 holds
;; by assumption.  This proves Claim 1." -- "this doesn't make any sense".  When the
;; closed goal is a conjunct of a formula the row's main step introduced (NEWS), and
;; was not itself a hypothesis, the row says which conjunct it is.
(define (proof-reader--conjuncts w)
  (if (and (pair? w) (eq? (car w) 'AND))
      (append (proof-reader--conjuncts (cadr w)) (proof-reader--conjuncts (caddr w)))
      (list w)))
(define (proof-reader--conjunct-position goal news)
  (and goal (not (member goal news))
       (let loop ((fs news))
         (cond ((null? fs) #f)
               ((and (pair? (car fs)) (eq? (car (car fs)) 'AND)
                     (let find ((cs (proof-reader--conjuncts (car fs))) (k 1))
                       (cond ((null? cs) #f)
                             ((equal? (car cs) goal) k)
                             (else (find (cdr cs) (+ k 1)))))))
               (else (loop (cdr fs)))))))
(define (proof-reader--ordinal k)
  (if (<= 1 k 10)
      (list-ref '("first" "second" "third" "fourth" "fifth" "sixth" "seventh" "eighth" "ninth" "tenth") (- k 1))
      (string-append "number " (number->string k))))
;; The final consequent of an implication chain (curried, possibly under universals
;; already peeled by the citation) and the antecedent next to it.
(define (proof-reader--consequent-ante f goal)
  (let loop ((f f))
    (cond ((not (and (pair? f) (eq? (car f) 'IMPLIES))) #f)
          ((equal? (caddr f) goal) (cadr f))
          (else (loop (caddr f))))))
;; The closing sentence of a row whose closer is `ass' (the user, 2026-10-16: "make
;; that fix everywhere").  "X holds by assumption" said nothing a reader could check;
;; the sentence now says WHERE the closed formula is, in this order: a conjunct of
;; what the row's main step produced; the consequent of the implication it cited,
;; the antecedent being in hand; the trivial implication P => P a rewrite left; a
;; formula the row itself just displayed; a hypothesis of the proposition or of a
;; named step.  OWN is the claim the closed formula IS (#f if none): the sentence then
;; names it, so the caller does not say "This proves" of it again.  KIND is "goal" or
;; "side condition".
(define (proof-reader--ass-text kind closed own news main-goal claims . row)
  ;; ROW (optional): the step indices of the row and whether its gloss DISPLAYS the
  ;; formulas the main step introduced; "This is the goal." is said only then
  (let ((idxs (if (pair? row) (car row) '()))
        (shown? (and (pair? row) (pair? (cdr row)) (cadr row))))
  (proof-reader--ass-text-1 kind closed own news main-goal claims idxs shown?)))
(define (proof-reader--ass-text-1 kind closed own news main-goal claims idxs shown?)
  (let* ((cap  (lambda (s) (string-append (string (char-upcase (string-ref s 0)))
                                          (substring s 1 (string-length s)))))
         (subj (lambda ()     ; "the goal G" / "Claim n", lower case
                 (if own (proof-reader--claims-text (list own))
                     (string-append "the " kind (proof-reader--display closed)))))
         (claim-of (lambda (w) (and w (find-first (lambda (c) (and (equal? (caddr c) w)
                                                                       (proof-reader--claim-visible? c)))
                                                  claims))))
         (k    (proof-reader--conjunct-position closed news))
         (ante (and closed (not k)
                    (let loop ((fs news))
                      (cond ((null? fs) #f)
                            ((proof-reader--consequent-ante (car fs) closed))
                            (else (loop (cdr fs)))))))
         (i    (and closed (proof-reader--seen-in-scope closed))))
    (cond ((not closed) "")
          (k (string-append (cap (subj)) " is its " (proof-reader--ordinal k) " conjunct."))
          (ante (let ((ac (claim-of ante)))
                  (string-append (if ac
                                     (string-append "Since " (proof-reader--claims-text (list ac)) " holds, this gives ")
                                     "Its antecedent holds, so this gives ")
                                 (subj) ".")))
          ((and (pair? main-goal) (eq? (car main-goal) 'IMPLIES)
                (equal? (cadr main-goal) closed) (equal? (caddr main-goal) closed))
           (if own
               (string-append "The implication is trivial.  This proves " (subj) ".")
               "The implication is trivial."))
          ((or (member closed news) (and i (memv i idxs)))
           (cond (own (string-append "This proves " (subj) "."))
                 (shown? (string-append "This is the " kind "."))
                 (else (string-append (cap (subj)) " is now a hypothesis."))))
          ((and (not own) (claim-of closed))
           => (lambda (c) (string-append "This is " (proof-reader--claims-text (list c)) ".")))
          ((or (member closed *proof-reader-claim-guards*) (and i (<= i *proof-reader-setup-hi*)))
           (string-append (cap (subj)) " is a hypothesis of the proposition."))
          ((proof-reader--eq-ref closed)
           => (lambda (r) (string-append (cap (subj)) " is " r (if i (string-append ", obtained in step " (number->string i)) "") ".")))
          (i (string-append (cap (subj)) " was obtained in step " (number->string i) "."))
          (else (string-append (cap (subj)) " holds by assumption.")))))

(define (proof-reader--side-closer? g closer irecs setup-goal)
  (let ((closed (let loop ((rs g) (prev #f))
                  (cond ((null? rs) prev)
                        ((eq? (ir-rec (car rs)) closer) prev)
                        (else (loop (cdr rs) (cadr (ir-rec (car rs)))))))))
    (and closed
         (not (equal? closed setup-goal))
         (or (find-first (lambda (ir)
                           (let ((r (ir-rec ir)))
                             (and (eq? (proof-reader--tac r) 'cut)
                                  (equal? (cadr r) closed))))
                         irecs)
             (and (pair? closed)
                  (or (eq? (car closed) 'IN)
                      (and (eq? (car closed) '=)
                           (equal? (cadr closed) (caddr closed))))))
         #t)))

(define (proof-reader--range g)
  ;; a CASE-SPLIT synthetic carries its collapsed block's hi index in (caddr entry)
  (let* ((idxs (map ir-idx g))
         (his (let lp ((rs g) (acc '()))
                (if (null? rs) acc
                    (let ((e (car (ir-rec (car rs)))))
                      (lp (cdr rs) (if (and (memq (car e) '(CASE-SPLIT OR-CASES)) (pair? (cddr e)))
                                       (cons (caddr e) acc) acc))))))
         (lo (apply min idxs)) (hi (apply max (append idxs his))))
    (if (= lo hi) (number->string lo)
        (string-append (number->string lo) "--" (number->string hi)))))

;;; --- prose glosses -----------------------------------------------------
(define (proof-reader--arg-tex a)
  (cond ((string? a) (string-append "\\texttt{" (proof-tex--escape-tt a) "}"))
        ((or (pair? a) (symbol? a) (number? a)) (expr->tex a))
        (else (proof-tex--escape-tt (call-with-output-string (lambda (p)(write a p)))))))
;; a lemma CITATION: a symbol -> its name as an \operatorname; a raw wff
;; (instantiating an unnamed hypothesis) -> the phrase "the hypothesis".
;; "By the proposition \emph{is-path-endpoints}" (notes-59, 2026-10-05), the noun
;; by provenance: proven or certified -> proposition, definitional -> definition,
;; asserted or primitive -> axiom.
;; notes-72: with the definitions block on, every cited theorem is collected
;; (`*proof-reader-cited*', bound by `proof-reader--body*'), printed in the block
;; with its statement under a number, and cited by that number as a link:
;; "By Proposition 3 (cc-open-subset-cc)".  The numbers are LaTeX's (\label and
;; \ref): the block is written after the body, from what the body cited.
(define *proof-reader-cited* #f)            ; #f, or the theorems cited so far (reversed)
(define *proof-reader-label-prefix* "")     ; one per proof, so a document of several proofs has distinct labels
(define (proof-reader--key-part s)
  ;; a LaTeX label fragment: letters, digits and - kept, anything else as x<code>
  (apply string-append
         (map (lambda (c)
                (if (or (char-alphabetic? c) (char-numeric? c) (char=? c #\-))
                    (string c)
                    (string-append "x" (number->string (char->integer c)))))
              (string->list s))))
(define *proof-reader-paper-prefix* #f)     ; display-proofs: ONE label prefix for the whole paper
(define (proof-reader--ref-key name)
  (string-append "vnb:" (or *proof-reader-paper-prefix* *proof-reader-label-prefix*) ":"
                 (proof-reader--key-part (symbol->string name))))
(define (proof-reader--cite-noun a)
  (case (provenance-of a)
    ((definitional) "definition")
    ((asserted primitive) "axiom")
    (else "proposition")))
(define (proof-reader--cite a)
  (if (symbol? a)
      (let ((noun (proof-reader--cite-noun a))
            (nm (proof-tex--escape-tt (symbol->string a))))
        (if (and *proof-reader-cited* (hash-table-ref/default *theorem-table* a #f))
            (let ((key (proof-reader--ref-key a)))
              (if (not (memq a *proof-reader-cited*))
                  (set! *proof-reader-cited* (cons a *proof-reader-cited*)))
              (string-append "\\hyperref[" key "]{"
                             (string (char-upcase (string-ref noun 0)))
                             (substring noun 1 (string-length noun))
                             "~\\ref*{" key "}} (\\emph{" nm "})"))
            (string-append "the " noun " \\emph{" nm "}")))
      "the hypothesis"))

;; a formula shown as its own displayed equation (breaks/wraps via
;; expr->tex-display so wide prefix terms fit the page instead of overflowing).
;; A formula that fits in the running text stays there (notes-59, 2026-10-05: "a
;; line break to display an equation which could be better displayed in-line");
;; only a wide one gets its own display.  The ruler is the plain printed width.
(define *proof-reader-inline-width* 60)
(define (proof-reader--display e)
  (if (<= (tex--width e) *proof-reader-inline-width*)
      (proof-reader--inline (expr->tex-top e) e)
      (string-append "\n\\begin{equation*}\n" (expr->tex-display-fit e) "\n\\end{equation*}\n")))
;; TEX-WIDTH (2026-12-12): a formula in the running text, " $TEX$".  In the reader's
;; printouts (`*tex-display-fit?*') it is written \vnbinl{TEX}{DISPLAY}: TeX sets it inline
;; when it is at most 0.9 of the line wide, else as a display of its own (DISPLAY, the
;; formula E broken to fit, LEAD before it), so a long formula in a sentence ("Substituting
;; ...", "instantiating its variables as ...", a statement) no longer runs off the line.
;; Without E the display is TEX itself, scaled down if it is wider than the line.
(define (proof-reader--inline tex #!optional e lead)
  (cond
   ((not *tex-display-fit?*) (string-append " $" tex "$"))
   ;; short: inline, "$TEX$" as before, after \vnbbrk (a permitted ragged line break)
   ((<= (tex--visible-width tex) tex--fit-min) (string-append " \\vnbbrk$" tex "$"))
   (else
      (string-append " \\vnbinl{" tex "}{"
                     (cond ((default-object? e) (string-append "\\vnbshrink{" tex "}"))
                           ((or (default-object? lead) (not lead)) (expr->tex-display-fit e))
                           (else (string-append "\\def\\vnbreserve{3.5em}" lead
                                                (proof-reader--top-align (expr->tex-display-fit e)))))
                     "}"))))
;; the rows of a display that follows a lead ("z :=") hang from the lead's row
;; the same for an itemize entry, which has the line to itself: no break before a short one
(define (proof-reader--inline-item tex e)
  (if (and *tex-display-fit?* (<= (tex--visible-width tex) tex--fit-min))
      (string-append " $" tex "$")
      (proof-reader--inline tex e)))
(define (proof-reader--top-align s)
  (display-proofs--replace-all s "\\begin{array}{@{}l@{}}" "\\begin{array}[t]{@{}l@{}}"))
;;; --- numbered equations (notes-73) -------------------------------------
;;; A citation's conclusion is a NUMBERED equation when a later propositional step
;;; rests on it, and that step names it: "Holds by propositional logic from (1)".
;;; Which ones are referenced is known only after the body is written, so the body
;;; is written twice (`proof-reader--body*'): the COLLECT pass gives every candidate
;;; a key in order and records the keys the prop rows pick; the FINAL pass numbers
;;; exactly those.  The keys match because both passes render the same rows.
(define *proof-reader-eq-pass* #f)          ; #f | collect | final
(define *proof-reader-eq-count* 0)
(define *proof-reader-eq-shown* '())        ; (formula . key), latest first, this pass
(define *proof-reader-eq-refs* '())         ; keys referenced in this pass
(define *proof-reader-eq-wanted* '())       ; keys the collect pass referenced
(define *proof-reader-eq-step* '())         ; (key . step where shown), this pass
(define (proof-reader--eq-key-in-scope? k)
  (let ((p (assoc k *proof-reader-eq-step*)))
    (or (not p) (not (cdr p)) (proof-reader--in-scope? (cdr p)))))
(define (proof-reader--eq-display e)
  (if (not *proof-reader-eq-pass*)
      (proof-reader--display e)
      (let ((key (begin (set! *proof-reader-eq-count* (+ 1 *proof-reader-eq-count*))
                        (string-append "vnbeq:" *proof-reader-label-prefix* ":"
                                       (number->string *proof-reader-eq-count*)))))
        (set! *proof-reader-eq-shown* (cons (cons e key) *proof-reader-eq-shown*))
        (set! *proof-reader-eq-step* (cons (cons key *proof-reader-cur*) *proof-reader-eq-step*))
        (if (and (eq? *proof-reader-eq-pass* 'final) (member key *proof-reader-eq-wanted*))
            (string-append "\n\\begin{equation}\\label{" key "}\n"
                           (if *tex-display-fit?* "\\def\\vnbreserve{3em}" "")
                           (expr->tex-display-fit e) "\n\\end{equation}\n")
            (proof-reader--display e)))))
;; a back-reference to an earlier shown conclusion: "\eqref{key}" when F was shown
;; (and, in the final pass, numbered), else #f.  Every reference marks the key wanted,
;; so whatever a later row points back at is numbered (the user, notes-73: "if
;; equations are labelled, then it is easier to understand references to previously
;; established statements").
(define (proof-reader--eq-ref f)
  (and *proof-reader-eq-pass* f
       (let ((hit (find-first (lambda (p) (and (equal? (car p) f) (proof-reader--eq-key-in-scope? (cdr p))))
                              *proof-reader-eq-shown*)))
         (and hit
              (let ((k (cdr hit)))
                (if (not (member k *proof-reader-eq-refs*))
                    (set! *proof-reader-eq-refs* (cons k *proof-reader-eq-refs*)))
                (and (or (eq? *proof-reader-eq-pass* 'collect) (member k *proof-reader-eq-wanted*))
                     (string-append "\\eqref{" k "}")))))))
;; the propositional atoms of a formula (what is not AND, OR, IMPLIES, IFF, NOT)
(define (proof-reader--prop-atoms e)
  (if (and (pair? e) (memq (car e) '(AND OR IMPLIES IFF NOT)))
      (apply append (map proof-reader--prop-atoms (cdr e)))
      (list e)))
;; the keys of the shown conclusions, still in CONTEXT, sharing an atom with GOAL:
;; the two latest at most, in the order they were shown
(define (proof-reader--prop-refs goal context)
  (if (not *proof-reader-eq-pass*)
      '()
      (let* ((ga (if goal (proof-reader--prop-atoms goal) '()))
             (hits (let loop ((sh *proof-reader-eq-shown*) (acc '()))
                     (cond ((or (null? sh) (= (length acc) 2)) acc)
                           ((and (member (caar sh) context)
                                 (proof-reader--eq-key-in-scope? (cdar sh))
                                 (proof-reader--any (lambda (a) (member a ga))
                                                    (proof-reader--prop-atoms (caar sh))))
                            (loop (cdr sh) (cons (cdar sh) acc)))
                           (else (loop (cdr sh) acc))))))
        (for-each (lambda (k) (if (not (member k *proof-reader-eq-refs*))
                                  (set! *proof-reader-eq-refs* (cons k *proof-reader-eq-refs*))))
                  hits)
        (if (eq? *proof-reader-eq-pass* 'final)
            (filter (lambda (k) (member k *proof-reader-eq-wanted*)) hits)
            hits))))
(define (proof-reader--words-and ws)
  (cond ((null? ws) "")
        ((null? (cdr ws)) (car ws))
        (else (string-append (proof-tex--join (except-last-pair ws) ", ") " and " (car (last-pair ws))))))

;; assumptions in R2 not (alpha-)in R1  -- the hypotheses a step introduced.
(define (proof-reader--new-asms before after)
  (filter (lambda (a) (not (member a before))) after))

;; prose for bare tactics that take no cited lemma / witness (the `else' fallback).
;; ni/subst/lam-b are handled explicitly above (they read the goal / induction var).
(define *proof-reader-tac-prose*
  '((cut       . "By a cut on the auxiliary claim.")
    (contra    . "By contradiction.")
    ;; notes-71 (2): `prop' fell through to "By the step prop"
    (prop      . "\\emph{Holds by propositional logic} from the assumptions.")
    (weaken    . "Weakening the context.")
    (grind     . "By exhaustive simplification.")
    (unfold    . "Unfold the definition.")
    (gi        . "Generalize.")
    ;; kernel rules on separations and lambdas, which an unlisted-tactic fallback read
    ;; as lemmas ("By the axiom sep-set", 2026-10-16)
    (sep-set   . "A separation from a set is a set.")
    (sep-mi    . "To show membership in the separation: the point lies in the set separated from, and satisfies the condition.")
    (sep-me    . "Membership in the separation gives the point in the set separated from, satisfying the condition.")
    (lam-t     . "The $\\lambda$-term is a function: its values are typed pointwise, on a domain that is a set.")
    ;; READER-SURVEY class D: kernel steps that printed as "By the step \texttt{...}"
    (pbc       . "Suppose the contrary; we derive a contradiction.")
    (oi-l      . "It suffices to prove the left disjunct.")
    (oi-r      . "It suffices to prove the right disjunct.")
    (ti        . "The tuple is formed component by component.")
    (bu-mi     . "To show membership in the union, exhibit a member of the family that contains the point.")
    (bu-me     . "Membership in the union gives a member of the family that contains the point.")
    (len-r     . "Compute the length of the list.")
    (if-true   . "The condition holds, so the conditional takes its first value.")
    (if-false  . "The condition fails, so the conditional takes its second value.")))

;; The goal as it stood immediately before the group's PRIMARY record.
;;
;; NOT the group's entry goal.  A group routinely opens with structural di/ai
;; steps that rewrite the goal -- `di di di ew' peels FORALLs down to the FORSOME
;; the `ew' then witnesses -- and the ew / ni glosses read their quantified
;; variable off that goal.  Passing the group's entry goal made `ew' see a FORALL
;; where it wanted a FORSOME, fail to find the bound variable, and fall back to
;; printing the literal string "w": a witness named after a variable that occurs
;; nowhere in the proof.  (The line 301 comment always claimed this contract; the
;; call site did not honour it.)
;; The assumptions the group's STRUCTURAL prefix (di / ai) landed before the primary:
;; the eigenvariables and hypotheses a `di' introduced, which the sketch used to
;; drop silently (the user's notes-58: a direct inference on forall([a in X, b in Y],
;; FUBA(a, b)) reads "Suppose a in X, b in Y").  Rendered as a leading "Suppose ...".
(define (proof-reader--asms-before g primary pre-asms)
  (let loop ((rs g) (prev #f))
    (cond ((null? rs) pre-asms)
          ((eq? (car rs) primary) (if prev (caddr (ir-rec prev)) pre-asms))
          (else (loop (cdr rs) (car rs))))))
;; an atom's TeX without the outer parentheses expr->tex puts around a relation
(define (proof-reader--atom-tex a)
  (let* ((t (if (equal? a '(IS-THE-INDUCTION-HYPOTHESIS)) "\\text{the induction hypothesis}" (expr->tex a)))
         (n (string-length t)))
    (if (and (> n 2) (char=? (string-ref t 0) #\() (char=? (string-ref t (- n 1)) #\))
             ;; balanced as a whole: the first paren closes at the end
             (let loop ((i 1) (d 1))
               (cond ((= i (- n 1)) (= d 1))
                     ((char=? (string-ref t i) #\() (loop (+ i 1) (+ d 1)))
                     ((char=? (string-ref t i) #\)) (if (= d 1) #f (loop (+ i 1) (- d 1))))
                     (else (loop (+ i 1) d)))))
        (substring t 1 (- n 1))
        t)))
;; the guards of the claim's own prefix (what the proposition's "Suppose" fixed):
;; a branch of an induction re-peels them, and they are not to be supposed again
(define (proof-reader--claim-guards claim)
  (let loop ((e claim) (acc '()))
    (cond ((and (pair? e) (eq? (car e) 'FORALL) (= (length e) 3)) (loop (caddr e) acc))
          ((and (pair? e) (eq? (car e) 'IMPLIES) (= (length e) 3)) (loop (caddr e) (cons (cadr e) acc)))
          (else acc))))
(define *proof-reader-claim-guards* '())
;; a list of items as prose when they are short, as a displayed block when not
(define (proof-reader--items-text items)
  (let ((width (apply + (map (lambda (a) (string-length (expression->string a))) items))))
    (if (and (<= width 150) (not (find-first (lambda (a) (> (string-length (expression->string a)) 90)) items)))
        (string-append (proof-reader--join-and (map proof-reader--atom-tex items)) ". ")
        (string-append "\n\\begin{equation*}\n\\begin{array}{@{}l@{}}\n"
                       (proof-tex--join (map expr->tex-display-fit items) " \\\\\n")
                       "\n\\end{array}\n\\end{equation*}\n"))))
;; "Suppose ..." for what the group's `di' steps introduced (eigenvariables, hypotheses),
;; "Hence ..." for what its `ai' steps unpacked -- a consequence, not a supposition
;;; READER-SURVEY class C: "Hence"/"Suppose" listed every formula new to the context
;;; since the previous record.  After a focus move that is the sibling leaf's whole
;;; context, and a citation lands its whole instantiation ladder (forall s. P s =>
;;; forall A. ..., then P s => ..., then the instance).  Kept: what this step brought
;;; that was not already in force here, and of a ladder only its last rung.
(define (proof-reader--already-in-force? a idx)
  (and *proof-reader-seen-all*
       (proof-reader--any (lambda (j) (and (< j idx) (proof-reader--in-scope? j)))
                          (hash-table-ref/default *proof-reader-seen-all* a '()))))
(define (proof-reader--match p t vars b)
  (cond ((not b) #f)
        ((and (symbol? p) (memq p vars))
         (let ((x (assq p b))) (if x (and (equal? (cdr x) t) b) (cons (cons p t) b))))
        ((and (pair? p) (pair? t) (list? p) (list? t) (= (length p) (length t)))
         (let loop ((ps p) (ts t) (b b))
           (if (or (not b) (null? ps)) b
               (loop (cdr ps) (cdr ts) (proof-reader--match (car ps) (car ts) vars b)))))
        (else (and (equal? p t) b))))
;; Y is a later rung of X's ladder: an instance of a proper FORALL-body or
;; IMPLIES-consequent of X
(define (proof-reader--ladder-of? x y)
  (let walk ((e x) (vars '()) (top #t))
    (and (pair? e)
         (or (and (not top) (proof-reader--match e y vars '()) #t)
             (case (car e)
               ((forall) (and (= (length e) 3) (symbol? (cadr e)) (walk (caddr e) (cons (cadr e) vars) #f)))
               ((implies) (and (= (length e) 3) (walk (caddr e) vars #f)))
               (else #f))))))
(define (proof-reader--last-rungs l)
  (filter (lambda (x) (not (proof-reader--any (lambda (y) (and (not (eq? x y)) (proof-reader--ladder-of? x y))) l)))
          l))
(define (proof-reader--suppose-prefix g primary pre-asms setup-asms indvar)
  (if (not primary) ""
      (let loop ((rs g) (prev pre-asms) (sup '()) (hence '()))
        (cond
          ((or (null? rs) (eq? (car rs) primary))
           (let* ((drop (lambda (l) (filter (lambda (a) (and (not (member a setup-asms))
                                                             (not (member a *proof-reader-claim-guards*))))
                                            l)))
                  ;; an unpacked conjunction whose conjuncts are listed too is noise
                  (no-and (lambda (l) (filter (lambda (a) (not (and (pair? a) (eq? (car a) 'AND)
                                                                     (member (cadr a) l) (member (caddr a) l))))
                                              l)))
                  (sup (no-and (drop (reverse sup))))
                  (hence (proof-reader--last-rungs (no-and (drop (reverse hence)))))
                  (ih (lambda (a) (if (and indvar (> (string-length (expression->string a)) 120))
                                      '(IS-THE-INDUCTION-HYPOTHESIS) a))))
             (string-append
              (if (pair? sup)
                  (string-append "Suppose "
                                 (proof-reader--items-text (map ih sup)))
                  "")
              (if (pair? hence)
                  (string-append "Hence " (proof-reader--items-text hence))
                  ""))))
          (else
           (let* ((r (ir-rec (car rs))) (tac (proof-reader--tac r)) (asms (caddr r))
                  (idx (ir-idx (car rs)))
                  (news (filter (lambda (a) (not (proof-reader--already-in-force? a idx)))
                                (proof-reader--new-asms prev asms))))
             (loop (cdr rs) asms
                   (if (eq? tac 'di) (append (reverse news) sup) sup)
                   (if (memq tac '(ai mac-h lam-b-h slot-h)) (append (reverse news) hence) hence))))))))
(define (proof-reader--goal-before g primary pre-goal)
  (let loop ((rs g) (prev #f))
    (cond ((null? rs) pre-goal)
          ((eq? (car rs) primary) (if prev (cadr (ir-rec prev)) pre-goal))
          (else (loop (cdr rs) (car rs))))))

;;; --- claims and where a hypothesis came from (the user, 2026-10-13) --------
;;; "Claim: is-pk-space(n) -- is the claim made because it's obvious or because the
;;; proof follows below?"; "(the claim holds by assumption) -- which claim?";
;;; "in the hypothesis -- which hypothesis?".  A `cut' with a formula is a CLAIM,
;;; numbered in order; its proof is the run of steps that follows, up to the step
;;; after which no goal opened by the cut or by a later step is open, apart from
;;; one of the cut's two goals (the main one, which carries the claim onward).
;;; Records carry the open-leaf set as their fifth element.  A claim whose end is
;;; not found this way (the driver moved focus off it) is printed without a range.
;;; Each claim: (cut-idx number formula end-idx-or-#f).
(define (proof-reader--claims irecs)
  (let loop ((rs irecs) (n 1) (out '()))
    (if (null? rs) (reverse out)
        (let* ((ir (car rs)) (r (ir-rec ir)) (e (car r)))
          (if (and (eq? (car e) 'cut) (pair? (cdr e)) (pair? (cadr e)))
              (let* ((cutnew (list-ref r 3))
                     (end (and (>= (length cutnew) 2)
                               (let scan ((rest (cdr rs)) (later '()))
                                 (if (null? rest) #f
                                     (let* ((rr (ir-rec (car rest)))
                                            (later (append (list-ref rr 3) later))
                                            (open (if (> (length rr) 4) (list-ref rr 4) '())))
                                       (if (and (not (find-first (lambda (k) (memv k later)) open))
                                                (<= (length (filter (lambda (k) (memv k cutnew)) open)) 1))
                                           (ir-idx (car rest))
                                           (scan (cdr rest) later))))))))
                (loop (cdr rs) (+ n 1) (cons (list (ir-idx ir) n (cadr e) end) out)))
              (loop (cdr rs) n out))))))
(define (proof-reader--claim-at claims idx)
  (find-first (lambda (c) (= (car c) idx)) claims))
;; the claims whose proof ends at one of the indices IDXS (innermost first)
(define (proof-reader--claims-ending claims idxs)
  (reverse (filter (lambda (c) (and (cadddr c) (memv (cadddr c) idxs))) claims)))
(define (proof-reader--claims-text cs)
  (proof-tex--join (map (lambda (c) (string-append "Claim " (number->string (cadr c)))) cs) " and "))

;;; --- the outline (the user, 2026-12-04, on disc-automorphism-rotation: "a
;;; synopsis ... which would simply list the claims"; "many of the claims are
;;; actually pretty trivial (e.g. 0 < 1)") ------------------------------------
;;; Before the proof, the claims it states, in order, nested as their proofs nest,
;;; each linked to the row that states it.  A ROUTINE claim is left out:
;;;   - a typing, a structure predicate or a ground ordering (`trivial-wff?');
;;;   - a claim proved in at most two content steps (an instance of one result,
;;;     or one oracle call);
;;;   - a claim proved in at most six content steps that cite no PROPOSITION
;;;     (only definitions, axioms, hypotheses and the oracles).
;;;   - an equation or inequality proved in at most six content steps, one of them
;;;     an arithmetic oracle (ineq, arith, crs, sos).
;;; A claim with a non-routine claim inside its proof is never routine.  The count
;;; of claims left out is stated.
(define *proof-reader-outline?* #t)
;; N copies of S, joined (VNB's own `make-list' builds a TERM, not a list)
(define (proof-reader--repeat-string n s)
  (if (<= n 0) "" (string-append s (proof-reader--repeat-string (- n 1) s))))
(define (proof-reader--claim-anchor c)
  (string-append "vnbclaim:" *proof-reader-label-prefix* ":" (number->string (cadr c))))
(define (proof-reader--claim-inside? inner outer)
  (and (cadddr outer) (< (car outer) (car inner)) (<= (car inner) (cadddr outer))))
(define (proof-reader--step-cites-proposition? ir)
  (let* ((entry (car (ir-rec ir))) (args (cdr entry)))
    (and (pair? args) (symbol? (car args))
         (hash-table-ref/default *theorem-table* (car args) #f)
         (not (memq (provenance-of (car args)) '(definitional asserted primitive)))
         ;; a typing lemma (n in NN gives n in RR) is bookkeeping, not a result
         (not (proof-reader--routine-wff?
               (proof-reader--conclusion (hash-table-ref/default *theorem-table* (car args) #f)))))))
;; a typing, a structure predicate, a ground fact (0 < 1, not 0 = 1), or a
;; conjunction of such
(define (proof-reader--routine-wff? w)
  (and (pair? w)
       (or (proof-reader--trivial-wff? w)
           (and (memq (car w) '(= < <=)) (proof-reader--all? proof-reader--ground-arith? (cdr w)))
           (and (eq? (car w) 'NOT) (pair? (cdr w)) (proof-reader--routine-wff? (cadr w)))
           (and (eq? (car w) 'AND) (proof-reader--all? proof-reader--routine-wff? (cdr w))))))
(define (proof-reader--claim-routine? c irecs claims)
  (let ((f (caddr c)) (end (cadddr c)))
    (cond ((proof-reader--routine-wff? f) #t)
          ((not end) #f)
          ((proof-reader--any (lambda (d) (and (proof-reader--claim-inside? d c)
                                               (not (proof-reader--claim-routine? d irecs claims))))
                              claims)
           #f)
          (#t
           (let* ((steps (filter (lambda (ir) (and (< (car c) (ir-idx ir)) (<= (ir-idx ir) end))) irecs))
                  (content (filter (lambda (ir) (proof-reader--content? (ir-rec ir))) steps)))
             (or (<= (length content) 2)
                 (and (<= (length content) 6)
                      (or (not (proof-reader--any proof-reader--step-cites-proposition? content))
                          ;; an equation or inequality settled by an arithmetic oracle
                          ;; (n <= n + m from 0 <= m): a computation
                          (and (pair? f) (memq (car f) '(= < <= > >=))
                               (proof-reader--any (lambda (ir) (memq (proof-reader--tac (ir-rec ir)) '(ineq arith crs sos)))
                                                  steps))))))))))
(define (proof-reader--outline claims irecs)
  (let* ((keep (filter (lambda (c) (not (proof-reader--claim-routine? c irecs claims))) claims))
         (left (- (length claims) (length keep))))
    (if (or (not *proof-reader-outline?*) (null? keep))
        ""
        (let loop ((cs keep) (depth 0) (out '()))
          (if (null? cs)
              (apply string-append
                     "\\paragraph{Outline.} The proof states these claims, in order"
                     (cond ((= left 0) "")
                           ((= left 1) "; one routine claim (a typing, a computation or a direct instance of one result) is not listed")
                           (else (string-append "; " (number->string left)
                                                " routine claims (typings, computations and direct instances of one result) are not listed")))
                     ".  Each is proved where it is stated below.\n\\begin{itemize}\n"
                     (append (reverse out)
                             (list (proof-reader--repeat-string depth "\\end{itemize}\n")
                                   "\\end{itemize}\n")))
              (let* ((c (car cs))
                     (d (length (filter (lambda (o) (proof-reader--claim-inside? c o)) keep)))
                     (opens (if (> d depth) (proof-reader--repeat-string (- d depth) "\\begin{itemize}\n") ""))
                     (closes (if (< d depth) (proof-reader--repeat-string (- depth d) "\\end{itemize}\n") ""))
                     (lo (+ (car c) 1)) (hi (cadddr c))
                     (item (string-append
                            opens closes
                            "\\item \\hyperlink{" (proof-reader--claim-anchor c) "}{Claim "
                            (number->string (cadr c)) "}"
                            (cond ((not hi) "")
                                  ((= lo hi) (string-append " (step " (number->string lo) ")"))
                                  (else (string-append " (steps " (number->string lo) "--" (number->string hi) ")")))
                            ":" (proof-reader--display (caddr c)) "\n")))
                (loop (cdr cs) d (cons item out))))))))

;; formula -> the step index at which it first entered the context; the setup's
;; last index (the hypotheses of the proposition are in by then).  Bound by the body.
(define *proof-reader-first-seen* #f)
(define *proof-reader-setup-hi* 0)
(define (proof-reader--first-seen-table irecs ht)
  (let ((t (make-equal-hash-table)))
    (for-each (lambda (ir)
                (for-each (lambda (a) (if (not (hash-table-ref/default t a #f))
                                          (hash-table-set! t a (ir-idx ir))))
                          (hash-table-ref/default ht (ir-idx ir) '())))
              irecs)
    t))
;;; --- scope of a back-reference (READER-SURVEY 2026-12-03, class E) -------------
;;; "X was obtained in step N", "This is Claim k" and "(N)" must point to a place
;;; whose facts are in force where the reference is made: not inside a claim's proof
;;; (or a branch) that has closed, nor to a claim not yet announced.  A claim's proof
;;; is the step range (cut, end]; a step j inside it is out of scope at step CUR
;;; unless CUR is inside the same range.  CUR is the last step of the row being
;;; written (`*proof-reader-cur*', set by the body's row loop).
(define *proof-reader-cur* #f)
(define *proof-reader-scope-claims* '())
(define *proof-reader-seen-all* #f)          ; formula -> the steps at which it entered, ascending
(define (proof-reader--seen-all-table irecs ht)
  (let ((t (make-equal-hash-table)))
    (for-each (lambda (ir)
                (for-each (lambda (a)
                            (hash-table-set! t a (append (hash-table-ref/default t a '()) (list (ir-idx ir)))))
                          (hash-table-ref/default ht (ir-idx ir) '())))
              irecs)
    t))
(define (proof-reader--in-scope? j)
  (let ((cur *proof-reader-cur*))
    (or (not cur)
        (and (<= j cur)
             (not (proof-reader--any
                   (lambda (c) (let ((a (car c)) (b (cadddr c)))
                                 (and b (< a j) (<= j b) (not (and (< a cur) (<= cur b))))))
                   *proof-reader-scope-claims*))))))
;; the latest step, in scope here, at which F entered the context; #f if none
(define (proof-reader--seen-in-scope f)
  (if (not *proof-reader-seen-all*)
      (and *proof-reader-first-seen* (hash-table-ref/default *proof-reader-first-seen* f #f))
      (let loop ((js (reverse (hash-table-ref/default *proof-reader-seen-all* f '()))))
        (cond ((null? js) #f)
              ((proof-reader--in-scope? (car js)) (car js))
              (else (loop (cdr js)))))))
;; a claim C may be named here: announced before, and its cut step in scope
(define (proof-reader--claim-visible? c)
  (or (not *proof-reader-cur*)
      (and (< (car c) *proof-reader-cur*) (proof-reader--in-scope? (car c)))))

;; " of the proposition" / " (from step N)" / "" for a hypothesis H
(define (proof-reader--hyp-origin h)
  (let ((i (proof-reader--seen-in-scope h)))
    (cond ((proof-reader--eq-ref h) => (lambda (r) (string-append " " r)))
          ((or (member h *proof-reader-claim-guards*) (and i (<= i *proof-reader-setup-hi*)))
           " of the proposition")
          (i (string-append " (from step " (number->string i) ")"))
          (else ""))))

;; "at x := t1, y := t2": the cited theorem's leading universals paired with the
;; terms `fact' recorded (flat, in order).  The theorem's own variables get display
;; names of their own (the same renaming, run on the cited statement alone), so an
;; agent-tagged binder `gouo_' reads as a letter.
(define (proof-reader--fact-bindings thm terms)
  (let* ((stmt (and (symbol? thm) (hash-table-ref/default *theorem-table* thm #f)))
         (vars (let walk ((e stmt) (k (length terms)) (acc '()))
                 (cond ((= k 0) (reverse acc))
                       ((and (pair? e) (eq? (car e) 'FORALL) (= (length e) 3) (symbol? (cadr e)))
                        (walk (caddr e) (- k 1) (cons (cadr e) acc)))
                       ((and (pair? e) (eq? (car e) 'IMPLIES) (= (length e) 3)) (walk (caddr e) k acc))
                       (else (reverse acc)))))
         (own-names (if stmt (proof-reader--variable-names stmt '()) '())))
    (cond ((null? terms) "")
          ((= (length vars) (length terms))
           ;; notes-71 (3): "instantiating its variables as", not a bare "at"
           (string-append ", instantiating its variables as "
             (proof-tex--join
              (map (lambda (v t)
                     (let ((vt (fluid-let ((*tex-variable-names* own-names)) (expr->tex v))))
                       (string-trim-left
                        (proof-reader--inline (string-append vt " := " (expr->tex-top t))
                                              t (string-append vt " :=\\; ")))))
                   vars terms)
              ", ")))
          (else (string-append ", instantiated at "
                  (proof-tex--join (map (lambda (t) (string-trim-left (proof-reader--inline (expr->tex-top t) t))) terms) ", "))))))
;; the antecedents of the landed instantiation chain that were already in context:
;; the hypotheses of the cited theorem the citation discharged silently
;; the antecedents of THM instantiated at TERMS (flat, in order), split at AND: the
;; hypotheses a citation can have discharged.  #f when THM has no statement here.
(define (proof-reader--thm-antecedents thm terms)
  (let ((stmt (and (symbol? thm) (hash-table-ref/default *theorem-table* thm #f))))
    (and stmt
         (let walk ((e stmt) (ts terms) (acc '()))
           (cond ((and (pair? e) (eq? (car e) 'FORALL) (= (length e) 3) (symbol? (cadr e)))
                  (if (pair? ts)
                      (walk (subst-free (cadr e) (car ts) (caddr e)) (cdr ts) acc)
                      (walk (caddr e) ts acc)))
                 ((and (pair? e) (eq? (car e) 'IMPLIES) (= (length e) 3))
                  (walk (caddr e) ts (append acc (proof-reader--conjuncts (cadr e)) (list (cadr e)))))
                 (else acc))))))
;; READER-SURVEY class E: only the cited theorem's own antecedents are listed as
;; discharged (THM and TERMS given); a context formula landed beside them is not one
(define (proof-reader--discharged news asms #!optional thm terms)
  (let ((antes (and (not (default-object? thm)) (proof-reader--thm-antecedents thm (if (default-object? terms) '() terms)))))
    (filter (lambda (h) (or (not antes) (proof-reader--any (lambda (a) (alpha-equiv? a h)) antes)))
            (proof-reader--discharged-0 news asms))))
(define (proof-reader--discharged-0 news asms)
  (let loop ((ns news) (acc '()))
    (cond ((null? ns) (reverse acc))
          ((and (pair? (car ns)) (eq? (caar ns) 'IMPLIES) (= (length (car ns)) 3)
                (member (cadr (car ns)) asms) (not (member (cadr (car ns)) news))
                (not (member (cadr (car ns)) acc)))
           (loop (cdr ns) (cons (cadr (car ns)) acc)))
          (else (loop (cdr ns) acc)))))
(define (proof-reader--discharged-text hs)
  (cond ((null? hs) "")
        ((<= (apply + (map (lambda (a) (string-length (expression->string a))) hs)) 120)
         (string-append " (its hypothes" (if (null? (cdr hs)) "is " "es ")
                        (proof-reader--join-and
                         (map (lambda (a) (let ((r (proof-reader--eq-ref a)))
                                            (if r (string-append (proof-reader--atom-tex a) "\\text{ " r "}")
                                                (proof-reader--atom-tex a))))
                              hs))
                        (if (null? (cdr hs)) " is" " are") " in context)"))
        (else (let ((rs (filter (lambda (r) r) (map proof-reader--eq-ref hs))))
                (string-append " (its " (number->string (length hs)) " hypotheses are in context"
                               (if (pair? rs) (string-append ", among them " (proof-reader--words-and rs)) "")
                               ")")))))

;; gloss for the PRIMARY content record; pre-goal = goal of the record before it
;; (see proof-reader--goal-before), pre-asms = assumptions before the group.
;; Returns a LaTeX fragment -- prose, with any formula shown as a displayed
;; equation (proof-reader--display) below the text.
(define (proof-reader--gloss main pre-goal pre-asms)
  (let* ((entry (car main)) (tac (car entry)) (args (cdr entry))
         (goal (cadr main)) (asms (caddr main))
         (news (proof-reader--new-asms pre-asms asms)))
    (case tac
      ((ew)
       (let ((v (and (pair? pre-goal) (eq? (car pre-goal) 'FORSOME) (cadr pre-goal)))
             (w (and (pair? args) (car args))))
         ;; No invented variable name: if the existential's bound variable cannot
         ;; be recovered, say so, rather than naming the witness after a `w' the
         ;; reader will hunt for in vain.
         (if v
             (string-append "Take $" (expr->tex v) " :=$"
                            (if (and w (pair? w)) (proof-reader--display w)
                                (string-append " $" (if w (proof-reader--arg-tex w) "\\cdot") "$.")))
             (string-append "Supply the witness"
                            (if (and w (pair? w)) (proof-reader--display w)
                                (string-append " $" (if w (proof-reader--arg-tex w) "\\cdot") "$."))))))
      ((mac macm)
       (string-append "By " (proof-reader--cite (and (pair? args)(car args)))
                      (if goal (string-append ", reduce to" (proof-reader--display goal)) ".")))
      ((fact ta)
       (string-append "By " (proof-reader--cite (and (pair? args)(car args)))
                      (if (pair? args) (proof-reader--fact-bindings (car args) (cdr args)) "")
                      (proof-reader--discharged-text (if (pair? args)
                                                                       (proof-reader--discharged news asms (car args) (cdr args))
                                                                       (proof-reader--discharged news asms)))
                      (cond ((pair? news)      ; show only the CONCLUSION it detaches
                             ;; notes-73: "we obtain", numbered when a later step refers to it
                             (string-append ", we obtain" (proof-reader--eq-display (car news))))
                            (goal (string-append ", reduce to" (proof-reader--display goal)))
                            (else "."))))
      ((inst inst+)
       (string-append "Instantiate " (proof-reader--cite (and (pair? args)(car args)))
                      (if (pair? news) (string-append ":" (proof-reader--eq-display (car news))) ".")))
      ((bc bc*)
       (string-append "Backchain through " (proof-reader--cite (and (pair? args)(car args)))
                      (if goal (string-append "; it remains to show" (proof-reader--display goal)) ".")))
      ((ni)
       (let ((v (and (pair? pre-goal) (eq? (car pre-goal) 'FORALL) (cadr pre-goal))))
         (string-append "By induction"
                        (if v (string-append " on $" (expr->tex v) "$") "") ".")))
      ((CASE-SPLIT)
       (string-append "\\emph{Split into cases} on whether"
                      (proof-reader--display (car args)) "."))
      ((OR-CASES)
       ;; the disjunction a case split eliminates: a claim by its number, else a
       ;; hypothesis by its origin
       (let* ((f (car args))
              (c (find-first (lambda (c) (and (number? (cadr c)) (equal? (caddr c) f)
                                              (proof-reader--claim-visible? c)))
                             *proof-reader-scope-claims*)))
         (string-append "\\emph{Split into cases} on "
                        (if c (string-append (proof-reader--claims-text (list c)) ",")
                            (string-append "the hypothesis" (proof-reader--hyp-origin f)))
                        (proof-reader--display f))))
      ((cut)
       (if (pair? args)
           (string-append "Claim:" (proof-reader--display (car args)))
           "By a cut on an auxiliary claim."))
      ((slot)
       (string-append "Read off the component " (proof-reader--cite (and (pair? args) (car args)))
                      (if goal (string-append " of the structure, reduce to" (proof-reader--display goal)) ".")))
      ((mac-h)
       ;; the hypothesis by name and by origin (the user, 2026-10-13: "which hypothesis?")
       (let* ((h (and (pair? args) (pair? (cdr args)) (cadr args)))
              (h (if (and (integer? h) (exact? h) (>= h 1) (<= h (length pre-asms))) (list-ref pre-asms (- h 1)) h)))
         (string-append "Unfolding " (proof-reader--cite (and (pair? args) (car args))) " in the hypothesis"
                        (if (pair? h) (string-append (proof-reader--inline (proof-reader--atom-tex h) h) (proof-reader--hyp-origin h)) "")
                        (if (pair? news) (string-append ", we get" (proof-reader--eq-display (car news))) "."))))
      ((lam-b-h)
       (string-append "$\\beta$-reducing the hypothesis"
                      (if (pair? news) (string-append ":" (proof-reader--eq-display (car news))) ".")))
      ((subst)
       ;; the recorded argument IS the equation, in the direction it was used
       ;; (the user, 2026-10-04: "substitute what where?")
       (let ((eqn (and (pair? args) (car args))))
         (string-append
          (if (and (pair? eqn) (= (length eqn) 3))
              (string-append "Substituting"
                             (proof-reader--inline (if *tex-arith-flat?*
                                                       (expr->tex-top (list '= (cadr eqn) (caddr eqn)))
                                                       (string-append (expr->tex (cadr eqn)) " = " (expr->tex (caddr eqn))))
                                                   (list '= (cadr eqn) (caddr eqn)))
                             ;; notes-73: the equation's number when it was shown earlier
                             ;; (the context may hold it either way round, under = or ==)
                             (let ((r (let try ((fs (list (list '= (cadr eqn) (caddr eqn)) (list '= (caddr eqn) (cadr eqn))
                                                          (list '== (cadr eqn) (caddr eqn)) (list '== (caddr eqn) (cadr eqn)))))
                                        (and (pair? fs) (or (proof-reader--eq-ref (car fs)) (try (cdr fs)))))))
                               (if r (string-append " from " r) "")))
              "Substituting the established equation")
          (if goal (string-append ", reduce to" (proof-reader--display goal)) "."))))
      ;; forward modus ponens on an implication in context (the user, 2026-10-16: it read
      ;; "By the axiom detach!")
      ((detach! detach)
       (let* ((f (and (pair? args) (car args)))
              (a (and (pair? f) (eq? (car f) 'IMPLIES) (cadr f))))
         (string-append (cond ((and a (proof-reader--eq-ref a))
                               => (lambda (r) (string-append "Since " r " holds, the implication gives")))
                              (a (string-append "Since" (proof-reader--display a) " holds, the implication gives"))
                              (else "Detaching the implication gives"))
                        (if (pair? news) (proof-reader--eq-display (car news))
                            (if (and (pair? f) (eq? (car f) 'IMPLIES)) (proof-reader--display (caddr f)) ".")))))
      ((lam-b) "$\\beta$-reduce the applied $\\lambda$.")
      ((prop)
       ;; notes-73: name the numbered equations the propositional step rests on
       (let ((ks (proof-reader--prop-refs (or pre-goal goal) (append asms pre-asms))))
         (if (null? ks)
             (cdr (assq 'prop *proof-reader-tac-prose*))
             (string-append "\\emph{Holds by propositional logic} from "
                            (proof-reader--words-and (map (lambda (k) (string-append "\\eqref{" k "}")) ks))
                            " and the hypotheses in force."))))
      ((ass) "\\emph{Holds by assumption.}")
      ((rfl qrfl) "\\emph{Holds by reflexivity.}")
      ((crs rs simp) "\\emph{Closes by commutative-ring simplification.}")
      ((ineq) "\\emph{Closes by linear arithmetic} (the Farkas certificate is on the full page).")
      ((sos) "\\emph{Closes by sum-of-squares} (the squares and weights are on the full page).")
      ((arith) "\\emph{Closes by ground arithmetic.}")
      (else
       (let ((p (assq tac *proof-reader-tac-prose*)))
         (if p (cdr p)
             ;; an unlisted TACTIC is not a lemma: "By the axiom detach!" (2026-10-16)
             (string-append "By the step \\texttt{" (proof-tex--escape-tt (symbol->string tac)) "}.")))))))

;; " by linear arithmetic", " by reflexivity", ...: the closer named for the
;; parenthetical after a claim or a branch (notes-62).  `ass' is worded by its callers.
(define (proof-reader--closer-how closer)
  (case (proof-reader--tac closer)
    ((ineq)         " by linear arithmetic")
    ((arith)        " by ground arithmetic")
    ((crs rs simp)  " by commutative-ring simplification")
    ((sos)          " by sum of squares")
    ((prop)         " propositionally")
    ((rfl qrfl)     " by reflexivity")
    ((contra)       " by contradiction")
    ((ass)          " by assumption")
    (else (let ((p (assq (proof-reader--tac closer) *proof-reader-tac-prose*)))
            (if p "" (string-append " by \\texttt{" (proof-tex--escape-tt (symbol->string (proof-reader--tac closer))) "}"))))))

;;; --- assembly ----------------------------------------------------------
;; a collapsed line for a RUN of typing/bookkeeping steps: just the atoms they
;; established (each fact's detached conclusion), no per-step bullets.
(define (proof-reader--typing-row g ht)
  (let ((atoms '()))
    (for-each
     (lambda (ir)
       (when (memq (proof-reader--tac (ir-rec ir)) *proof-reader-fact-tacs*)
         (let ((na (hash-table-ref/default ht (ir-idx ir) '())))
           (when (pair? na) (set! atoms (cons (car na) atoms))))))
     g)
    ;; "Clearly a, b and c." on one line when the atoms fit (the user, 2026-10-04);
    ;; the displayed one-atom-per-row block only when they do not.
    (let* ((atoms (reverse atoms))
           (width (apply + (map (lambda (a) (string-length (expression->string a))) atoms))))
      (cond
        ((null? atoms) "\\emph{Clearly.}")
        ((<= width 150)
         (string-append "Clearly "
                        (proof-reader--join-and (map proof-reader--atom-tex atoms))
                        "."))
        (else
         (string-append
          "Clearly"
          "\n\\begin{equation*}\n\\begin{array}{@{}l@{}}\n"
          (proof-tex--join (map expr->tex-display-fit atoms) " \\\\\n")
          "\n\\end{array}\n\\end{equation*}\n"))))))

;; a collapsed line for a RUN of inst/inst+ steps that peel nested quantifiers off
;; one hypothesis (the classic induction-hypothesis specialization: instantiate at
;; r, x, y, ...).  The intermediate half-peeled forms are noise; only the FINAL
;; fully-instantiated instance matters, so show just that -- the new-asm the LAST
;; inst/inst+ record introduced.  Mirrors proof-reader--typing-row's run-collapse.
(define (proof-reader--inst-row g ht)
  (let ((last-na #f))
    (for-each
     (lambda (ir)
       (when (memq (proof-reader--tac (ir-rec ir)) '(inst inst+))
         (let ((na (hash-table-ref/default ht (ir-idx ir) '())))
           (when (pair? na) (set! last-na (car na))))))
     g)
    (string-append
     "Instantiate the hypothesis"
     (if last-na (string-append ":" (proof-reader--display last-na)) "."))))

;; a bulletless sub-header row marking the base / inductive-step branch of an
;; `ni' proof (empty \item label -> no step number in the margin).
(define (proof-reader--branch-hdr indvar which)
  (let ((v (if indvar (expr->tex indvar) "n")))
    (if (eq? which 'base)
        (string-append "  \\item[]\\textbf{Base case} ($" v " = 0$):\n")
        (string-append "  \\item[]\\textbf{Inductive step} ($" v " \\to " v " + 1$):\n"))))

;;; --- statement verbalizer (the Proposition) ----------------------------
;;; Render a proposition wff as structured mathematician's English: a leading run
;;; of guarded universals -> "Suppose/Let v in S" (a PREDICATE guard folds to
;;; "v s.t. P(v)" and forms its own clause, preserving the formal =>); a bare
;;; implication -> "If A then B"; an existential -> "There is v in S such that ...".
;;; Keyword alternates Suppose/Let across clauses.  Arithmetic renders infix, as in
;;; the proof steps, unless *proof-reader-statement-prefix?* is set (see below).

;; internal op -> its "usual" name; drives the "we use the internal representation"
;; note appended when a statement mentions such an op.
(define *proof-reader-internal-notes* '((comb-kk . "the binomial coefficient term")))
;; the placeholder the Suppose prefix uses for a long hypothesis inside an induction
(define (proof-reader--ih-text? a) (equal? a '(IS-THE-INDUCTION-HYPOTHESIS)))

;; one peel of a leading guarded universal: (kind item-tex body) or #f.
;;   'mem  v in S   (groups into a run)   'pred v s.t. P (own clause)   'bare v
(define (proof-reader--univ-step e)
  (cond
    ((tex--typed-forall-parts e)
     => (lambda (vsb)
          (list 'mem (string-append (expr->tex (car vsb)) " \\in " (tex--set->tex (cadr vsb)))
                (caddr vsb))))
    ((and (pair? e) (eq? (car e) 'forall) (= (length e) 3)
          (pair? (caddr e)) (eq? (car (caddr e)) 'implies) (= (length (caddr e)) 3))
     (let ((v (cadr e)) (imp (caddr e)))
       ;; the two halves are kept APART -- a `pred' item is (variable . condition)
       ;; and not one glued string -- because "Let h be s.t. P" needs a word
       ;; between them and "for every h s.t. P" does not.  Glued at build time,
       ;; the only place left to insert it was before the keyword, which is how
       ;; "Let be h s.t." got out (2026-09-05).
       (list 'pred (cons (expr->tex v) (expr->tex (cadr imp)))
             (caddr imp))))
    ((and (pair? e) (eq? (car e) 'forall) (= (length e) 3))
     (list 'bare (expr->tex (cadr e)) (caddr e)))
    (else #f)))

;; --- display-time prenex normalization -------------------------------------
;; A goal may bind several variables before stating their guards, e.g.
;;   forall n. forall p. (n in NN) => (p in mat(k,n)) => body
;; which renders as "Let n, and suppose p s.t. (n in NN)" -- n's typing dangling
;; on p.  Reorder for DISPLAY so each guard sits right after the binder it types:
;;   forall n. (n in NN) => forall p. (p in mat(k,n)) => body
;; A guard is assigned to the LATEST bound variable free in it (so p in mat(k,n)
;; goes to p, not n).  Pure display transform -- the proof is untouched.
(define (proof-reader--pr-any p lst)
  (and (pair? lst) (or (p (car lst)) (proof-reader--pr-any p (cdr lst)))))
(define (proof-reader--interleave vs guards body)
  (if (null? vs)
      (fold-right (lambda (g acc) (list 'implies g acc)) body guards)   ; unbound guards
      (let* ((v (car vs)) (rest (cdr vs))
             (mine (filter (lambda (g)
                             (and (memq v (free-vars g))
                                  (not (proof-reader--pr-any
                                        (lambda (w) (memq w (free-vars g))) rest))))
                           guards))
             (others (filter (lambda (g) (not (memq g mine))) guards)))
        (list 'forall v
              (fold-right (lambda (g acc) (list 'implies g acc))
                          (proof-reader--interleave rest others body) mine)))))
(define (proof-reader--norm e)
  (cond
    ((and (pair? e) (eq? (car e) 'forall) (= (length e) 3))
     (let vloop ((x e) (vs '()))
       (if (and (pair? x) (eq? (car x) 'forall) (= (length x) 3))
           (vloop (caddr x) (cons (cadr x) vs))
           (let gloop ((y x) (gs '()))
             (if (and (pair? y) (eq? (car y) 'implies) (= (length y) 3))
                 (gloop (caddr y) (cons (cadr y) gs))
                 (proof-reader--interleave (reverse vs) (reverse gs)
                                           (proof-reader--norm y)))))))
    ((and (pair? e) (eq? (car e) 'implies) (= (length e) 3))
     (list 'implies (cadr e) (proof-reader--norm (caddr e))))
    (else e)))

;; peel a maximal universal run into (clauses . body); a 'mem run accumulates,
;; a 'pred is flushed on its own (an implication boundary in the formal wff).
;; a pending run is either a list of `mem' items or ('bare v ...): one clause either way
(define (proof-reader--flush-run cur)
  (cond ((null? cur) '())
        ((eq? (car cur) 'bare) (list cur))
        (else (list (cons 'mem cur)))))
(define (proof-reader--peel-univs e)
  (let loop ((e e) (clauses '()) (cur '()))
    (let ((step (proof-reader--univ-step e)))
      (cond
        ((not step)
         (cons (append clauses (proof-reader--flush-run cur)) e))
        ((eq? (car step) 'pred)
         (loop (caddr step)
               (append clauses (proof-reader--flush-run cur)
                       (list (cons 'pred (list (cadr step)))))
               '()))
        ;; a BARE universal (no guard) is its own clause kind, so the renderer can
        ;; say "For every s" / "Let s be arbitrary" instead of "Suppose s" (the
        ;; user, 2026-10-05); a run of bare variables stays one clause
        ((eq? (car step) 'bare)
         (if (and (pair? cur) (eq? (car cur) 'bare))
             (loop (caddr step) clauses (append cur (list (cadr step))))
             (loop (caddr step)
                   (append clauses (if (pair? cur) (list (cons 'mem cur)) '()))
                   (list 'bare (cadr step)))))
        (else (if (and (pair? cur) (eq? (car cur) 'bare))
                  (loop (caddr step) (append clauses (list cur)) (list (cadr step)))
                  (loop (caddr step) clauses (append cur (list (cadr step))))))))))

(define (proof-reader--exists-step e)
  (cond
    ((tex--typed-exists-parts e)
     => (lambda (vsb)
          (list (string-append (expr->tex (car vsb)) " \\in " (tex--set->tex (cadr vsb)))
                (caddr vsb))))
    ((and (pair? e) (eq? (car e) 'forsome) (= (length e) 3))
     (list (expr->tex (cadr e)) (caddr e)))
    (else #f)))

;; Join rendered items as English rather than as a list: "a, b and c", with
;; each item its own math group.  The items used to sit inside ONE $...$ joined
;; by ", ", which reads as a list of symbols where the sentence wants a
;; conjunction -- "Suppose n in N, x in R" for two independent suppositions.
;; a clause item is either a rendered string or, for a `pred' clause, the pair
;; (variable . condition).  GLUE says what goes between the halves.
(define (proof-reader--item->string it glue)
  (if (pair? it)
      (string-append (car it) glue (cdr it))
      it))

(define (proof-reader--join-and items0)
  (let* ((items (map (lambda (i) (proof-reader--item->string i " \\text{ s.t. } "))
                     items0))
         (n (length items)))
    (cond ((= n 0) "")
          ((= n 1) (proof-reader--$ (car items)))
          ((= n 2) (string-append (proof-reader--$ (car items)) " and " (proof-reader--$ (cadr items))))
          (else
           (string-append
            (proof-tex--join (map proof-reader--$ (except-last-pair items))
                             ", ")
            " and " (proof-reader--$ (car (last-pair items))))))))
;; "$TEX$", or in the reader's printouts the TEX-WIDTH \vnbinl (proof-reader--inline)
(define (proof-reader--$ tex) (string-trim-left (proof-reader--inline tex)))

;; render clauses, alternating Suppose/Let starting at index `depth'.
;;
;; "be" belongs to the LET branch alone, and only before a `pred' clause: the
;; clause text is shared between the two keywords, so putting it in the s.t.
;; renderer would produce "Suppose h be s.t.".  "Let h be s.t. P" is English;
;; "Let n, x" is too, and takes no "be" -- which is why the test is on the
;; clause KIND and not on the keyword alone.
(define (proof-reader--render-clauses clauses depth)
  (let loop ((cs clauses) (i depth) (out '()))
    (if (null? cs) (proof-tex--join (reverse out) ". ")
        (let* ((bare? (eq? (car (car cs)) 'bare))
               (kw    (cond (bare? "Let") ((even? i) "Suppose") (else "Let")))
               (pred? (eq? (car (car cs)) 'pred))
               (items (if (and pred? (string=? kw "Let"))
                          (map (lambda (it)
                                 (if (pair? it)
                                     (string-append (car it)
                                                    " \\text{ be s.t. } " (cdr it))
                                     it))
                               (cdr (car cs)))
                          (cdr (car cs)))))
          (loop (cdr cs) (+ i 1)
                (cons (string-append kw " " (proof-reader--join-and items)
                                     (if bare? " be arbitrary" ""))
                      out))))))

;; render clauses in a NESTED position.  "Suppose"/"Let" are imperative: they
;; instruct the reader to fix something before the claim is made, and only the
;; LEADING run of a proposition is in that position.  A universal reached after
;; "such that" or "if ... then" is part of the claim itself and has to read as a
;; quantifier -- "There is m in T such that Let k in T, m <= k" (nn-least-element,
;; found 2026-08-09) is not English.  No alternation here, hence no `depth'.
(define (proof-reader--render-clauses-nested clauses)
  (proof-tex--join
   (map (lambda (c)
          (string-append (if (= (length (cdr c)) 1) "for every " "for all ")
                         (proof-reader--$
                          (proof-tex--join
                           (map (lambda (i)
                                  (proof-reader--item->string i " \\text{ s.t. } "))
                                (cdr c))
                           ", "))))
        clauses)
   ", "))

;; a NESTED statement (after "if ... then" / "such that"): no leading "Then".
(define (proof-reader--stmt-tail e)
  (let* ((cb (proof-reader--peel-univs e)) (clauses (car cb)) (body (cdr cb))
         (head (if (pair? clauses)
                   (string-append (proof-reader--render-clauses-nested clauses) ", ") "")))
    (string-append head
      (cond
        ((and (pair? body) (eq? (car body) 'implies) (= (length body) 3))
         (string-append "if" (proof-reader--inline (expr->tex-top (cadr body)) (cadr body)) " then "
                        (proof-reader--stmt-tail (caddr body))))
        (else (proof-reader--display body))))))

;; PRECEDED? says whether a Suppose/Let clause was rendered before this body.
;; "Then" is the consequent half of a sentence whose antecedent those clauses
;; are; with no clauses there is nothing for it to follow, and a hypothesis-free
;; theorem printed as a bare "Then is-metric-space(cc-ms)" -- correct, and not
;; English (reported 2026-09-05).  The other two branches are whole sentences
;; already and read the same either way.
(define (proof-reader--stmt-body body preceded?)
  (cond
    ((proof-reader--exists-step body)
     => (lambda (step)
          (string-append "There is $" (car step) "$ such that "
                         (proof-reader--stmt-tail (cadr step)))))
    ((and (pair? body) (eq? (car body) 'implies) (= (length body) 3))
     (string-append "If" (proof-reader--inline (expr->tex-top (cadr body)) (cadr body)) ", then "
                    (proof-reader--stmt-tail (caddr body))))
    (else (string-append (if preceded? "Then" "")
                         (proof-reader--display body)))))

(define (proof-reader--stmt e depth)
  (let* ((cb (proof-reader--peel-univs e)) (clauses (car cb)) (body (cdr cb)))
    (cond
      ;; the whole prefix is unguarded variables: "For every s, ..." (the user,
      ;; 2026-10-05: "Suppose s." read oddly for a variable nothing is supposed about)
      ((and (pair? clauses) (null? (cdr clauses)) (eq? (car (car clauses)) 'bare))
       (string-append (if (null? (cddr (car clauses))) "For every " "For all ")
                      (proof-reader--join-and (cdr (car clauses))) ", "
                      (proof-reader--stmt-body body #f)))
      ((pair? clauses)
       (string-append (proof-reader--render-clauses clauses depth) ". "
                      (proof-reader--stmt-body body #t)))
      (else (proof-reader--stmt-body body #f)))))

;; first subterm whose head is OP (for the internal-representation note).
(define (proof-reader--first-app e op)
  (cond ((not (pair? e)) #f)
        ((eq? (car e) op) e)
        (else (let loop ((xs e))
                (if (pair? xs)
                    (or (proof-reader--first-app (car xs) op) (loop (cdr xs)))
                    #f)))))

(define (proof-reader--internal-note claim)
  (apply string-append
    (map (lambda (kv)
           (let ((app (proof-reader--first-app claim (car kv))))
             (if app
                 (string-append "\n\n\\noindent\\emph{(Here $" (expr->tex app)
                                "$ is the internal representation of " (cdr kv)
                                "; it is used throughout the proof.)}\n")
                 "")))
         *proof-reader-internal-notes*)))

;; SETTABLE.  The statement's arithmetic renders INFIX by default, as the proof
;; steps do: r \\cdot z, n + 1.  The ring operations of a structure print prefix
;; (add(r)(x,y)) either way, so the two cannot be confused.  Set this to #t for
;; prefix arithmetic in statements -- +(n,1), \\cdot(a,b); proof STEPS always
;; render infix.  (The default was #t until 2026-12-02.)
(define *proof-reader-statement-prefix?* #f)

;; the proposition body: structured-English statement + any internal-rep note,
;; with arithmetic rendered per the switch above.
(define (proof-reader--statement claim)
  (fluid-let ((*tex-arith-prefix?* *proof-reader-statement-prefix?*))
    (string-append (proof-reader--stmt (proof-reader--norm claim) 0)
                   (proof-reader--internal-note claim))))

;; case-branch headers: after a (CASE-SPLIT P) bullet, the following groups
;; carry P (one branch) or (not P) (the other) among their hypotheses.  Track a
;; stack of active splits (P pos-labelled? neg-labelled?), label each case the
;; first time its hypothesis shows up, and pop a split once both cases are done
;; and we have left its scope.  Nested splits stack; only the innermost is
;; checked per group.  Returns (header-string . new-stack).
(define (proof-reader--case-label P neg?)
  (string-append "  \\item[]\\emph{Case} $"
                 (if neg? (string-append "\\lnot " (expr->tex P)) (expr->tex P))
                 "$:\n"))
(define (proof-reader--case-hdr csplits main asms)
  (cond
    ((and main (eq? (car (car main)) 'CASE-SPLIT))
     (cons "" (cons (list (cadr (car main)) #f #f) csplits)))   ; push, no header
    ((or (null? csplits) (not asms)) (cons "" csplits))
    (else
     (let* ((top (car csplits)) (P (car top)) (pos (cadr top)) (neg (caddr top))
            (inP (and (member P asms) #t))
            (inN (and (member (list 'not P) asms) #t))
            (sign (cond ((and inP (not inN)) 'pos) ((and inN (not inP)) 'neg) (else 'ambig))))
       (cond
         ((and (eq? sign 'pos) (not pos))
          (cons (proof-reader--case-label P #f) (cons (list P #t neg) (cdr csplits))))
         ((and (eq? sign 'neg) (not neg))
          (cons (proof-reader--case-label P #t) (cons (list P pos #t) (cdr csplits))))
         ((and (eq? sign 'ambig) pos neg) (cons "" (cdr csplits)))   ; both done -> pop
         (else (cons "" csplits)))))))

;; --- skolem de-renaming: eigenvariables the kernel mints (di / ew / ai) carry a
;; disambiguating counter, `q_521', `c2_522', ...  Strip it for display: map each
;; `base_<digits>' symbol to `base' (base2, base3, ... if several share a base),
;; consistently across the whole proof, before anything is rendered.
(define (proof-reader--skolem-base sym)
  (and (symbol? sym)
       (let* ((s (symbol->string sym)) (n (string-length s)))
         (let lp ((i (- n 1)))
           (cond ((< i 0) #f)
                 ((char=? (string-ref s i) #\_) (and (< i (- n 1)) (substring s 0 i)))
                 ((char-numeric? (string-ref s i)) (lp (- i 1)))
                 (else #f))))))
(define (proof-reader--collect-skolems records)
  (let ((seen (make-equal-hash-table)) (order '()))
    (define (walk x)
      (cond ((symbol? x)
             (when (and (proof-reader--skolem-base x) (not (hash-table-ref/default seen x #f)))
               (hash-table-set! seen x #t) (set! order (cons x order))))
            ((pair? x) (walk (car x)) (walk (cdr x)))))
    (for-each (lambda (r) (walk (car r)) (walk (cadr r)) (walk (caddr r))) records)
    (reverse order)))
(define (proof-reader--rename-map skolems)
  (let ((by-base (make-equal-hash-table)) (m (make-equal-hash-table)))
    (for-each (lambda (s)
                (let ((b (proof-reader--skolem-base s)))
                  (hash-table-set! by-base b (cons s (hash-table-ref/default by-base b '())))))
              skolems)
    (hash-table-walk by-base
      (lambda (b syms)
        (let lp ((ss (reverse syms)) (i 1))
          (when (pair? ss)
            (let ((c (string->symbol (if (= i 1) b (string-append b (number->string i))))))
              (if (constant-symbol? c)                ; a reader would take it for the constant
                  (lp ss (+ i 1))
                  (begin (hash-table-set! m (car ss) c)
                         (lp (cdr ss) (+ i 1)))))))))
    m))
(define (proof-reader--subst-syms x m)
  (cond ((symbol? x) (or (hash-table-ref/default m x #f) x))
        ((pair? x) (cons (proof-reader--subst-syms (car x) m)
                         (proof-reader--subst-syms (cdr x) m)))
        (else x)))
(define (proof-reader--derename records)
  (let ((sk (proof-reader--collect-skolems records)))
    (if (null? sk) records
        (let ((m (proof-reader--rename-map sk)))
          (map (lambda (r)
                 (list (proof-reader--subst-syms (car r) m)
                       (proof-reader--subst-syms (cadr r) m)
                       (map (lambda (a) (proof-reader--subst-syms a m)) (caddr r))
                       (list-ref r 3)
                       (if (> (length r) 4) (list-ref r 4) '())))
               records)))))

;;; --- display names for the variables (notes-59, 2026-10-05) ----------------
;;; "As the last step prior to LaTeX all variables in the statement and the proof
;;; should be renamed: single letters if at all possible; variables which can be
;;; easily ascertained to denote sets capitalized; function names f, g, h or
;;; phi, psi."  Computed once per proof from the statement and every recorded
;;; sequent, applied through `*tex-variable-names*' (tex-output.scm) around the
;;; proposition and its proof.  A VARIABLE is a symbol that occurs somewhere
;;; other than in head position and is not a registered constant, a class name
;;; or a printer atom; its KIND is read off its typings; its NAME is, in order of
;;; preference, its own letter, the Greek letter its name contains (pgam ->
;;; gamma), the last letter of an agent-tagged binder (gouz_ -> z) or the first
;;; letter of a word (rad -> r), then the kind's pool -- the first not yet taken.
(define *proof-reader-rename?* #t)

(define (proof-reader--symbol-occurrences x)
  ;; (non-head-symbols . head-symbols), each once, in order of first occurrence
  (let ((plain '()) (heads '()))
    (let walk ((x x) (head? #f))
      (cond ((symbol? x)
             (if head?
                 (if (not (memq x heads)) (set! heads (cons x heads)))
                 (if (not (memq x plain)) (set! plain (cons x plain)))))
            ((pair? x)
             (walk (car x) #t)
             (for-each (lambda (y) (walk y #f)) (cdr x)))))
    (cons (reverse plain) (reverse heads))))

(define (proof-reader--variable? s)
  (and (symbol? s)
       (not (memq s '(TRUTH FALSITY)))
       (not (number? s))
       (not (hash-table-ref/default *constant-registry* s #f))
       (not (memq s *class-name-constants*))
       (not (assq s *tex-atom-table*))
       (not (assq s *tex-binop-table*))
       (not (assq s *tex-special-table*))))

(define (proof-reader--kind-rank k)
  (case k ((function) 6) ((set) 5) ((structure) 4) ((nat) 3) ((number) 2) (else 1)))

(define (proof-reader--kinds vars formulas)
  ;; hash variable -> kind, from the typings in FORMULAS
  (let ((kinds (make-equal-hash-table)))
    (define (bump! v k)
      (when (memq v vars)
        (let ((old (hash-table-ref/default kinds v 'point)))
          (if (> (proof-reader--kind-rank k) (proof-reader--kind-rank old))
              (hash-table-set! kinds v k)))))
    (define (class-kind c)
      (cond ((pair? c) (case (car c) ((fun) 'function) ((power) 'set) (else #f)))
            ((eq? c 'nn) 'nat)
            ((memq c '(rr zz qq cc ord rr-star rr-pos-star)) 'number)
            ((eq? c 'set) 'set)
            (else #f)))
    ;; a typing counts only where the variable occurs FREE: a cited subset lemma
    ;; landed in the context binds its own a, b, x, and `(subset a b)' under that
    ;; binder said nothing about the proof's endpoint a (it printed as A)
    (let walk ((e formulas) (bound '()))
      (when (pair? e)
        (let ((h (car e)))
          (define (free? v) (and (symbol? v) (not (memq v bound))))
          (cond ((and (eq? h 'in) (= (length e) 3))
                 (let ((k (class-kind (caddr e))))
                   (if (and k (free? (cadr e))) (bump! (cadr e) k))
                   (if (free? (caddr e)) (bump! (caddr e) 'set))))
                ((and (eq? h 'subset) (= (length e) 3))
                 (if (free? (cadr e)) (bump! (cadr e) 'set))
                 (if (free? (caddr e)) (bump! (caddr e) 'set)))
                ((and (symbol? h) (memq h vars) (free? h)) (bump! h 'function))
                ((and (proof-reader--structure-atom? e) (pair? (cdr e)) (free? (cadr e)))
                 (bump! (cadr e) 'structure)))
          (let ((inner (if (and (memq h '(forall forsome iota comp sep vnb-lambda)) (pair? (cdr e)))
                           (let ((v (cadr e)))
                             (append (if (pair? v) (filter symbol? (cdr v)) (list v)) bound))
                           bound)))
            (for-each (lambda (y) (walk y inner)) e)))))
    kinds))

(define proof-reader--greek-roots
  '(("alp" . "\\alpha") ("bet" . "\\beta") ("gam" . "\\gamma") ("del" . "\\delta")
    ("eps" . "\\varepsilon") ("zet" . "\\zeta") ("thet" . "\\theta") ("lam" . "\\lambda")
    ("rho" . "\\rho") ("sig" . "\\sigma") ("tau" . "\\tau") ("phi" . "\\varphi")
    ("psi" . "\\psi") ("omeg" . "\\omega") ("eta" . "\\eta")))
(define (proof-reader--greek-root name)
  (let loop ((rs proof-reader--greek-roots))
    (cond ((null? rs) #f)
          ((string-search-forward (caar rs) name 0) (cdar rs))
          (else (loop (cdr rs))))))
(define (proof-reader--name-pool kind)
  (case kind
    ((function) '("f" "g" "h" "\\varphi" "\\psi" "\\chi" "F" "G" "H"))
    ((set) '("U" "V" "W" "A" "B" "S" "X" "Y" "Z" "C" "D" "E"))
    ((nat) '("n" "m" "k" "i" "j" "l" "p" "q"))
    ((structure) '("s" "t" "m" "r" "q"))
    (else '("x" "y" "z" "a" "b" "c" "t" "s" "r" "u" "v" "w"))))

(define (proof-reader--variable-names claim records)
  ;; -> alist symbol -> TeX string, for the variables of CLAIM and RECORDS
  (if (not *proof-reader-rename?*) '()
      (let* ((formulas (cons claim
                             (apply append (map (lambda (r) (cons (cadr r) (caddr r))) records))))
             (occ (proof-reader--symbol-occurrences formulas))
             (vars (filter proof-reader--variable? (car occ)))
             (kinds (proof-reader--kinds vars formulas))
             ;; what the non-variables print as: no variable may take one of these
             (reserved (map tex--symbol->string
                            (filter (lambda (s) (and (symbol? s) (not (memq s vars))))
                                    (append (car occ) (cdr occ)))))
             (used reserved)
             (out '()))
        (define (free? str) (not (member str used)))
        (define (letter? c) (char-alphabetic? c))
        (for-each
         (lambda (v)
           (let* ((kind (hash-table-ref/default kinds v 'point))
                  (name (symbol->string v))
                  (tagged? (and (> (string-length name) 1)
                                (char=? (string-ref name (- (string-length name) 1)) #\_)))
                  (base (if tagged? (substring name 0 (- (string-length name) 1)) name))
                  (cased (lambda (c) (string (if (eq? kind 'set) (char-upcase c) (char-downcase c)))))
                  (own (and (= (string-length base) 1) (letter? (string-ref base 0))
                            (cased (string-ref base 0))))
                  (greek (and (not own) (> (string-length base) 2) (proof-reader--greek-root base)))
                  (derived (and (not own) (> (string-length base) 0)
                                (let ((c (string-ref base (if tagged? (- (string-length base) 1) 0))))
                                  (and (letter? c) (cased c)))))
                  (candidates (append (if own (list own) '())
                                      (if greek (list greek (string-append greek "'") (string-append greek "''")) '())
                                      (if derived (list derived) '())
                                      (proof-reader--name-pool kind)))
                  (pick (find-first free? candidates)))
             (when pick
               (set! used (cons pick used))
               (set! out (cons (cons v pick) out)))))
         vars)
        (reverse out))))

;; A DEFINITION keeps its own variable names (the user, 2026-12-05, r82): its comment is
;; written against them ("m_1 and m_2 are modules ... tt the map"), and the display
;; renaming had printed IS-LINEAR-MAP(m1, m2, tt) as (m, x, t).  Digits become subscripts
;; as everywhere (m1 -> m_1); a Greek abbreviation prints as the letter (lam -> lambda).
;; An agent's binder, spelled with a trailing underscore, is not a name anyone chose
;; (r83, the user 2026-12-05: "Ba(zst)"): it prints as the last letter of its root, as
;; the display renaming reads it (zst_ -> t, a_ -> a), else as its root.  A name already
;; printed by another symbol of the formula, or picked for an earlier variable, is not
;; reused; the variable then prints as itself.
(define (proof-reader--own-variable-names formulas)
  ;; -> alist symbol -> TeX string, one entry per variable of FORMULAS
  (let* ((occ (proof-reader--symbol-occurrences formulas))
         (vars (filter proof-reader--variable? (car occ)))
         (plain (lambda (s) (fluid-let ((*tex-variable-names* '())) (tex--symbol->string s))))
         (others (map plain (filter (lambda (s) (not (memq s vars))) (append (car occ) (cdr occ))))))
    (let loop ((vs vars) (used others) (out '()))
      (if (null? vs)
          (reverse out)
          (let* ((v (car vs))
                 (name (symbol->string v))
                 (n (string-length name))
                 (tagged? (and (> n 1) (char=? (string-ref name (- n 1)) #\_)))
                 (core (if tagged? (substring name 0 (- n 1)) name))
                 (last (string-ref core (- (string-length core) 1)))
                 (free (lambda (str) (and str (not (member str used)) str)))
                 (pick (or (free (proof-reader--greek-abbrev core))
                           (and tagged? (char-alphabetic? last) (free (string (char-downcase last))))
                           (and tagged? (free (plain (string->symbol core))))
                           (plain v))))
            (loop (cdr vs) (cons pick used) (cons (cons v pick) out)))))))

;; a name that ABBREVIATES a Greek letter's name (lam, eps, alp, sig, thet; with digits,
;; lam1) -> the letter (lambda_1); else #f.  Stricter than `proof-reader--greek-root',
;; which finds a root anywhere (metric -> eta): here the name must be a prefix of the
;; letter's own name and start with the root.
(define (proof-reader--greek-abbrev name)
  (let* ((split (tex--split-trailing-digits name))
         (letters (if split (car split) name))
         (digits (if split (cdr split) "")))
    (let loop ((rs proof-reader--greek-roots))
      (cond ((null? rs) #f)
            ((let* ((root (caar rs))
                    (tex (cdar rs))
                    (full (let ((s (substring tex 1 (string-length tex))))   ; drop the backslash
                            (if (string-prefix? "var" s) (substring s 3 (string-length s)) s))))
               (and (string-prefix? root letters)
                    (string-prefix? letters full)))
             (string-append (cdar rs) (if (string=? digits "") "" (string-append "_{" digits "}"))))
            (else (loop (cdr rs)))))))

;; The step lists (the user, 2026-11-15): labels FLUSH LEFT in a box as wide as the widest
;; step range of this proof, so every row's text starts at one indent; a claim's block is one
;; label column further in.  enumitem's default (labels flush right in a 2.8em box) staggered
;; the labels and, past the box, the text.
(define proof-reader--steplist-open
  "  \\begin{itemize}[align=left, labelindent=0pt, labelwidth=\\vnbstepw, labelsep=0.8em, leftmargin=!, itemsep=4pt, parsep=1pt]\n")

(define (proof-reader--steplist-width setup groups)
  (let* ((hi (if (pair? setup) (apply max (map ir-idx setup)) 0))
         (labels (append (cond ((< hi 1) '()) ((= hi 1) (list "1"))
                               (else (list (string-append "1--" (number->string hi)))))
                         (map proof-reader--range groups)))
         (widest (fold-left (lambda (w l) (if (> (string-length l) (string-length w)) l w)) "0" labels)))
    (string-append "\\ifdefined\\vnbstepw\\else\\newlength{\\vnbstepw}\\fi"
                   "\\settowidth{\\vnbstepw}{\\textbf{" widest "}}%\n")))

(define (proof-reader--body name)
  (let* ((records (proof-reader--derename (proof-reader--records name)))
         (claim   (cadr (car records)))            ; sp record's goal
         (guards  (begin (set! *proof-reader-claim-guards* (proof-reader--claim-guards claim)) #t))
         (indexed0 (proof-reader--collapse-em (proof-reader--index records)))
         ;; disjunction eliminations: one indented block per case (READER-CASES)
         (splits  (proof-reader--or-splits indexed0))
         (cases   (proof-reader--case-list splits))      ; (k disjunct s e n)
         (case-ends (map cadddr cases))
         ;; the goal each split's cases prove (the goal after its last `ai'): a row
         ;; closing it closes its case, not a side condition, though it is an IN
         (case-goals (map (lambda (sp)
                            (let ((ir (find-first (lambda (ir) (= (ir-idx ir) (cadr sp))) indexed0)))
                              (and ir (cadr (ir-rec ir)))))
                          splits))
         (indexed (proof-reader--collapse-or indexed0 splits))
         (ht      (proof-reader--annotate indexed))
         (claims  (proof-reader--claims indexed))
         (grp     (if (null? splits)
                      (proof-reader--group indexed (filter (lambda (x) x) (map cadddr claims)))
                      (proof-reader--group indexed
                                           (append (filter (lambda (x) x) (map cadddr claims))
                                                   (map cadr splits) case-ends)
                                           case-ends)))
         (setup   (car grp))
         (groups  (cdr grp))
         ;; setup sequent = state just before the first content step = the last
         ;; record in `setup' (or the sp record if setup is only sp).
         (setup-last (if (pair? setup) (ir-rec (car (last-pair setup))) (car records)))
         (setup-asms (caddr setup-last))
         (setup-goal (cadr setup-last))
         (setup-range (if (pair? setup) (proof-reader--range setup) "0"))
         (opened  '()))                     ; claims whose proof is an indented block now open
   (fluid-let ((*tex-variable-names* (proof-reader--variable-names claim records))
               (*proof-reader-first-seen* (proof-reader--first-seen-table indexed ht))
               (*proof-reader-seen-all* (proof-reader--seen-all-table indexed ht))
               ;; a case's steps are a scope too: what case 1 obtained is not in force in case 2
               (*proof-reader-scope-claims* (append claims
                                                    (map (lambda (c) (list (caddr c) 'case #f (cadddr c))) cases)))
               (*proof-reader-cur* #f)
               (*proof-reader-setup-hi* (if (pair? setup) (apply max (map ir-idx setup)) 0)))
    (apply string-append
     (proof-reader--stmt-open name) "\n"
     (proof-reader--statement claim)
     "\n" (proof-reader--stmt-close name) "\n\n"
     (if *proof-reader-with-types* (implied-types-tex claim) "")
     (proof-reader--outline claims indexed)
     "\\begin{proof}\n"
     "{\\small\\emph{The numbers in the margin are step numbers of the full proof "
     "(\\texttt{proof-tex}); a range such as 13--15 is several steps shown as one row.  "
     (if (null? cases)
         "A claim is proved by the indented rows under it.}}\\par\\smallskip\n"
         "A claim, and each case of a case split, is proved by the indented rows under it.}}\\par\\smallskip\n")
     (proof-reader--steplist-width setup groups)
     proof-reader--steplist-open
     ;; the setup steps (di / ai / wk / keep before the first content step) are not shown
     ;; one by one; their row says so, so the first number in the margin is not a puzzle
     ;; (the user, 2026-10-15: "the first number (9) ... is a little confusing").
     (let ((hi (if (pair? setup) (apply max (map ir-idx setup)) 0)))
       (cond ((< hi 1) "")
             ((= hi 1) "  \\item[\\textbf{1}] Step 1 takes the proposition apart: it introduces the variables and hypotheses of the statement.\n")
             (else (string-append "  \\item[\\textbf{1--" (number->string hi) "}] Steps 1--" (number->string hi)
                                  " take the proposition apart: they introduce the variables and hypotheses of the statement and are not shown one by one.\n"))))
     (append
      ;; walk groups, threading the pre-goal / pre-asms (the setup sequent seeds
      ;; it) and, for an `ni' proof, the induction variable + branch phase so we
      ;; can insert "Base case" / "Inductive step" sub-headers.  Branch signal:
      ;; the base leaf proves P(0) (indvar not free); the step leaf proves
      ;; P(n)=>P(n+1) (indvar free again).  See proof-reader--gloss for the ni row.
      (let loop ((gs groups) (pre-goal setup-goal) (pre-asms setup-asms)
                 (indvar #f) (phase 'none) (csplits '()) (rows '()))
        (if (null? gs)
            ;; a claim whose block is still open (its end fell inside a merged row): close it
            (reverse (cons (apply string-append (map (lambda (c) "  \\end{itemize}\n") opened)) rows))
            (let* ((g (car gs))
                   (_cur (begin (set! *proof-reader-cur* (apply max (map ir-idx g))) #t))
                   ;; the case whose steps begin with this row: its header opens a block,
                   ;; and its disjunct is in force from the start (no "Hence" for it)
                   (case-here (and (pair? cases)
                                   (find-first (lambda (c) (= (+ (caddr c) 1) (apply min (map ir-idx g)))) cases)))
                   (pre-asms (if (and case-here (not (member (cadr case-here) pre-asms)))
                                 (cons (cadr case-here) pre-asms)
                                 pre-asms))
                   (case-open
                    (if case-here
                        (let ((lo (+ (caddr case-here) 1)) (hi (cadddr case-here)))
                          (string-append
                           "  \\item[] \\textbf{Case " (number->string (car case-here)) "}"
                           (if (= lo hi)
                               (string-append " (step " (number->string lo) ")")
                               (string-append " (steps " (number->string lo) "--" (number->string hi) ")"))
                           ":" (proof-reader--display (cadr case-here)) "\n"
                           proof-reader--steplist-open))
                        ""))
                   (primary (proof-reader--group-primary g))
                   (main    (and primary (ir-rec primary)))
                   (kind    (and primary (proof-reader--kind primary ht)))
                   (closer  (and primary (proof-reader--group-closer g primary)))
                   ;; an inst/inst+ content group (possibly a merged run) -> show
                   ;; only the final peeled instance, not each half-peeled form.
                   (inst-run? (and main (memq (car (car main)) '(inst inst+))
                                   (not (eq? kind 'typing))))
                   ;; the goal just before the primary, NOT the group's entry goal
                   (main-pre-goal (if primary
                                      (proof-reader--goal-before g primary pre-goal)
                                      pre-goal))
                   (idxs    (map ir-idx g))
                   (claim-here (and primary (proof-reader--claim-at claims (ir-idx primary))))
                   (ending  (proof-reader--claims-ending claims idxs))
                   ;; a claim whose proof is in later rows opens an indented block
                   (opens?  (and claim-here (cadddr claim-here) (not (memv (cadddr claim-here) idxs))))
                   (gloss   (cond ((eq? kind 'typing) (proof-reader--typing-row g ht))
                                  (inst-run? (proof-reader--inst-row g ht))
                                  (claim-here
                                   (let ((lo (+ (car claim-here) 1)) (hi (cadddr claim-here)))
                                     (string-append
                                      "\\hypertarget{" (proof-reader--claim-anchor claim-here) "}{\\textbf{Claim " (number->string (cadr claim-here)) "}}"
                                      (cond ((not opens?) "")
                                            ((= lo hi) (string-append " (proved in step " (number->string lo) ")"))
                                            (else (string-append " (proved in steps " (number->string lo)
                                                                 "--" (number->string hi) ")")))
                                      ":" (proof-reader--display (caddr claim-here)))))
                                  (main (proof-reader--gloss main main-pre-goal pre-asms))
                                  ;; a case closed by a structural step alone (`ai' on NOT P with P,
                                  ;; the case's hypothesis, in context): say so, not an empty row
                                  ((and (pair? cases) (find-first (lambda (c) (memv (cadddr c) idxs)) cases))
                                   (proof-reader--structural-close-text g))
                                  (else "")))
                   ;; What a merged closer closed depends on what it followed: a
                   ;; `cut' opens a SIDE goal and the steps after it prove that,
                   ;; and a typing row is a side condition; anything else and the
                   ;; closer closed the branch's own goal.  Saying "(closes)" for
                   ;; both read as though the auxiliary claim closed the theorem.
                   (side?   (and closer (proof-reader--side-closer? g closer indexed setup-goal)
                                 (not (member (proof-reader--closed-goal g closer main-pre-goal)
                                              (filter (lambda (x) x) case-goals)))))
                   (by-ass? (and closer (eq? (proof-reader--tac closer) 'ass)))
                   ;; WHAT closed it: the oracle or rule, by name (notes-62, 2026-10-07:
                   ;; "(the claim is established)" said nothing about how; the user asked
                   ;; for the oracle, not the hypotheses it used).
                   (how     (and closer (proof-reader--closer-how closer)))
                   ;; the claims this row finishes, named (not "the claim"); a claim
                   ;; stated and closed in this same row needs no name
                   (named   (filter (lambda (c) (not (eq? c claim-here))) ending))
                   (closed  (and closer (proof-reader--closed-goal g closer main-pre-goal)))
                   ;; what the row's main step introduced: an `ass' closer may have
                   ;; picked one conjunct of it (proof-reader--ass-text)
                   (news    (if main (proof-reader--new-asms pre-asms (caddr main)) '()))
                   ;; the gloss displays what the main step introduced (a typing run,
                   ;; an unfold, a citation, an instance): "This is the goal" can point at it
                   (shown?  (or (eq? kind 'typing) inst-run?
                                (and main (memq (car (car main)) '(mac-h fact ta inst inst+ lam-b-h detach! detach)))))
                   ;; the named claim that IS the closed goal: the closing sentence
                   ;; names it, so "This proves" is not said of it a second time
                   (own     (and closed (find-first (lambda (c) (equal? (caddr c) closed)) named)))
                   (close-txt (cond ((pair? named)
                                     (let* ((says? (not (or (not closer) (memq claim-here ending))))
                                            (rest (if (and says? own)
                                                      (filter (lambda (c) (not (eq? c own))) named)
                                                      named)))
                                       (string-append
                                         ;; the closer is named only when it is the one that closed
                                         ;; the claim (not a claim stated and closed in this row)
                                         (if says?
                                             (string-append "  "
                                               (if by-ass?
                                                   (proof-reader--ass-text "goal" closed own news (and main (cadr main)) claims idxs shown?)
                                                   (string-append (proof-reader--closed-subject closed named "The goal")
                                                                  " is established" how ".")))
                                             "")
                                         (if (pair? rest)
                                             (string-append "  This proves " (proof-reader--claims-text rest) ".")
                                             ""))))
                                    ((not closer) "")
                                    ;; a claim stated in this row is named; otherwise what was
                                    ;; closed is a side condition a tactic posted (a typing)
                                    ;; a claim stated and closed in this row: a conjunction whose
                                    ;; conjuncts are all hypotheses says so; otherwise as any `ass'
                                    (side? (if by-ass?
                                               (string-append "  "
                                                 (let ((cf (and claim-here (caddr claim-here))))
                                                   (if (and cf (pair? cf) (eq? (car cf) 'AND)
                                                            (proof-reader--all? (lambda (c) (member c pre-asms))
                                                                                (proof-reader--conjuncts cf)))
                                                       (if (= (length (proof-reader--conjuncts cf)) 2)
                                                           "Both conjuncts are hypotheses."
                                                           "Each conjunct is a hypothesis.")
                                                       (proof-reader--ass-text "side condition" closed
                                                         (or claim-here (and closed (find-first (lambda (c) (equal? (caddr c) closed)) claims)))
                                                         news (and main (cadr main)) claims idxs shown?))))
                                               (string-append "  \\emph{(" (if claim-here "the claim" "the side condition")
                                                              " is established" how ")}")))
                                    (by-ass? (string-append "  " (proof-reader--ass-text "goal" closed
                                                                  (and closed (find-first (lambda (c) (equal? (caddr c) closed)) claims))
                                                                  news (and main (cadr main)) claims idxs shown?)))
                                    (else (string-append "  \\emph{(closes" how ")}"))))
                   (is-ni   (and main (eq? (car (car main)) 'ni)))
                   (new-indvar (if is-ni
                                   (and (pair? pre-goal) (eq? (car pre-goal) 'FORALL) (cadr pre-goal))
                                   indvar))
                   (ggoal   (or (and main (cadr main)) pre-goal))
                   (this-step? (and indvar (memq indvar (free-vars ggoal))))
                   ;; header + phase transition (only for an ni proof, after the ni row)
                   (hdr+phase
                    (cond (is-ni (cons "" 'await-base))
                          ((eq? phase 'await-base)
                           (if this-step?
                               (cons (proof-reader--branch-hdr indvar 'step) 'step)
                               (cons (proof-reader--branch-hdr indvar 'base) 'base)))
                          ((and (eq? phase 'base) this-step?)
                           (cons (proof-reader--branch-hdr indvar 'step) 'step))
                          (else (cons "" phase))))
                   (ch+cs   (proof-reader--case-hdr csplits main (and main (caddr main))))
                   (cases-ending (filter (lambda (c) (memv (cadddr c) (map ir-idx g))) cases))
                   (row (string-append
                         case-open
                         (car hdr+phase)
                         (car ch+cs)
                         "  \\item[\\textbf{" (proof-reader--range g) "}] "
                         (proof-reader--suppose-prefix g primary pre-asms setup-asms indvar)
                         gloss close-txt "\n"
                         ;; close the blocks of the claims proved here, then open this claim's
                         (if (null? cases-ending)
                             (apply string-append
                                    (map (lambda (c) (if (memq c opened) "  \\end{itemize}\n" "")) named))
                             ;; with cases ending here too: innermost block first (the later start)
                             (apply string-append
                                    (map (lambda (x) "  \\end{itemize}\n")
                                         (sort (append (map car (filter (lambda (c) (memq c opened)) named))
                                                       (map caddr cases-ending))
                                               >))))
                         (if opens? proof-reader--steplist-open "")))
                   (opened! (begin (set! opened (filter (lambda (c) (not (memq c named))) opened))
                             (if opens? (set! opened (cons claim-here opened)))))
                   ;; thread the state AFTER the whole group (its last record),
                   ;; not the first content record -- so a merged run (inst/typing)
                   ;; hands the next step its true post-run goal/asms.
                   (last-state (ir-rec (car (last-pair g))))
                   (new-goal (cadr last-state))
                   (new-asms (caddr last-state)))
              (loop (cdr gs) new-goal new-asms new-indvar (cdr hdr+phase)
                    (cdr ch+cs) (cons row rows)))))
      (list "\\end{itemize}\n\\end{proof}\n"))))))

;;; --- with-defs: the definitions behind the statement ----------------------
;;; (the user, 2026-10-05: "an option `with-defs' that prefixes the statement with
;;; the relevant definitions, e.g. what is Inf(NN)").  A head of the statement is
;;; DEFINED when `def-predicate' / `def-constant' registered it (its defining
;;; axioms are in `library-definitions') or `def-functoid' did (`*functoid-registry*',
;;; a parameter list and a body; view functors excluded as DEFINITIONS.md excludes
;;; them).  Primitive heads (IN, SUBSET, FUN, succ, ...) and structure predicates
;;; and accessors have no entry here and are passed over.  Depth 1 = the heads of
;;; the statement, in order of first occurrence; depth 2 adds the defined heads of
;;; those definitions, and so on.  The block is independent of the proof: it is
;;; printed for a certified theorem too.
(define *proof-reader-with-defs* #f)        ; #f, or the depth (1 = the statement's heads)
(define *proof-reader-with-types* #f)       ; #t: a "Types of the variables" paragraph under the
                                            ; proposition (implied-types-tex, statement-types.scm)

(define (proof-reader--heads e)
  ;; the applied heads of E, each once, in order of first occurrence
  (let ((acc '()))
    (let walk ((e e))
      (when (pair? e)
        (when (and (symbol? (car e)) (not (memq (car e) acc)))
          (set! acc (cons (car e) acc)))
        ;; a DEFINED CONSTANT in argument position (cc-ms, cc-normed-field) is a head
        ;; too: it has a definition the reader may not know (the user, 2026-12-03)
        (for-each (lambda (x) (when (and (symbol? x) (not (memq x acc))
                                          (assq x (library-definitions *library*)))
                                (set! acc (cons x acc))))
                  (cdr e))
        (for-each walk (cdr e))))
    (reverse acc)))

(define (proof-reader--structure-of-head h ctx)
  ;; -> (NAME . shape|definitional) when H is IS-NAME, or an accessor of the
  ;; declared structure NAME; else #f.  An accessor (pts, dist) is a slot of
  ;; SEVERAL structures: it names NAME only when IS-NAME is among the heads in
  ;; CTX (the statement's and its definitions'), or when it has one owner.
  (let* ((str (symbol->string h))
         (base (and (> (string-length str) 3) (string-ci=? (substring str 0 3) "is-")
                    (string->symbol (substring str 3 (string-length str))))))
    (cond ((and base (lookup-structure base)) (cons base 'shape))
          ((and base (lookup-definitional-structure base)) (cons base 'definitional))
          (else (let* ((owners (filter
                                (lambda (n)
                                  (let ((sd (hash-table-ref/default *structure-table* n #f)))
                                    (and sd (assq h (structure-def-slots sd)))))
                                (hash-table-keys *structure-table*)))
                       (named (filter (lambda (n) (memq (symbol-append 'IS- n) ctx)) owners)))
                  (cond ((= (length named) 1) (cons (car named) 'shape))
                        ((and (null? named) (= (length owners) 1)) (cons (car owners) 'shape))
                        (else #f)))))))

(define (proof-reader--structure-law name kind)
  ;; the characteristic law, as describe-structure finds it; #f when none is stored
  (hash-table-ref/default *theorem-table*
                          (if (eq? kind 'shape)
                              (symbol-append 'IS- name)
                              (string->symbol (string-append "is-" (string-downcase (symbol->string name)) "-def")))
                          #f))

(define (proof-reader--definition-of h #!optional ctx)
  ;; -> (axioms (NAME . FORMULA) ...) | (functoid PARAMS BODY) | (structure NAME KIND) | #f
  (let ((e (assq h (library-definitions *library*)))
        (ctx (if (default-object? ctx) '() ctx)))
    (cond (e (cons 'axioms (cdr e)))
          ((and (not (lookup-view-as h)) (hash-table-ref/default *functoid-registry* h #f))
           => (lambda (reg) (list 'functoid (car reg) (cadr reg))))
          ((proof-reader--structure-of-head h ctx)
           => (lambda (st) (list 'structure (car st) (cdr st))))
          (else #f))))

;; the applied heads inside a definition (what depth + 1 looks at)
(define (proof-reader--def-heads def)
  (case (car def)
    ((functoid) (proof-reader--heads (caddr def)))
    ((structure)
     (let ((law (proof-reader--structure-law (cadr def) (caddr def))))
       (if law (proof-reader--heads law) '())))
    (else (apply append (map (lambda (ax) (proof-reader--heads (cdr ax))) (cdr def))))))

(define (proof-reader--defined-heads claim depth)
  ;; the defined heads of CLAIM to the given depth, with their definitions
  (let loop ((frontier (proof-reader--heads claim)) (depth depth) (seen '()) (out '()))
    (if (or (null? frontier) (< depth 1))
        (reverse out)
        (let* ((new (let loop ((hs frontier) (acc '()))      ; unseen, each once
                      (cond ((null? hs) (reverse acc))
                            ((or (memq (car hs) seen) (memq (car hs) acc)) (loop (cdr hs) acc))
                            (else (loop (cdr hs) (cons (car hs) acc))))))
               ;; the heads an accessor's owner is looked for among: this round's
               ;; heads plus those of this round's (non-structure) definitions
               (ctx (append new
                            (apply append
                                   (map (lambda (h)
                                          (let ((d (proof-reader--definition-of h)))
                                            (if (and d (not (eq? (car d) 'structure)))
                                                (proof-reader--def-heads d) '())))
                                        new))))
               (defs (let loop ((hs new) (structs (map cadr (filter (lambda (d) (eq? (car (cdr d)) 'structure)) out))) (acc '()))
                       (if (null? hs) (reverse acc)
                           (let ((def (proof-reader--definition-of (car hs) ctx)))
                             (cond ((not def) (loop (cdr hs) structs acc))
                                   ((eq? (car def) 'structure)
                                    (if (memq (cadr def) structs)
                                        (loop (cdr hs) structs acc)
                                        (loop (cdr hs) (cons (cadr def) structs) (cons (cons (cadr def) def) acc))))
                                   (else (loop (cdr hs) structs (cons (cons (car hs) def) acc))))))))
               (next (apply append (map (lambda (d) (proof-reader--def-heads (cdr d))) defs))))
          (loop next (- depth 1) (append new seen) (append (reverse defs) out))))))

(define (proof-reader--slot-tex slot)
  ;; one component of a declared structure, as describe-structure--slot-line says it
  (let* ((nm (car slot)) (kind (cadr slot)) (extra (cddr slot))
         (app (lambda () (string-append "$" (expr->tex (list nm 's)) "$"))))
    (case kind
      ((carrier)  (string-append (app) ", the underlying set"))
      ((op)       (string-append (app) "$ : " (tex--set->tex (car extra)) " \\to " (tex--set->tex (cadr extra)) "$"))
      ((constant) (string-append (app) "$ \\in " (expr->tex (car extra)) "$, a distinguished element"))
      ((substructure) (string-append (app) ", a " (string-downcase (symbol->string (car extra)))))
      ((family)   (string-append (app) ", a family of subsets of $" (expr->tex (list (car extra) 's)) "$"))
      ((family-fun) (string-append (app) ", a function on the family $" (expr->tex (list (car extra) 's))
                                   "$ into $" (expr->tex (cadr extra)) "$"))
      ((relation) (string-append (app) ", a relation on $" (expr->tex (list (car extra) 's)) "$"))
      (else (app)))))

;; The ITEMIZED entry of a declared structure (the user, 2026-10-08: the book's
;; one-sentence entry gave no way to see which clause of the `declare-structure'
;; form each printed component came from, nor which conjuncts of the
;; characteristic law were the typings of the components and which the laws).
;; Read off the stored IS-X law itself, so nothing is said that the law does not
;; say: its conjuncts are sorted into the length condition, the conjuncts that
;; type or fix ONE component (an IN / = / == / SUBSET with the accessor term on
;; the left, or a one-argument predicate of it, e.g. a substructure's IS-Y), and
;; the rest, the laws.  Every conjunct is printed exactly once.  #f when the law
;; is not of the shape (FORALL s (IFF (IS-X s) <conjunction>)), and the caller
;; then writes the old sentence.
(define *proof-reader-slot-kind-words*
  '((carrier      "carrier"           "carriers")
    (op           "operation"         "op")
    (constant     "constant"          "constant")
    (derived      "derived carrier, fixed by the other components" "derived")
    (substructure "substructure"      "substructure")
    (family       "family of subsets" "family")
    (family-fun   "function on a family" "family-fun")
    (relation     "relation"          "relation")))

(define (proof-reader--structure-items sd law noun article)
  (let* ((body (and (pair? law) (eq? (car law) 'forall) (pair? (cddr law)) (caddr law)))
         (v (and body (let ((b (cadr law))) (cond ((symbol? b) b)
                                                  ((and (pair? b) (null? (cdr b)) (symbol? (car b))) (car b))
                                                  (#t #f)))))
         (iff (and v (pair? body) (eq? (car body) 'iff) body))
         (rhs (and iff (equal? (cadr iff) (list (symbol-append 'is- (structure-def-name sd)) v))
                   (caddr iff))))
    (and rhs
         (let* ((conjs (let flat ((e rhs))
                         (if (and (pair? e) (eq? (car e) 'and)) (append-map flat (cdr e)) (list e))))
                (length-c (find (lambda (c) (and (pair? c) (memq (car c) '(= ==)) (= (length c) 3)
                                                 (equal? (cadr c) (list 'length v))))
                                conjs))
                ;; the SETHOOD conjunct build-is-axiom writes last (W1I, 2026-11-06): the
                ;; structure itself is a set.  Neither a component typing nor a law.
                (set-c (find (lambda (c) (equal? c (list 'in v 'set))) conjs))
                (slots (structure-def-slots sd))
                ;; what build-is-axiom (structures.scm) writes for a slot: its FIRST
                ;; membership (or, for a substructure, the one-argument IS-Y of it),
                ;; and for a derived carrier also the equation fixing it.  A later
                ;; membership of the same accessor is a LAW (TOP-SPACE: pts(s) is open).
                (owned (map (lambda (slot)
                              (let* ((acc (list (car slot) v))
                                     (typing (find (lambda (c)
                                                     (and (pair? c)
                                                          (or (and (eq? (car c) 'in) (= (length c) 3)
                                                                   (equal? (cadr c) acc))
                                                              (and (eq? (cadr slot) 'substructure)
                                                                   (= (length c) 2) (equal? (cadr c) acc)))))
                                                   conjs))
                                     (fix (and (eq? (cadr slot) 'derived)
                                               (find (lambda (c) (and (pair? c) (memq (car c) '(= ==))
                                                                      (= (length c) 3) (equal? (cadr c) acc)))
                                                     conjs))))
                                (filter (lambda (c) c) (list typing fix))))
                            slots))
                (laws (filter (lambda (c) (and (not (eq? c length-c))
                                               (not (eq? c set-c))
                                               (not (proof-reader--any (lambda (l) (memq c l)) owned))))
                              conjs))
                (tm (lambda (e) (string-trim-left (proof-reader--inline-item (expr->tex-top e) e))))
                (is-x (list (symbol-append 'is- (structure-def-name sd)) v)))
           (string-append
            ;; the LEAD (notes-64, 2026-10-12): "A metric space $s$ is a 2-tuple whose
            ;; components are listed below.", or the structure's `structure-doc!' string
            (or (structure-doc (structure-def-name sd))
                (string-append
                 article noun " " (tm v) " is "
                 (proof-reader--tuple-words (and length-c (caddr length-c)) tm)
                 " whose components are listed below."))
            "\\par\n\\begin{enumerate}[nosep]\n"
            (apply string-append
                   (map (lambda (slot cs)
                          (let ((ix (hash-table-ref/default *accessor-index* (car slot) #f))
                                (kw (assq (cadr slot) *proof-reader-slot-kind-words*)))
                            (string-append
                             "\\item "
                             (if ix
                                 (tm (list '= (list (car slot) v) (list 'nth (car ix) v)))
                                 (tm (list (car slot) v)))
                             (let ((w (if kw (cadr kw) (symbol->string (cadr slot)))))
                               (string-append (if (memv (string-ref w 0) '(#\a #\e #\i #\o #\u)) ", an " ", a ") w))
                             (if kw (string-append " (\\texttt{" (caddr kw) "})") "")
                             (if (pair? cs)
                                 (string-append ":" (proof-tex--join (map proof-reader--display cs) " and"))
                                 "")
                             ".\n")))
                        slots owned))
            "\\end{enumerate}\n"
            (if (pair? laws)
                (string-append
                 "The laws (the \\texttt{property} and \\texttt{law} clauses):\n\\begin{itemize}[nosep]\n"
                 (apply string-append
                        (map (lambda (c) (string-append "\\item" (proof-reader--law-item c) "\n")) laws))
                 "\\end{itemize}\n")
                "")
            "The characteristic law (the axiom \\texttt{"
            (proof-tex--escape-tt (string-downcase (symbol->string (car is-x))))
            "}): " (tm is-x) " holds if and only if "
            (if length-c (string-append (tm length-c) ", ") "")
            "every component has the typing listed with it"
            (if (pair? laws) (if set-c ", every law holds" ", and every law holds") "")
            (if set-c (string-append (if (pair? laws) ", and " " and ") (tm set-c)
                                     " (the structure is a set)") "")
            ".\n")))))

;; "a 2-tuple", "an 8-tuple", "a tuple of length $n$", "a tuple" (the user prefers
;; n-tuple, notes-64).
(define (proof-reader--tuple-words len tm)
  (cond ((and (exact-nonnegative-integer? len) (> len 0))
         (string-append (if (or (= len 8) (= len 11) (= len 18) (<= 80 len 89)) "an " "a ")
                        (number->string len) "-tuple"))
        (len (string-append "a tuple of length " (tm len)))
        (#t "a tuple")))

;; The `def-comments!' of NAMES (operators.scm), each once, as one small paragraph.
(define (proof-reader--comments-tex names)
  (let loop ((ns names) (seen '()) (acc '()))
    (cond ((null? ns)
           (if (null? acc) ""
               (string-append "\\par\\noindent{\\small\\textit{Comment.} "
                              (proof-tex--join (reverse acc) " ") "}\\par\n")))
          ((or (not (symbol? (car ns))) (memq (car ns) seen)) (loop (cdr ns) seen acc))
          (#t (let ((c (definition-comments (car ns))))
                (loop (cdr ns) (cons (car ns) seen)
                      (if c (cons (proof-tex--join c " ") acc) acc)))))))

;; one law as an itemize entry: inline up to a wider ruler than the running text's
;; (an item has the line to itself), else displayed -- a display right after \item
;; leaves an empty bullet line, so the ruler is generous.
(define *proof-reader-item-width* 90)
(define (proof-reader--law-item c)
  (if (<= (tex--width c) *proof-reader-item-width*)
      (proof-reader--inline-item (expr->tex-top c) c)
      (proof-reader--display c)))

;; A REFINEMENT (`same-shape-as'): its law is (FORALL s (IFF (IS-X s) (AND (IS-PARENT s)
;; extra ...))).  Itemized the same way: the parent named, the extra laws listed.
;; #f when the law is not of that shape (the caller writes the old paragraph).
(define (proof-reader--refinement-items name parent law noun article noun-of)
  (let* ((body (and (pair? law) (eq? (car law) 'forall) (pair? (cddr law)) (caddr law)))
         (v (and body (let ((b (cadr law))) (cond ((symbol? b) b)
                                                  ((and (pair? b) (null? (cdr b)) (symbol? (car b))) (car b))
                                                  (#t #f)))))
         (rhs (and v (pair? body) (eq? (car body) 'iff)
                   (equal? (cadr body) (list (symbol-append 'is- name) v))
                   (caddr body)))
         (conjs (and rhs (let flat ((e rhs))
                           (if (and (pair? e) (eq? (car e) 'and)) (append-map flat (cdr e)) (list e)))))
         (pc (list (symbol-append 'is- parent) v)))
    (and conjs (member pc conjs)
         (let ((extra (filter (lambda (c) (not (equal? c pc))) conjs))
               (tm (lambda (e) (string-trim-left (proof-reader--inline-item (expr->tex-top e) e))))
               (pnoun (noun-of parent)))
           (string-append
            article noun " " (tm v) " is " (proof-reader--a-an pnoun) " " pnoun
            " (a refinement: the same components, see the "
            "definition of \\texttt{" (proof-tex--escape-tt (string-downcase (symbol->string parent))) "})"
            (if (pair? extra)
                (string-append
                 " that satisfies in addition the laws:\n\\begin{itemize}[nosep]\n"
                 (apply string-append
                        (map (lambda (c) (string-append "\\item" (proof-reader--law-item c) "\n")) extra))
                 "\\end{itemize}\n")
                ".\\par\n")
            "The characteristic law: " (tm (list (symbol-append 'is- name) v))
            " holds if and only if " (tm pc)
            (if (pair? extra) " and every law above holds" "") ".\n")))))

;; `any' of sequents.scm returns #t, not the value; this one is only a test.
(define (proof-reader--any pred l) (and (pair? l) (or (pred (car l)) (proof-reader--any pred (cdr l)))))

;; "a" or "an" before NOUN (lowercase): by the first letter, except the words that begin with a
;; vowel letter and a consonant sound -- "a Euclidean ring", "a unital Banach algebra", "a one-point
;; set" (SLINK round 2, 2026-12-24: the refinement blocks printed "An euclidean ring ... is a integral
;; domain"; the parent's article was a constant "a").
(define *proof-reader-consonant-sound-prefixes* '("eu" "uni" "us" "one"))
(define (proof-reader--a-an noun)
  (let ((w (string-downcase noun)))
    (if (and (> (string-length w) 0)
             (memv (string-ref w 0) '(#\a #\e #\i #\o #\u))
             (not (proof-reader--any (lambda (p) (string-prefix? p w))
                                     *proof-reader-consonant-sound-prefixes*)))
        "an"
        "a")))

(define (proof-reader--structure-tex name kind)
  (let* ((sd (if (eq? kind 'shape) (lookup-structure name)
                 (let ((dsd (lookup-definitional-structure name)))
                   (and dsd (find-shape-structure (definitional-structure-parent dsd))))))
         (law (proof-reader--structure-law name kind))
         (noun-of (lambda (sym)                 ; METRIC-SPACE -> "metric space"
                    (list->string (map (lambda (c) (if (char=? c #\-) #\space c))
                                       (string->list (string-downcase (symbol->string sym)))))))
         (noun (noun-of name))
         (article (if (string=? (proof-reader--a-an noun) "an") "An " "A ")))
    (or
     (and (eq? kind 'shape) sd law (proof-reader--structure-items sd law noun article))
     (and (not (eq? kind 'shape)) law
          (proof-reader--refinement-items
           name (definitional-structure-parent (lookup-definitional-structure name))
           law noun article noun-of))
     (string-append
     (if (eq? kind 'shape)
         (string-append article noun " $s$ is a structure with components ")
         (string-append article noun " is "
                        (let ((pn (noun-of (definitional-structure-parent (lookup-definitional-structure name)))))
                          (string-append (proof-reader--a-an pn) " " pn))
                        " (a refinement; the components are those of the parent): "))
     (if sd (proof-tex--join (map proof-reader--slot-tex (structure-def-slots sd)) "; ") "")
     ;; the accessors ARE projections (the user's question, 2026-10-08): each slot name is a
     ;; global constant with the definitional rewrite name(s) -> nth(k, s) for ANY s, k the
     ;; slot's 1-based index (structures.scm, install-accessor-macete!); say so with the k.
     (if sd
         (let ((eqs (filter (lambda (x) x)
                            (map (lambda (slot)
                                   (let ((ix (hash-table-ref/default *accessor-index* (car slot) #f)))
                                     (and ix
                                          (string-append "$" (expr->tex (list (car slot) 's)) " = "
                                                         (expr->tex (list 'NTH (car ix) 's)) "$"))))
                                 (structure-def-slots sd)))))
           (if (pair? eqs)
               (string-append ".\\par The components are the projections of $s$, defined for any $s$ as a tuple: "
                              (proof-tex--join eqs ", "))
               ""))
         "")
     (if law
         (string-append ".\\par The characteristic law: " (proof-reader--statement law))
         ".\n")))))

(define (proof-reader--definition-tex d)
  (let ((h (car d)) (def (cdr d)))
    (if (eq? (car def) 'structure)
        (string-append
         "\\par\\medskip\\noindent" (proof-reader--number-head "Structure definition" (list (cadr def) h))
         " (\\texttt{" (proof-tex--escape-tt (symbol->string (cadr def))) "}).\\;"
         (proof-reader--structure-tex (cadr def) (caddr def))
         (proof-reader--comments-tex (list (cadr def))) "\n")
        (proof-reader--definition-tex-1 h def))))
(define (proof-reader--definition-tex-1 h def)
  (let ((h h) (def def))                         ; (the let the original body closed with)
    (string-append
     ;; each definition its own paragraph (notes-64): the library book prints these back
     ;; to back, and without the \\par they ran together
     "\\par\\medskip\\noindent"
     (proof-reader--number-head "Definition" (cons h (if (eq? (car def) 'functoid) '() (map car (cdr def)))))
     " (\\texttt{" (proof-tex--escape-tt (symbol->string h)) "}).\\;"
     (if (eq? (car def) 'functoid)
         ;; name(params) := body, as DEFINITIONS.md writes a functoid
         ;; the body on its own display, row-broken like any statement (a
         ;; one-line \fit of CARD's IOTA body still ran off the page)
         (fluid-let ((*tex-variable-names*
                      (proof-reader--own-variable-names (list (cons h (cadr def)) (caddr def)))))
           ;; both sides of the := print as the two sides of one equation (BOLDSPACE)
           (tex--with-space-forms (list '= (cons h (cadr def)) (caddr def))
             (lambda ()
               (string-append "$" (expr->tex (cons h (cadr def))) " :=$"
                              (proof-reader--display (caddr def))))))
         ;; the defining axiom(s), read as a statement is
         ;; one defining axiom per line (reduce has several: notes-64)
         ;; notes-71 (1): each defining axiom under the display renaming the citation
         ;; uses for the same statement (agent binders `hau', `hap' read u, p in both)
         (proof-tex--join (map (lambda (ax)
                                 (fluid-let ((*tex-variable-names*
                                              (proof-reader--own-variable-names (cdr ax))))
                                   (proof-reader--statement (cdr ax))))
                               (cdr def))
                          "\\par\n"))
     (proof-reader--comments-tex
      (cons h (if (eq? (car def) 'functoid) '() (map car (cdr def)))))
     "\n")))

;; notes-72 (2): inside the reader's definitions block every entry is numbered (one
;; LaTeX counter, vnbref) and labelled under each name a citation may use (the head
;; and each defining axiom); the library book calls the same renderers unnumbered.
(define *proof-reader-numbered* #f)         ; #t only while the reader's block is written
(define (proof-reader--number-head noun names)
  (if *proof-reader-numbered*
      (string-append "\\refstepcounter{vnbref}"
                     (apply string-append
                            (map (lambda (n) (string-append "\\label{" (proof-reader--ref-key n) "}"))
                                 (let dedup ((l names) (acc '()))
                                   (cond ((null? l) (reverse acc))
                                         ((memq (car l) acc) (dedup (cdr l) acc))
                                         (else (dedup (cdr l) (cons (car l) acc)))))))
                     "\\textbf{" noun " \\thevnbref}")
      (string-append "\\textbf{" noun "}")))

;; the names an entry of the block is labelled under
(define (proof-reader--entry-names d)
  (let ((h (car d)) (def (cdr d)))
    (case (car def)
      ((structure) (list (cadr def) h))
      ((axioms) (cons h (map car (cdr def))))
      (else (list h)))))

;; a cited theorem shown with its statement: "Proposition 4 (name). statement"
(define (proof-reader--cited-tex c)
  (let* ((noun (proof-reader--cite-noun c))
         (stmt (hash-table-ref/default *theorem-table* c #f)))
    (string-append
     "\\par\\medskip\\noindent"
     (proof-reader--number-head (string-append (string (char-upcase (string-ref noun 0)))
                                               (substring noun 1 (string-length noun)))
                                (list c))
     " (\\texttt{" (proof-tex--escape-tt (symbol->string c)) "}).\\;"
     (fluid-let ((*tex-variable-names* (proof-reader--variable-names stmt '())))
       (proof-reader--statement stmt))
     "\n")))

;; The block: the statement's defined heads (with-defs depth), then what the proof
;; cites (CITED, in order of first citation) and is not already there -- a cited
;; defining axiom brings its head's whole definition, anything else its statement.
(define (proof-reader--definitions-block name #!optional cited)
  (fluid-let ((*proof-reader-instance-index*
               (and *proof-reader-with-defs* (proof-reader--instance-index))))
    (proof-reader--definitions-block-1 name cited)))
(define (proof-reader--definitions-block-1 name cited)
  (let* ((cited (if (default-object? cited) '() cited))
         (source (cons 'LIST
                       (cons (lookup-theorem name)
                             (append (if (pair? *proof-reader-shown-forms*) (reverse *proof-reader-shown-forms*) '())
                                     (filter (lambda (x) x)
                                             (map (lambda (c) (and (symbol? c) (hash-table-ref/default *theorem-table* c #f)))
                                                  cited))))))
         (parts (proof-reader--block-parts source cited)))
    (let ((defs (car parts)) (props (cadr parts)))
          (let ((pnote (string-append (proof-reader--primitive-note (list source defs))
                              (proof-reader--types-note (list source defs))
                              (proof-reader--rn-note (list source defs))
                              (proof-reader--measure-note
                               (proof-reader--note-items (lookup-theorem name)
                                                         (if (pair? *proof-reader-note-forms*)
                                                             (reverse *proof-reader-note-forms*)
                                                             '())
                                                         props defs)))))
            (if (and (null? defs) (null? props) (string=? pnote ""))
                ""
                (fluid-let ((*proof-reader-numbered* (and *proof-reader-cited* #t)))
                  (string-append
                   (if (pair? defs)
                       (string-append (proof-reader--section "Definitions")
                                      (if (proof-reader--has-numeral? source) proof-reader--numeral-note "")
                                      pnote
                                      (apply string-append
                                             (map (lambda (d) (string-append (proof-reader--definition-tex d)
                                                                             (proof-reader--remarks-tex (car d))))
                                                  defs)))
                       (if (string=? pnote "") "" (string-append (proof-reader--section "Notation") pnote)))
                   (if (pair? props)
                       (string-append (proof-reader--section
                                       (string-append
                                        "Cited "
                                        (let ((axs? (proof-reader--any-axiom? props)) (prs? (proof-reader--any-prop? props)))
                                          (cond ((and axs? prs?) "propositions and axioms")
                                                (axs? "axioms")
                                                (else "propositions")))))
                                      (apply string-append (map proof-reader--cited-tex props)))
                       "")
                   "\\bigskip\n\n")))))))
;; SOURCE (a LIST of the formulas the printout shows) and CITED (the theorems the
;; proof cites, in order of first citation) -> (DEFS PROPS): the Definitions entries
;; (the defined heads at the with-defs depth, structures, dependency order; a cited
;; defining axiom brings its head's whole definition) and the cited theorems shown
;; by statement, each once
(define (proof-reader--block-parts source cited)
  (let ((defs (if *proof-reader-with-defs*
                  (proof-reader--order-defs
                   (proof-reader--with-structures
                    (filter (lambda (d) (not (eq? (car d) 'LIST)))
                            (proof-reader--defined-heads source *proof-reader-with-defs*))
                    source)
                   source)
                  '())))
    (let loop ((cs cited) (defs defs) (props '()))
      (if (pair? cs)
          (let* ((c (car cs))
                 (shown (append (apply append (map proof-reader--entry-names defs))
                                (apply append (map (lambda (d) (proof-reader--remarks-of (car d))) defs)))))
            (cond ((or (memq c shown) (memq c props)) (loop (cdr cs) defs props))
                  ((and (eq? (provenance-of c) 'definitional)
                        (find (lambda (e) (and (pair? e) (symbol? (car e)) (list? (cdr e))
                                               (assq c (cdr e))))
                              (library-definitions *library*)))
                   => (lambda (e) (loop (cdr cs) (append defs (list (cons (car e) (cons 'axioms (cdr e))))) props)))
                  (else (loop (cdr cs) defs (cons c props)))))
          (list defs (reverse props))))))
;;; --- what the printout SHOWS (the user, 2026-12-03, disc-automorphism-rotation:
;;; "no indication of what is-normed-field means, in particular what the accessor carr
;;; is").  The Definitions block covered only the statement's heads; a head met first
;;; in a cited proposition or a proof row went unexplained.  In the collect pass every
;;; formula handed to the TeX printer is recorded; the block takes its heads from the
;;; statement, the cited statements and these.
(define *proof-reader-shown-forms* #f)       ; list while collecting, else #f
(define (proof-reader--recording f)
  (lambda (e) (if (and *proof-reader-shown-forms* (pair? e))
                  (set! *proof-reader-shown-forms* (cons e *proof-reader-shown-forms*)))
          (f e)))

;; a STRUCTURE whose predicate or accessor occurs in a printed definition gets its
;; entry too (is-normed-field and carr inside is-diff-on's body): one level further
;; for structures only, so the block stays bounded
(define (proof-reader--with-structures defs source)
  (let* ((dh (apply append (map proof-reader--entry-heads defs)))
         (ctx (append (proof-reader--heads source) dh)))
    (let loop ((hs dh)
               (have (filter symbol? (map (lambda (d) (and (eq? (cadr d) 'structure) (caddr d))) defs)))
               (acc '()))
      (if (null? hs)
          (append defs (reverse acc))
          (let ((st (proof-reader--structure-of-head (car hs) ctx)))
            (if (and st (not (memq (car st) have)))
                (loop (cdr hs) (cons (car st) have)
                      (cons (cons (car st) (list 'structure (car st) (cdr st))) acc))
                (loop (cdr hs) have acc)))))))
;; the user, 2026-12-04 (disc-automorphism-rotation, Definition 7 cc-normed-field): a
;; tuple written out does not say that it IS a normed field.  When a defined object D
;; is an INSTANCE or a VIEW of a structure -- a library theorem whose conclusion, past
;; its leading quantifiers and hypotheses, is a structure predicate of D or of D
;; applied (cc-is-normed-field; nf-metric-space-is-metric-space) -- that theorem is
;; printed as a Remark right after D's definition.  One per structure predicate, the
;; general statement before a special case, then the shortest.  Its heads count as the entry's for the block's coverage and order.
(define *proof-reader-instance-index* #f)    ; alist D -> theorem names, while a block is written
(define (proof-reader--conclusion f)
  (if (and (pair? f) (memq (car f) '(FORALL IMPLIES)) (pair? (cdr f)) (pair? (cddr f)))
      (proof-reader--conclusion (caddr f))
      f))
(define (proof-reader--size e) (if (pair? e) (+ 1 (apply + (map proof-reader--size e))) 1))
;; the statement's leading universal variables
(define (proof-reader--leading-vars f)
  (cond ((and (pair? f) (eq? (car f) 'FORALL) (pair? (cdr f)) (pair? (cddr f)))
         (append (if (symbol? (cadr f)) (list (cadr f)) (filter symbol? (if (list? (cadr f)) (cadr f) '())))
                 (proof-reader--leading-vars (caddr f))))
        ((and (pair? f) (eq? (car f) 'IMPLIES) (pair? (cdr f)) (pair? (cddr f)))
         (proof-reader--leading-vars (caddr f)))
        (else '())))
;; rank of an instance theorem: the GENERAL statement first (D itself, or D applied to
;; distinct variables the theorem quantifies: nf-metric-space-is-metric-space before
;; its special case at cc-normed-field), then the shorter statement, then the name
(define (proof-reader--instance-rank nm stmt)
  (let* ((arg (cadr (proof-reader--conclusion stmt)))
         (vs (proof-reader--leading-vars stmt))
         (general? (or (symbol? arg)
                       (and (proof-reader--all? (lambda (a) (and (symbol? a) (memq a vs))) (cdr arg))
                            (let dist ((l (cdr arg)))
                              (or (null? l) (and (not (memq (car l) (cdr l))) (dist (cdr l)))))))))
    (list (if general? 0 1) (proof-reader--size stmt) (symbol->string nm))))
(define (proof-reader--rank<? a b)
  (cond ((< (car a) (car b)) #t) ((> (car a) (car b)) #f)
        ((< (cadr a) (cadr b)) #t) ((> (cadr a) (cadr b)) #f)
        (else (string<? (caddr a) (caddr b)))))
(define (proof-reader--instance-index)
  (let ((best '()))                                  ; ((D pred . name) ...)
    (hash-table-walk *theorem-table*
      (lambda (nm stmt)
        (let ((c (proof-reader--conclusion stmt)))
          (if (and (pair? c) (= (length c) 2) (proof-reader--structure-atom? c))
              (let ((d (cond ((symbol? (cadr c)) (cadr c))
                             ((and (pair? (cadr c)) (symbol? (car (cadr c)))) (car (cadr c)))
                             (else #f))))
                (if (and d (not (memq d '(LIST))))
                    (let ((old (find (lambda (b) (and (eq? (car b) d) (eq? (cadr b) (car c)))) best)))
                      (cond ((not old) (set! best (cons (cons d (cons (car c) nm)) best)))
                            ((let ((n0 (cddr old)))
                               (proof-reader--rank<? (proof-reader--instance-rank nm stmt)
                                                     (proof-reader--instance-rank
                                                      n0 (hash-table-ref/default *theorem-table* n0 '()))))
                             (set-cdr! (cdr old) nm))))))))))
    best))
(define *proof-reader-paper-set* '())        ; display-proofs: the theorems the paper proves
(define (proof-reader--remarks-of d)
  (if *proof-reader-instance-index*
      (let loop ((bs *proof-reader-instance-index*) (acc '()))
        (cond ((null? bs) (sort acc (lambda (a b) (string<? (symbol->string a) (symbol->string b)))))
              ;; a theorem the paper proves is a Theorem of its body, not a Remark
              ((and (eq? (car (car bs)) d) (not (memq (cddr (car bs)) *proof-reader-paper-set*)))
               (loop (cdr bs) (cons (cddr (car bs)) acc)))
              (else (loop (cdr bs) acc))))
      '()))
(define (proof-reader--entry-heads d)
  (append (proof-reader--def-heads (cdr d))
          (apply append (map (lambda (nm) (proof-reader--heads (hash-table-ref/default *theorem-table* nm '())))
                             (proof-reader--remarks-of (car d))))))
(define (proof-reader--remarks-tex d)
  (apply string-append
         (map (lambda (nm)
                (let ((stmt (hash-table-ref/default *theorem-table* nm #f)))
                  (string-append
                   "\\par\\smallskip\\noindent"
                   (proof-reader--number-head "Remark" (list nm))
                   " (" (proof-reader--cite-noun nm) " \\texttt{" (proof-tex--escape-tt (symbol->string nm)) "}).\\;"
                   (fluid-let ((*tex-variable-names* (proof-reader--variable-names stmt '())))
                     (proof-reader--statement stmt))
                   "
")))
              (proof-reader--remarks-of d))))
;; the user, 2026-12-03 (disc-automorphism-rotation, Definition 9 nf-metric-space):
;; carr was used before the entry that says what it is.  Entries are put in
;; DEPENDENCY order: an entry comes after every entry defining a head it uses (a
;; structure counts as defining its predicate and its accessors); otherwise the
;; order of first occurrence is kept.  A cycle is broken where it is met.
(define (proof-reader--order-defs defs source)
  (let* ((ctx (append (proof-reader--heads source)
                      (apply append (map proof-reader--entry-heads defs))))
         (owner (lambda (h)
                  (or (find (lambda (f) (memq h (proof-reader--entry-names f))) defs)
                      (let ((st (proof-reader--structure-of-head h ctx)))
                        (and st (find (lambda (f) (and (eq? (cadr f) 'structure)
                                                       (eq? (car f) (car st))))
                                      defs))))))
         (deps (lambda (d)
                 (let loop ((hs (proof-reader--entry-heads d)) (acc '()))
                   (if (null? hs)
                       (filter (lambda (f) (memq f acc)) defs)      ; in the original order
                       (let ((f (owner (car hs))))
                         (loop (cdr hs) (if (and f (not (eq? f d)) (not (memq f acc))) (cons f acc) acc))))))))
    (let ((out '()) (visiting '()))
      (define (visit d)
        (if (not (or (memq d out) (memq d visiting)))
            (begin (set! visiting (cons d visiting))
                   (for-each visit (deps d))
                   (set! out (cons d out)))))
      (for-each visit defs)
      (reverse out))))
(define (proof-reader--has-numeral? e)
  (cond ((number? e) #t)
        ((pair? e) (proof-reader--any proof-reader--has-numeral? e))
        (else #f)))
(define proof-reader--numeral-note
  (string-append "\\noindent\\emph{Notation.} A numeral ($0$, $1$, $\\tfrac12$, \\dots) denotes an exact rational number. "
                 "The number classes are nested, $\\mathbb{N} \\subseteq \\mathbb{Z} \\subseteq \\mathbb{Q} \\subseteq \\mathbb{R} \\subseteq \\mathbb{C}$, "
                 "so $0$ is at once a natural, a real and a complex number; "
                 "a natural number is also an ordinal ($\\mathbb{N} \\subseteq \\mathbb{O}$, the ordinals).\n\n"))
;; PRIMITIVE heads (the user, 2026-12-05, r82: "OS isn't defined anywhere").  A primitive
;; has axioms and no definition, so the Definitions block has no entry for it; a printout
;; that uses one says what it denotes.  Each row: head, a sample term, what the sample
;; denotes (its variables named in the prose as the sample prints: a, b as A, B).
(define proof-reader--primitive-readings
  '((ord-segment (ord-segment alpha) "is the segment of the ordinal $\\alpha$, the set of the ordinals less than $\\alpha$")
    (ord-lt (ord-lt beta alpha) "says that the ordinal $\\beta$ is less than the ordinal $\\alpha$")
    (ord-le (ord-le beta alpha) "says that the ordinal $\\beta$ is at most the ordinal $\\alpha$")
    (sup-ord (sup-ord a) "is the union of the ordinals in $A$, their least upper bound")
    (bijection (bijection a b) "is the set of bijections from $A$ onto $B$")
    (injection (injection a b) "is the set of injections from $A$ into $B$")
    (dom (dom f) "is the domain of $f$")
    (res (res f b) "is the restriction of $f$ to $B$")
    (power (power a) "is the set of the subsets of $A$")
    (image (image f a) "is the image of $A$ under $f$, the set of the values $f(x)$ for $x \\in A$")))
(define (proof-reader--primitive-note forms)
  (let* ((heads (cdr (proof-reader--symbol-occurrences forms)))
         (rows (filter (lambda (r) (memq (car r) heads)) proof-reader--primitive-readings)))
    (if (null? rows)
        ""
        (string-append
         "\\noindent\\emph{Notation.} These symbols are primitive, fixed by axioms and not by a definition: "
         (proof-tex--join
          (map (lambda (r)
                 (string-append "$" (fluid-let ((*tex-variable-names* '((a . "A") (b . "B"))))
                                      (expr->tex (cadr r)))
                                "$ " (caddr r)))
               rows)
          "; ")
         ".\n\n"))))

;; NUMBER SETS AND STRUCTURES (the user, 2026-12-08): blackboard letters are sets; a
;; structure on a number set prints as the set with a roman tag (tex-output.scm,
;; *tex-structure-tags*).  The printout says what each tag it uses means, with one
;; example, and what O is when the ordinals occur.  FORMS as for the primitive note.
(define (proof-reader--carriers-out x)  ; CARR(FP p), CARR(QP-FIELD p) print as sets, untagged
  (define (term x)
    (if (and (pair? x) (eq? (car x) 'carr) (pair? (cdr x)) (null? (cddr x))
             (pair? (cadr x)) (memq (car (cadr x)) '(fp qp-field)))
        (cons 'carr (elts (cdr (cadr x))))
        (if (pair? x) (elts x) x)))
  (define (elts l)
    (if (pair? l) (cons (term (car l)) (elts (cdr l))) l))
  (term x))
(define (proof-reader--types-note forms)
  (let* ((occ (proof-reader--symbol-occurrences (proof-reader--carriers-out forms)))
         (syms (append (car occ) (cdr occ)))
         (rows                          ; (tag words example name), one per tag, first occurrence
          (let loop ((ss syms) (acc '()))
            (if (null? ss)
                (reverse acc)
                (let* ((s (car ss))
                       (r (tex-structure-reading s))
                       (i (and (not r) (memq s (cdr occ)) (tex-indexed-structure-tag s)))
                       (row (cond (r (list (cadr r) (caddr r) (car r)
                                           (string-append "\\texttt{" (proof-tex--escape-tt (symbol->string s)) "}")))
                                  ;; the index letter the family's glossary uses: QQ-NV takes a norm f
                                  (i (let ((ix (if (eq? s 'qq-nv) 'f 'p)))
                                       (list (car i) (cdr i)
                                             (fluid-let ((*tex-variable-names* '())) (expr->tex (list s ix)))
                                             (string-append "\\texttt{" (proof-tex--escape-tt (symbol->string s)) "}$("
                                                            (symbol->string ix) ")$"))))
                                  (else #f))))
                  (loop (cdr ss)
                        (if (and row (not (assoc (car row) acc))) (cons row acc) acc))))))
         (ord? (memq 'ord (car occ)))
         (indexed? (proof-reader--any (lambda (s) (and (memq s (cdr occ)) (tex-indexed-structure-tag s)))
                                      (cdr occ))))
    (if (and (null? rows) (not ord?))
        ""
        (string-append
         "\\noindent\\emph{Notation.} "
         (if ord? "$\\mathbb{O}$ is the class of the ordinals. " "")
         (if (null? rows)
             ""
             (string-append
              "Blackboard letters name sets of numbers; a structure on such a set is written as the set with a roman tag"
              (if indexed? ", after the index" "")
              ": "
              (proof-tex--join
               (map (lambda (r)
                      (string-append "$\\mathrm{" (car r) "}$, " (cadr r)
                                     " ($" (caddr r) "$ is " (cadddr r) ")"))
                    rows)
               "; ")
              "."))
         "\n\n"))))

;; R^n (the user, 2026-12-15): the set FUN(INTERVAL(1, n), RR), the normed space RN(n) and the
;; metric space RN-MS(n) all print \mathbb{R}^{n}; a printout that has one of them says so once.
(define (proof-reader--rn-note forms)
  (let* ((find? (lambda (p) (tex--some-subterm? p forms)))
         (set? (lambda (k) (lambda (e) (and (eq? (car e) 'fun) (pair? (cdr e)) (pair? (cddr e))
                                            (eq? (caddr e) k) (tex--rn-set->tex e) #t))))
         (space? (lambda (hs) (lambda (e) (and (memq (car e) hs) (pair? (cdr e)) (null? (cddr e))))))
         (rspace? (find? (space? '(rn rn-ms)))) (cspace? (find? (space? '(cn-ms))))
         (r? (or rspace? (find? (set? 'rr)))) (c? (or cspace? (find? (set? 'cc))))
         (one (lambda (l) (string-append "$\\mathbb{" l "}^{n}$ is the set of functions from $\\{1, \\dots, n\\}$ to $\\mathbb{"
                                         l "}$; $x(i)$ is the $i$-th coordinate. "))))
    (if (not (or r? c?))
        ""
        (string-append "\\noindent\\emph{Notation.} "
                       (if r? (one "R") "") (if c? (one "C") "")
                       (if (or rspace? cspace?) "The same letter is the space with the sup norm. " "")
                       "\n\n"))))

;; MEASURE SPACES (LP-NOTE, the user, 2026-12-11: "if in the readout it is made clear that X
;; is implicitly referring to (X, A, mu) then that is acceptable").  The function spaces of a
;; measure space print with the set alone (tex-output.scm, *tex-measure-space-readings*: the
;; ONE table of the heads that hide the sigma-algebra or the measure); the terms keep every
;; argument.  A printout that shows such a space says, once per distinct (X, A, mu) and with
;; the printout's own variable names, what the printed set stands for.  ITEMS: a list of
;; (FORM . NAMES), each formula with the *tex-variable-names* renaming it printed under.
;; In the collect pass every TOP-LEVEL formula handed to the printer is recorded with its
;; renaming (*proof-reader-note-forms*); a call nested inside another (a row of a broken
;; display, an argument printed by a special) is not, so the measure rule's decision -- made
;; once per top-level term -- is read off the same term here.
(define *proof-reader-note-forms* #f)        ; list of (form . names) while collecting, else #f
(define *proof-reader-note-depth* 0)
(define (proof-reader--note-recording f)
  (lambda (e)
    (if (and *proof-reader-note-forms* (= *proof-reader-note-depth* 0) (pair? e))
        (set! *proof-reader-note-forms* (cons (cons e *tex-variable-names*) *proof-reader-note-forms*)))
    (fluid-let ((*proof-reader-note-depth* (+ *proof-reader-note-depth* 1)))
      (f e))))
;; the items of one printout: the recorded statement and proof (or, when nothing was
;; recorded, the statement under its renaming), the cited statements (as cited-tex prints
;; them) and the definitions of the block (as definition-tex prints them)
(define (proof-reader--note-items stmt recorded props defs)
  (append
   (cond ((pair? recorded) recorded)
         (stmt (list (cons stmt (proof-reader--variable-names stmt '()))))
         (else '()))
   (apply append
          (map (lambda (c)
                 (let ((s (and (symbol? c) (hash-table-ref/default *theorem-table* c #f))))
                   (if s (list (cons s (proof-reader--variable-names s '()))) '())))
               props))
   (apply append
          (map (lambda (d)
                 (let ((h (car d)) (def (cdr d)))
                   (cond ((not (pair? def)) '())
                         ((eq? (car def) 'functoid)
                          (let ((f (list (cons h (cadr def)) (caddr def))))
                            (list (cons (cons 'LIST f) (proof-reader--own-variable-names f)))))
                         ((eq? (car def) 'axioms)
                          (map (lambda (ax) (cons (cdr ax) (proof-reader--own-variable-names (cdr ax))))
                               (cdr def)))
                         (else '()))))
               defs))))
;; "$a$", "$a$ and $b$", "$a$, $b$ and $c$"
(define (proof-reader--and-list strs)
  (let ((ms (map (lambda (s) (string-append "$" s "$")) strs)))
    (cond ((null? ms) "")
          ((null? (cdr ms)) (car ms))
          (else (string-append (proof-tex--join (except-last-pair! (list-copy ms)) ", ")
                               " and " (car (last-pair ms)))))))
(define (proof-reader--measure-note items)
  (let ((groups '()))                     ; (key . spaces), reversed; spaces reversed
    (define (add! key space)
      (let ((g (assoc key groups)))
        (if g
            (if (not (member space (cdr g))) (set-cdr! g (cons space (cdr g))))
            (set! groups (cons (list key space) groups)))))
    (define (visit! term names clash?)
      (let* ((row (tex-measure-space-reading term))
             (args (cdr term))
             (kind (caddr row))
             (inst (lambda (tpl) (tex-measure-space-instantiate tpl args)))
             (mu-shown? (and (or (eq? kind 'measure) (eq? (car term) 'l2-omega)) clash?)))
        (fluid-let ((*tex-variable-names* names)
                    (*tex-measure-shown?* mu-shown?))
          ;; one string at a time (let*): the printer's calls in a fixed order
          (let* ((shown (inst (list-ref row 3)))
                 ;; as the space prints it: the eight measure heads print X as R^n
                 ;; where they can (tex--measure-space-x), the templates by expr->tex
                 (x (if (or (eq? kind 'measure) (assq (car term) *tex-rn-set-slots*))
                        (tex-measure-space-set->tex shown) (expr->tex shown)))
                 (set (tex-measure-space-set->tex (inst (list-ref row 4))))
                 (sigma (expr->tex (inst (list-ref row 5))))
                 (mu (and (list-ref row 6) (expr->tex (inst (list-ref row 6)))))
                 (rn (if (eq? kind 'extend)
                         (tex-measure-space-set->tex (inst '(fun (interval 1 $1) rr)))
                         ""))
                 (space (expr->tex term)))
            (add! (list kind x (symbol? shown) set sigma mu mu-shown? rn) space)))))
    (for-each
     (lambda (it)
       (let ((form (car it)) (names (cdr it)))
         (let ((clash? (tex--measure-clash? form)))
           (let walk ((e form))
             (if (and (pair? e) (list? e))
                 (begin
                   (if (tex-measure-space-reading e) (visit! e names clash?))
                   (for-each walk (cdr e))))))))
     items)
    (if (null? groups)
        ""
        (string-append
         "\\noindent\\emph{Notation.} A space of functions on a measure space is written with its set alone. "
         (proof-tex--join
          (map (lambda (g)
                 (let* ((k (car g)) (kind (list-ref k 0)) (x (list-ref k 1)) (letter? (list-ref k 2))
                        (set (list-ref k 3)) (sigma (list-ref k 4)) (mu (list-ref k 5))
                        (mu-shown? (list-ref k 6)) (rn (list-ref k 7))
                        (in (string-append "In " (proof-reader--and-list (reverse (cdr g))) " "))
                        (who (string-append (if letter? "the letter $" "the set $") x "$"))
                        (meas (string-append "the functions are defined on $" set
                                             "$, measurable for the $\\sigma$-algebra $" sigma "$"
                                             (if (eq? kind 'extend)
                                                 (string-append " once extended by $0$ to $" rn "$")
                                                 "")
                                             (if mu (string-append ", and integrated against $" mu "$") "")
                                             ".")))
                   (case kind
                     ((measure)
                      (if mu-shown?
                          (string-append in "only the $\\sigma$-algebra is hidden, and " who " with the measure $" mu
                                         "$ stands for the measure space $(" set ", " sigma ", " mu
                                         ")$ of the statement: " meas)
                          (string-append in who " stands for the measure space $(" set ", " sigma ", " mu
                                         ")$ of the statement: " meas)))
                     ((measurable)
                      (string-append in who " stands for the measurable space $(" set ", " sigma
                                     ")$ of the statement: the functions are defined on $" set
                                     "$ and measurable for the $\\sigma$-algebra $" sigma "$."))
                     (else
                      (if mu-shown?
                          (string-append in "only the $\\sigma$-algebra is hidden, and " who " with the measure $" mu
                                         "$ stands for the measure space $(" set ", " sigma ", " mu
                                         ")$ fixed by the definition: " meas)
                          (string-append in who " stands for the measure space $(" set ", " sigma ", " mu
                                         ")$ fixed by the definition: " meas))))))
               (reverse groups))
          " ")
         "\n\n"))))

(define (proof-reader--any-axiom? props)
  (proof-reader--any (lambda (c) (string=? (proof-reader--cite-noun c) "axiom")) props))
(define (proof-reader--any-prop? props)
  (proof-reader--any (lambda (c) (not (string=? (proof-reader--cite-noun c) "axiom"))) props))

;; the preamble additions the numbered block needs: links and the counter
(define proof-reader--link-preamble "\\usepackage[colorlinks,linkcolor=blue]{hyperref}\n")
(define proof-reader--ref-preamble (string-append proof-reader--link-preamble "\\newcounter{vnbref}\n"))
;; PRE with the link package when BODY links to its claims (\hyperlink, \hypertarget) and PRE does not load it:
;; a printout without the definitions block has such links too (2026-12-15: undefined \hypertarget under pdflatex)
(define (proof-reader--with-links pre body)
  (if (and (>= (string-length body) 13)      ; MIT's search is an error on a string shorter than the pattern
           (or (string-search-forward "\\hypertarget{" body 0) (string-search-forward "\\hyperlink{" body 0))
           (not (string-search-forward "{hyperref}" pre 0)))
      (let ((k (string-search-forward "\\begin{document}" pre 0)))
        (string-append (substring pre 0 k) proof-reader--link-preamble (substring pre k (string-length pre))))
      pre))

;;; THE PAPERS (the user, 2026-12-08).  What display-proof and display-proofs write
;;; carries a title the caller may give ('title TEXT), a footnote on the first page
;;; saying how the document was made, and a table of contents listing its sections.
;;; The fluids are off for (proof-reader ...), whose text does not change.
(define *proof-reader-paper?* #f)        ; #t while display-proof / display-proofs write
(define *proof-reader-paper-title* #f)   ; the caller's title (a string), #f: the default
(define *proof-reader-toc?* #f)          ; section headings go into the table of contents
(define proof-reader--generated-note
  "This document was generated automatically by VNB from the proofs in its library.")

;; A section heading.  With the table of contents on, the heading is entered there
;; (and, with hyperref loaded, as a PDF bookmark: \phantomsection gives it an anchor);
;; PDF-TITLE is the bookmark's plain text when TITLE holds markup.
(define (proof-reader--section title #!optional pdf-title)
  (if *proof-reader-toc?*
      (string-append (if *proof-reader-with-defs* "\\phantomsection" "")
                     "\\section*{" title "}\\addcontentsline{toc}{section}{"
                     (if (or (default-object? pdf-title) (not *proof-reader-with-defs*))
                         title
                         (string-append "\\texorpdfstring{" title "}{" pdf-title "}"))
                     "}\n")
      (string-append "\\section*{" title "}\n")))

;; a theorem name as bookmark text: the characters a PDF string takes without markup
(define (proof-reader--pdf-text s)
  (list->string (filter (lambda (c) (or (char-alphabetic? c) (char-numeric? c)
                                        (memv c '(#\- #\space #\. #\, #\: #\( #\) #\< #\> #\= #\+ #\* #\/ #\! #\?))))
                        (string->list s))))

;; The caller's title as TeX: text between $...$ is mathematics and kept as given;
;; elsewhere the characters TeX reserves print as themselves.  An odd number of $
;; is not mathematics: every $ then prints.
(define (proof-reader--title-text s)
  (let* ((chars (string->list s))
         (math? (even? (length (filter (lambda (c) (char=? c #\$)) chars)))))
    (let loop ((cs chars) (in-math #f) (acc '()))
      (if (null? cs)
          (apply string-append (reverse acc))
          (let ((c (car cs)))
            (cond ((and math? (char=? c #\$)) (loop (cdr cs) (not in-math) (cons "$" acc)))
                  (in-math (loop (cdr cs) in-math (cons (string c) acc)))
                  (else
                   (loop (cdr cs) in-math
                         (cons (case c
                                 ((#\$) "\\$") ((#\_) "\\_") ((#\#) "\\#") ((#\%) "\\%")
                                 ((#\&) "\\&") ((#\{) "\\{") ((#\}) "\\}")
                                 ((#\~) "\\textasciitilde{}") ((#\^) "\\textasciicircum{}")
                                 ((#\\) "\\textbackslash{}")
                                 (else (string c)))
                               acc)))))))))

;; The title (the caller's, else DEFAULT, already TeX) and, in a paper, the footnote:
;; unmarked, so no footnote number is spent and no theorem counter moves.  NoHyper
;; (hyperref's; \relax when hyperref is not loaded) keeps hyperref from giving the
;; markless footnote an empty anchor.
;; the table of contents: the sections only (a proof's \paragraph{Outline.} stays out)
(define proof-reader--toc-tex "\\setcounter{tocdepth}{1}\\tableofcontents\n\n")

;; Run pdflatex CMD twice, and a third time when the log still asks for a rerun: the
;; table of contents, read on the second pass, moves the pages after it.
(define (proof-reader--latex-passes! cmd log)
  (run-shell-command cmd)
  (run-shell-command cmd)
  (if (and (file-exists? log)
           (string-search-forward "Rerun to get"
                                  (call-with-input-file log
                                    (lambda (port)
                                      (let loop ((acc '()))
                                        (let ((l (read-line port)))
                                          (if (eof-object? l) (apply string-append (reverse acc))
                                              (loop (cons l acc)))))))
                                  0))
      (run-shell-command cmd)))

(define (proof-reader--title-tex default)
  (string-append
   "\\begin{center}{\\Large\\bfseries "
   (if *proof-reader-paper-title* (proof-reader--title-text *proof-reader-paper-title*) default)
   "}\\end{center}\n"
   (if *proof-reader-paper?*
       (string-append "{\\renewcommand{\\thefootnote}{}\\csname NoHyper\\endcsname\\footnotetext{"
                      proof-reader--generated-note "}\\csname endNoHyper\\endcsname}\n")
       "")
   "\n"))

;; render one proof, or a LIST of proofs into a single document (each its own
;; numbered proposition + proof), sharing one preamble.  A single symbol renders
;; exactly as before.
;;; LABELS-2 (2026-12-13): the head of the statement.  A theorem with an entry in
;;; theorem-properties.sexp is headed by its type and its first alternate name that is not a notes
;;; citation, then its name: "Theorem (Haar's theorem; haar-measure-exists)", "Lemma (name)".
;;; Without an entry the head is what it was: "Proposition (name)".
(define (proof-reader--escape-prose s)
  (apply string-append
         (map (lambda (c)
                (cond ((char=? c #\\) "\\textbackslash{}") ((char=? c #\{) "\\{") ((char=? c #\}) "\\}")
                      ((char=? c #\_) "\\_") ((char=? c #\^) "\\textasciicircum{}")
                      ((char=? c #\~) "\\textasciitilde{}") ((char=? c #\%) "\\%") ((char=? c #\&) "\\&")
                      ((char=? c #\#) "\\#") ((char=? c #\$) "\\$")
                      (#t (string c))))
              (string->list s))))
(define (proof-reader--stmt-env name)
  (let ((ty (theorem-type name)))
    (if (and ty (member ty '("theorem" "proposition" "lemma" "corollary" "observation")))
        (string-append ty "*")
        "proposition*")))
(define (proof-reader--stmt-open name)
  (let ((nm (proof-tex--escape-tt (symbol->string name))))
    (if (theorem-heading-word name)
        (let ((d (theorem-display-name name)))
          (string-append "\\begin{" (proof-reader--stmt-env name) "}[{"
                         (if d (string-append (proof-reader--escape-prose d) "; ") "") nm "}]"))
        (string-append "\\begin{proposition*}[" nm "]"))))
(define (proof-reader--stmt-close name)
  (string-append "\\end{" (proof-reader--stmt-env name) "}"))

(define (proof-reader name-or-names)
  (let ((body (if (pair? name-or-names)
                  (apply string-append
                         (map (lambda (n) (string-append (proof-reader--body* n) "\n\\bigskip\n\n"))
                              name-or-names))
                  (proof-reader--body* name-or-names))))
    (string-append (proof-reader--with-links (proof-reader--preamble) body) body "\\end{document}\n")))
;; the document preamble through \begin{document} (display-proofs writes it too)
;; TEX-WIDTH (2026-12-12): the macros the fitted displays and inline formulas are written
;; with (`expr->tex-display-fit', tex-output.scm; `proof-reader--inline').  \vnbtry{A}{B}
;; sets A when A fits the display's width (less \vnbreserve, a numbered equation's tag),
;; else B; \vnbshrink{A} sets A, scaled down to the width only when wider; \vnbinl{T}{D}
;; sets T inline when at most 0.9 of the line wide, else D as a display.  An
;; \emergencystretch lets a paragraph with an unbreakable formula or a \texttt name take
;; a looser line instead of running into the margin.
(define *proof-reader-fit?* #t)
(define proof-reader--fit-preamble
  (string-append
   "\\newsavebox{\\vnbbox}\\providecommand{\\vnbreserve}{0pt}\n"
   "\\newcommand{\\vnbavail}{\\dimexpr\\displaywidth-\\mathindent-\\vnbreserve\\relax}\n"
   "\\newcommand{\\vnbtry}[2]{\\sbox{\\vnbbox}{$\\displaystyle #1$}\\ifdim\\wd\\vnbbox>\\vnbavail #2\\else\\usebox{\\vnbbox}\\fi}\n"
   "\\newcommand{\\vnbshrink}[1]{\\sbox{\\vnbbox}{$\\displaystyle #1$}\\ifdim\\wd\\vnbbox>\\vnbavail \\typeout{vnb-shrink: \\the\\wd\\vnbbox\\space to \\the\\dimexpr\\vnbavail\\relax}\\resizebox{\\vnbavail}{!}{\\usebox{\\vnbbox}}\\else\\usebox{\\vnbbox}\\fi}\n"
   "\\newcommand{\\vnbbrk}{\\hfil\\penalty500\\hfilneg}\n"
   "\\newcommand{\\vnbinl}[2]{\\sbox{\\vnbbox}{$#1$}\\ifdim\\wd\\vnbbox>0.9\\linewidth\\begin{equation*}#2\\end{equation*}\\else\\hfil\\penalty500\\hfilneg$#1$\\fi}\n"
   "\\setlength{\\emergencystretch}{3em}\n"))
(define (proof-reader--preamble)
   (let ((pre (let ((p0 (proof-tex--preamble-text)))
                ;; READER-SURVEY: claims nest past LaTeX's default list depth ("Too deeply
                ;; nested" in 4 of 32 proofs); every item carries its own label
                (let ((k (string-search-forward "\\begin{document}" p0 0)))
                  (string-append (substring p0 0 k)
                                 "\\setlistdepth{20}\\renewlist{itemize}{itemize}{20}\\setlist[itemize]{label=\\textbullet}\n"
                                 ;; READER-SURVEY class 8: under OT1 a text-mode "<" in a name prints as an
                                 ;; inverted "!" ("Definition 8 (<)" read "(!)"); T1 prints it
                                 "\\usepackage[T1]{fontenc}\\usepackage{lmodern}\n"
                                 ;; LABELS-2: the unnumbered heads of a theorem with an entry in theorem-properties.sexp
                                 "\\newtheorem*{theorem*}{Theorem}\\newtheorem*{lemma*}{Lemma}"
                                 "\\newtheorem*{corollary*}{Corollary}\\newtheorem*{observation*}{Observation}\n"
                                 proof-reader--fit-preamble
                                 (substring p0 k (string-length p0)))))))
     (if *proof-reader-with-defs*
         (let ((k (string-search-forward "\\begin{document}" pre 0)))
           (string-append (substring pre 0 k) proof-reader--ref-preamble
                          (substring pre k (string-length pre))))
         pre)))

;; A theorem installed from its certificate (certificates.scm) has no proof in this
;; image -- no trace, no script: say so, as `proof-tex' does, instead of dying with
;; "no proof named this in *session-log*" (2026-09-30: the suite from a certified band
;; died there).  With the definitions block on, the body is written FIRST, collecting
;; what it cites, and the block after it (notes-72).
(define (proof-reader--body* name)
  ;; notes-73: a title, and with the block on, three sections: Definitions, Cited
  ;; propositions and axioms, The main proposition.  The body is written twice
  ;; (numbered equations, above); with the block on it also collects the citations.
  (proof-reader--body+
   name
   (lambda (body)
     (let ((block (if *proof-reader-with-defs*
                      (proof-reader--definitions-block name (reverse *proof-reader-cited*))
                      (proof-reader--definitions-block name))))
       (string-append
        (proof-reader--title-tex (proof-tex--escape-tt (symbol->string name)))
        ;; a paper with sections (the block and the main proposition) lists them
        (if (and *proof-reader-paper?* (not (string-null? block))) proof-reader--toc-tex "")
        block
        (if (string-null? block) "" (proof-reader--section "The main proposition"))
        body)))))
;; the body of NAME's printout (statement and proof), handed to K while the
;; collect fluids still hold what it cited (*proof-reader-cited*) and showed
;; (*proof-reader-shown-forms*): display-proof's block and display-proofs' paper
;; both read them there
(define (proof-reader--body+ name k)
  (fluid-let ((*tex-display-fit?* *proof-reader-fit?*)
              (*tex-arith-flat?* *proof-reader-fit?*)
              (*proof-reader-cited* (and *proof-reader-with-defs* '()))
              (*proof-reader-label-prefix* (proof-reader--key-part (symbol->string name)))
              (*proof-reader-eq-wanted* '())
              (*proof-reader-shown-forms* (and *proof-reader-with-defs* '()))
              (*proof-reader-note-forms* '()))
    (let* ((pass (lambda (mode)
                   (fluid-let ((*proof-reader-eq-pass* mode)
                               (*proof-reader-eq-step* '())
                               (*proof-reader-eq-count* 0)
                               (*proof-reader-eq-shown* '())
                               (*proof-reader-eq-refs* '()))
                     (let ((b (proof-reader--body** name)))
                       (cons b *proof-reader-eq-refs*)))))
           ;; record what the printer is handed (the Definitions block's heads), and
           ;; every top-level formula with its renaming (the measure-space note, LP-NOTE)
           (first (let ((rec (lambda (f) (proof-reader--note-recording
                                          (if *proof-reader-shown-forms* (proof-reader--recording f) f)))))
                    (fluid-let ((expr->tex (rec expr->tex))
                                (expr->tex-display (rec expr->tex-display)))
                      (pass 'collect))))
           (body (if (null? (cdr first))
                     (car first)            ; nothing referenced: the first pass is final
                     (begin (set! *proof-reader-eq-wanted* (cdr first))
                            (car (pass 'final))))))
      (k body))))
;;; A CERTIFIED theorem has no trace in this image.  Its proof is run here, by
;;; display-proof's route (`display-proof--run-source!': the theorem's file through
;;; the certified loader with this theorem's record withheld, under the fluid-let that
;;; gives the workspace back), and then printed.  Only when no proof script can be
;;; found does the printout say "certified, no proof in this image" (2026-11-07: the
;;; old advice, an exam run, was two hours away).  Returns #t when there is a trace
;;; to print.  Used by proof-tex (proof-tex.scm) and by the reader below.
(define (proof--ensure-trace! name)
  (cond ((hash-table-ref/default *proof-live-trace* name #f) #t)
        ((not (certified-theorem? name)) #t)       ; the printer says what is missing
        ((display-proof--source name) (display-proof--run-source! name) #t)
        (else #f)))

(define proof--no-script-text
  (string-append
   "Certified, no proof in this image, and no proof script for it was found under "
   "\\texttt{theorem-library/}: the theorem was installed from its certificate, "
   "written by an exam that ran and checked its proof "
   "(the last exam: mailbox/metrics/last-exam.json).\n\n"))

(define (proof-reader--body** name)
  (if (not (proof--ensure-trace! name))
      (string-append
       "\\section*{Proof of \\texttt{" (proof-tex--escape-tt (symbol->string name)) "}}\n"
       proof--no-script-text)
      (proof-reader--body name)))

(define (write-proof-reader name path)
  (call-with-output-file path
    (lambda (port) (display (proof-reader name) port)))
  path)

(define (view-proof-reader-pdf name)
  ;; .tex lives in the source tree (*printouts-dir*) so it ships in the tarball;
  ;; the PDF + pdflatex aux junk render into the regenerable ~/.cache scratch.
  ;; load-option MUST precede any run-shell-command: run-shell-command is
  ;; unassigned until synchronous-subprocess is loaded.
  (load-option 'synchronous-subprocess)
  (let* ((cache (string-append (get-environment-variable "HOME") "/.cache/vnb/tex/"))
         (base  (string-append "reader-"
                               (if (pair? name)
                                   (proof-tex--join (map symbol->string name) "-")
                                   (symbol->string name))))
         ;; the .tex renders into the per-user CACHE, not the source tree: the
         ;; tree is writable by one account (see tex--archive-copy!,
         ;; proof-tex.scm).  The archive copy below is best-effort.
         (tex   (string-append cache base ".tex")))
    (tex--ensure-directory! cache)
    (write-proof-reader name tex)
    (tex--archive-copy! tex (string-append *printouts-dir* base ".tex"))
    ;; twice: the second pass resolves the block's numbers (label and ref, notes-72)
    (let ((cmd (string-append "pdflatex -interaction=nonstopmode -output-directory=" cache
                              " " tex " > /dev/null 2>&1")))
      (run-shell-command cmd)
      (if *proof-reader-with-defs* (run-shell-command cmd)))
    (let ((pdf (string-append cache base ".pdf")))
      (if (file-exists? pdf) pdf
          (error "view-proof-reader-pdf: pdflatex produced no PDF -- see" (string-append cache base ".log"))))))

;;; =======================================================================
;;; (display-proof NAME PDF-PATH) -- the user's request, 2026-10-05: locate the
;;; proof script of theorem NAME, run it when this image holds no trace of it (a
;;; certified theorem was installed from its certificate and its proof never ran
;;; here), and typeset the READER-MODE printout to PDF-PATH.  Returns the PDF path.
;;;
;;; The script is the theorem's SOURCE FILE: `*theorem-source*' records the path a
;;; file was loaded from (the band carries that machine's path; it is re-rooted at
;;; *prover-dir* when it does not exist here), and when the table has nothing the
;;; theorem-library is searched for the `(qed 'NAME)' form.  Running the file runs
;;; EVERY proof in it (its helpers and the earlier theorems are what the one proof
;;; needs), re-installing the same statements, quietly, into a fresh environment
;;; as the load does; the cost is the file's proving time.  Without pdflatex the
;;; .tex is left beside the requested path and the message says so.
;;; =======================================================================
;; The last fallback (2026-11-14, the user: `display-proof' found no script for
;; mat-left-inverse-eq-right, which la-elem-gen.scm closes with its own helper `laeg-done!'):
;; the CERTIFICATE STORE.  Every certified theorem has a record line `(NAME "hash" ...)' in
;; certificates/theorem-library/<file>.cert, and <file> is its proof file -- whatever helper
;; the file closes its proofs with, so no helper needs its own needle.
(define (display-proof--source-from-certificates name)
  (let ((dir (string-append *prover-dir* "certificates/theorem-library/"))
        (needle (string-append "(" (symbol->string name) " \"")))
    (define (cert-holds? f)
      (call-with-input-file f
        (lambda (port)
          (let scan ()
            (let ((line (read-line port)))
              (cond ((eof-object? line) #f)
                    ((string-prefix? needle line) #t)
                    (else (scan))))))))
    (and (file-directory? dir)
         (let loop ((files (directory-read dir #f)))
           (if (null? files)
               #f
               (let* ((f (->namestring (car files)))
                      (src (and (string-suffix? ".cert" f)
                                (cert-holds? f)
                                (string-append *prover-dir* "theorem-library/"
                                               (pathname-name (car files)) ".scm"))))
                 (if (and src (file-exists? src)) src (loop (cdr files)))))))))

(define (display-proof--source name)
  (let* ((rec (hash-table-ref/default *theorem-source* name #f))
         (rec (and rec (if (string? rec) rec (->namestring rec))))
         (rerooted (and rec (let ((i (string-search-forward "prover/" rec 0)))
                              (and i (string-append *prover-dir* (substring rec (+ i 7) (string-length rec)))))))
         (found (cond ((and rec (file-exists? rec)) rec)
                      ((and rerooted (file-exists? rerooted)) rerooted)
                      (else #f))))
    (or found
        ;; the fallback: scan the proof files for the qed form -- `(qed 'NAME)' or a
        ;; file's own qed helper, `(ni-qed! 'NAME)' (2026-10-13: nn-lt-double was not found)
        (let ((needle (string-append "qed '" (symbol->string name) ")"))
              (needle! (string-append "qed! '" (symbol->string name) ")")))
          (let loop ((files (directory-read (string-append *prover-dir* "theorem-library/") #f)))
            (cond ((null? files) #f)
                  ((let ((f (->namestring (car files))))
                     (and (string-suffix? ".scm" f)
                          (call-with-input-file f
                            (lambda (port)
                              (let scan ()
                                (let ((line (read-line port)))
                                  (cond ((eof-object? line) #f)
                                        ((or (string-search-forward needle line 0)
                                             (string-search-forward needle! line 0)) #t)
                                        (else (scan)))))))
                          f)))
                  (else (loop (cdr files))))))
        (display-proof--source-from-certificates name))))

(define (display-proof--basename path)
  ;; the file name without directory or extension: `*theorem-source*' holds the
  ;; LOAD pathname (no extension; the loader picks .com or .scm), the source
  ;; found by display-proof--source ends in .scm.
  (let* ((i (let loop ((k (- (string-length path) 1)))
              (cond ((< k 0) 0) ((char=? (string-ref path k) #\/) (+ k 1)) (else (loop (- k 1))))))
         (b (substring path i (string-length path)))
         (n (string-length b)))
    (if (and (> n 4) (member (substring b (- n 4) n) '(".scm" ".com" ".bin")))
        (substring b 0 (- n 4))
        b)))

;; the load-list key certificates.scm files a proof file under: its path below
;; *prover-dir*, without the extension (theorem-library/goursat)
(define (display-proof--file-key src)
  (let* ((pd *prover-dir*) (n (string-length pd))
         (rel (if (and (> (string-length src) n) (string=? (substring src 0 n) pd))
                  (substring src n (string-length src))
                  (string-append "theorem-library/" (display-proof--basename src)))))
    (if (string-suffix? ".scm" rel) (substring rel 0 (- (string-length rel) 4)) rel)))

(define (display-proof--run-source! name)
  (display-proof--run-file! (display-proof--source name) (list name)))

;; Run the proof file SRC for the theorems NAMES (all proved in it): one run, every
;; requested record withheld, so the certified loader installs the file's other
;; proofs from their records and runs exactly these (display-proofs groups its
;; theorems by file and calls this once per file).
(define (display-proof--run-file! src names)
  (let* ((name (car names))
         (f (and src (display-proof--file-key src)))
         (store (and f (cert-read-file f)))
         ;; the file's certificate records MINUS the requested theorems': the
         ;; certified loader then installs every other proof from its record and
         ;; runs only these (goursat.scm has 60 proofs; the user waited on all
         ;; of them for one printout, 2026-10-05)
         (records (and store (filter (lambda (r) (not (memq (cert-rec-name r) names))) (cdr store)))))
    (if (not src) (error "display-proof: no proof script found for" name))
    (display ";; display-proof: no trace of ")
    (if (null? (cdr names)) (display name) (display (proof-tex--join (map symbol->string names) ", ")))
    (display (if (null? (cdr names)) " in this image; running its proof from " " in this image; running their proofs from "))
    (display src)
    (if store
        (begin (display " (the file's other ") (display (length records))
               (display " proofs installed from their certificates)")))
    (newline)
    ;; The file re-installs theorems this image already holds (certified): the
    ;; re-installs are INTENTIONAL here, so install-theorem!'s "already installed;
    ;; re-installing the same statement" warning is off for the names this file
    ;; sourced, and the duplicate list the load-end audit reads is restored
    ;; (the user, 2026-10-05: the warning read as if the stored proofs changed;
    ;; nothing on disk does -- certificates are written only by the tree loader).
    (let ((own (let ((base (display-proof--basename src)))
                 (hash-table-fold *theorem-source*
                                  (lambda (n path acc)
                                    (let ((p (if (string? path) path (->namestring path))))
                                      (if (string=? (display-proof--basename p) base) (cons n acc) acc)))
                                  '()))))
      ;; The file's `sp' / `qed' write the SAME proof-state globals the user's own
      ;; proof lives in: hold them for the run and give them back, also when the
      ;; run is escaped (the workspace budget stopped a 90 s run of
      ;; cauchy-convex-closed's file, 2026-10-05, and left ITS proof -- 3 open
      ;; goals -- where the user's had been).  fluid-let restores on a non-local exit.
      (fluid-let ((*vnb-loading* #t)
                  (*install-intentional-redefinitions* (append own *install-intentional-redefinitions*))
                  (*install-duplicates* *install-duplicates*)
                  (*ps* *ps*) (*proof-script* *proof-script*)
                  (*proof-hidden-citations* *proof-hidden-citations*)
                  (*proof-mints* *proof-mints*)
                  (*fresh-mark-at-last-record* *fresh-mark-at-last-record*)
                  (*witness-aliases* *witness-aliases*)
                  (*current-goal* *current-goal*)
                  (*sp-counter-snapshot* *sp-counter-snapshot*)
                  (*live-trace* *live-trace*)
                  (*vnb-undo-stack* *vnb-undo-stack*)
                  (*dg-journal* *dg-journal*)
                  (*vnb-write-certs* #f))            ; a printout rewrites no store
        (if store
            (cert--load-certified! f src (lambda () (extend-top-level-environment *driver-kit-env*))
                                   'on records)
            (load src (extend-top-level-environment *driver-kit-env*)))))
    (for-each (lambda (name)
                (if (not (hash-table-ref/default *proof-live-trace* name #f))
                    (error "display-proof: the file ran but left no trace for" name src)))
              names)
    src))

;;; (display-proof 'NAME "path.pdf")            the proof
;;; (display-proof 'NAME "path.pdf" 'with-defs)  prefixed by the definitions of the
;;;                                              statement's defined heads
;;; (display-proof 'NAME "path.pdf" 'with-defs 2) ... and of those definitions' heads
;;; (display-proof 'NAME "path.pdf" 'with-types) ... with the implied types of the
;;;                                              statement's variables; combines with 'with-defs [n]
(define (display-proof name pdf-path . opts)
  (let loop ((o opts) (depth #f) (types #f) (infix *tex-infix?*) (title #f))
    (cond ((null? o)
           (if infix (tex-infix--ensure-table!))
           (fluid-let ((*proof-reader-with-defs* depth)
                       (*proof-reader-with-types* types)
                       (*tex-infix?* infix)
                       (*proof-reader-paper?* #t)
                       (*proof-reader-paper-title* title)
                       (*proof-reader-toc?* #t))
             (display-proof--to-pdf name pdf-path)))
          ;; 'infix: this printout through the optional infix layer (tex-infix.scm),
          ;; whatever (tex-infix! ...) says; 'no-infix: through the plain printer
          ((eq? (car o) 'infix) (loop (cdr o) depth types #t title))
          ((eq? (car o) 'no-infix) (loop (cdr o) depth types #f title))
          ((eq? (car o) 'with-defs)
           (if (and (pair? (cdr o)) (number? (cadr o)))
               (loop (cddr o) (cadr o) types infix title)
               (loop (cdr o) 1 types infix title)))
          ((eq? (car o) 'with-types) (loop (cdr o) depth #t infix title))
          ;; 'title TEXT: the paper's title in place of the theorem's name
          ((eq? (car o) 'title)
           (if (not (and (pair? (cdr o)) (string? (cadr o))))
               (error "display-proof: 'title wants a string after it"))
           (loop (cddr o) depth types infix (display-proofs--title-arg (cadr o))))
          (#t (error "display-proof: unknown option" (car o))))))
;;; A name that is not a theorem is said to be one, with the names that contain it
;;; (the user typed frechet-open-mapping, a FILE name, 2026-10-21, and was told "no
;;; proof script found": true, and no help).
(define (display-proof--near-names name)
  ;; the names containing it whole, else ranked by how many of its words (3 letters
  ;; or more) they contain: frechet-open-mapping finds open-mapping-theorem first
  (let* ((s (string-downcase (symbol->string name)))
         (all (theorem-names))
         (hits (filter (lambda (n) (string-search-forward s (symbol->string n) 0)) all)))
    (if (pair? hits) hits
        (let* ((words (filter (lambda (w) (>= (string-length w) 3)) (burst-string s #\- #t)))
               (score (lambda (n) (let ((ns (symbol->string n)))
                                    (length (filter (lambda (w) (string-search-forward w ns 0)) words)))))
               (scored (filter (lambda (p) (> (cdr p) 0)) (map (lambda (n) (cons n (score n))) all))))
          (map car (sort scored (lambda (a b) (> (cdr a) (cdr b)))))))))

(define (display-proof--check-name! name)
  (if (not (hash-table-ref/default *theorem-table* name #f))
      (let* ((near (display-proof--near-names name))
             (shown (list-head near (min 12 (length near)))))
        (display ";; display-proof: there is no theorem named ") (display name) (newline)
        (if (pair? shown)
            (begin
              (display ";; the closest names") (display (if (> (length near) 12) (string-append " (12 of " (number->string (length near)) ")") ""))
              (display ":") (newline)
              (for-each (lambda (n) (display ";;   ") (display n) (newline)) shown)))
        (error "display-proof: no theorem named" name))))

(define (display-proof--to-pdf name pdf-path)
  (display-proof--check-name! name)
  (load-option 'synchronous-subprocess)
  (if (not (hash-table-ref/default *proof-live-trace* name #f))
      (display-proof--run-source! name))
  (let* ((pdf  (->namestring (merge-pathnames pdf-path)))
         (base (let ((n (string-length pdf)))
                 (if (and (> n 4) (string-ci=? (substring pdf (- n 4) n) ".pdf")) (substring pdf 0 (- n 4)) pdf)))
         (tex  (string-append base ".tex"))
         (dir  (directory-namestring pdf)))
    (write-proof-reader name tex)
    ;; twice (a third time if the log asks) with the definitions block or the table of
    ;; contents: the later passes resolve the numbers (notes-72) and the contents
    (let ((cmd (string-append "pdflatex -interaction=nonstopmode -output-directory=" dir " " tex " > /dev/null 2>&1")))
      (if (or *proof-reader-with-defs* *proof-reader-toc?*)
          (proof-reader--latex-passes! cmd (string-append base ".log"))
          (run-shell-command cmd)))
    (cond ((file-exists? (string-append base ".pdf")) (string-append base ".pdf"))
          (else (display ";; display-proof: pdflatex produced no PDF (is it installed?); the TeX is ")
                (display tex) (newline)
                tex))))

;;; =======================================================================
;;; (display-proofs 'T1 ... 'Tn [options]) -- the user's request, 2026-12-08: ONE
;;; paper with the proofs of T1 ... Tn, the definitions and the results they use
;;; without proof in a preamble, the theorems ordered so that a theorem comes after
;;; every member of the set its proof needs.  Returns the PDF path (the .tex without
;;; pdflatex, saying so).
;;;
;;;   (display-proofs 'a 'b 'c)                       ~/vnb-proofs/proofs-a-and-2-more.pdf
;;;   (display-proofs 'a 'b 'pdf "/tmp/ab.pdf")       to that path
;;;   options: 'pdf PATH, 'with-defs [DEPTH] (on, depth 1, by default),
;;;            'with-types, 'infix / 'no-infix -- as display-proof says them.
;;;
;;; ORDER.  Tk needs Tj when Tj is in the transitive citation closure of Tk's proof
;;; (*proof-all-citations*, plus what the printed proof cites), the closure passing
;;; through theorems outside the set; a topological sort, ties in the caller's order.
;;; PREAMBLE.  Definitions: what display-proof 'with-defs prints, over all the
;;; proofs, each once.  Results used without proof here: every theorem a proof cites
;;; that the paper does not prove, numbered P1, P2, ...; axioms and definitional
;;; facts first, then the propositions proved elsewhere in the library, in load
;;; order.  BODY: Theorem 1 ... n, each its statement and proof as display-proof
;;; prints them; a citation of a member reads "Theorem j", of a preamble result "Pi".
;;; RUNNING: the certified theorems' files run first, each file ONCE with all its
;;; requested records withheld (display-proof--run-file!).  Nothing is written
;;; before every proof has run and every body is rendered.
;;; =======================================================================
(define display-proofs--option-words '(pdf with-defs with-types infix no-infix title))

;; a title given as "" (the Emacs prompt left empty) is no title: the default stands
(define (display-proofs--title-arg s)
  (if (string-null? (string-trim s)) #f s))

(define (display-proofs . args)
  (let split ((a args) (names '()))
    (cond ((or (null? a) (memq (car a) display-proofs--option-words))
           (let loop ((o a) (pdf #f) (depth 1) (types #f) (infix *tex-infix?*) (title #f))
             (cond ((null? o)
                    (if (not (and (exact-nonnegative-integer? depth) (>= depth 1)))
                        (error "display-proofs: the definitions depth must be 1 or more:" depth))
                    (if infix (tex-infix--ensure-table!))
                    (fluid-let ((*proof-reader-with-defs* depth)
                                (*proof-reader-with-types* types)
                                (*tex-infix?* infix)
                                (*proof-reader-paper?* #t)
                                (*proof-reader-paper-title* title))
                      (display-proofs--to-pdf (reverse names) pdf)))
                   ((eq? (car o) 'pdf)
                    (if (not (and (pair? (cdr o)) (string? (cadr o))))
                        (error "display-proofs: 'pdf wants a path string after it"))
                    (loop (cddr o) (cadr o) depth types infix title))
                   ;; 'title TEXT: the paper's title in place of the default
                   ((eq? (car o) 'title)
                    (if (not (and (pair? (cdr o)) (string? (cadr o))))
                        (error "display-proofs: 'title wants a string after it"))
                    (loop (cddr o) pdf depth types infix (display-proofs--title-arg (cadr o))))
                   ((eq? (car o) 'infix) (loop (cdr o) pdf depth types #t title))
                   ((eq? (car o) 'no-infix) (loop (cdr o) pdf depth types #f title))
                   ((eq? (car o) 'with-defs)
                    (if (and (pair? (cdr o)) (number? (cadr o)))
                        (loop (cddr o) pdf (cadr o) types infix title)
                        (loop (cdr o) pdf 1 types infix title)))
                   ((eq? (car o) 'with-types) (loop (cdr o) pdf depth #t infix title))
                   (else (error "display-proofs: unknown option" (car o))))))
          ;; a list of names is accepted too: (display-proofs '(a b c) 'pdf "x.pdf")
          ((and (pair? (car a)) (list? (car a))) (split (cdr a) (append (reverse (car a)) names)))
          ((symbol? (car a)) (split (cdr a) (cons (car a) names)))
          (else (error "display-proofs: not a theorem name:" (car a))))))

;; NAMES without repeats, first occurrence kept
(define (display-proofs--dedup names)
  (let loop ((l names) (acc '()))
    (cond ((null? l) (reverse acc))
          ((memq (car l) acc) (loop (cdr l) acc))
          (else (loop (cdr l) (cons (car l) acc))))))

(define (display-proofs--replace-all s old new)
  (let ((n (string-length old)))
    (let loop ((start 0) (acc '()))
      ;; searched in the tail: in this image string-search-forward refuses a start
      ;; other than 0 ("not in the correct range")
      (let ((i (let ((j (string-search-forward old (substring s start (string-length s)) 0)))
                 (and j (+ j start)))))
        (if i
            (loop (+ i n) (cons new (cons (substring s start i) acc)))
            (apply string-append (reverse (cons (substring s start (string-length s)) acc))))))))

;; every theorem reachable from the citations FIRST (NAME's own) through
;; *proof-all-citations*, a companion (-rev, view) also through its source
(define (display-proofs--closure first)
  (let ((seen (make-strong-eqv-hash-table)))
    (let walk ((todo first))
      (if (pair? todo)
          (let ((c (car todo)))
            (if (hash-table-ref/default seen c #f)
                (walk (cdr todo))
                (begin
                  (hash-table-set! seen c #t)
                  (walk (append (let ((src (pd-source-of c))) (if src (list src) '()))
                                (proof-all-citations-of c)
                                (cdr todo))))))))
    seen))

;; the members of NAMES ordered so that each comes after the members its proof needs
;; (CITED: name -> what its printed proof cites); ties keep the caller's order
(define (display-proofs--order names cited)
  (let* ((needs (map (lambda (n)
                       (let ((cl (display-proofs--closure
                                  (append (proof-all-citations-of n)
                                          (let ((p (assq n cited))) (if p (cdr p) '()))))))
                         (cons n (filter (lambda (m) (and (not (eq? m n)) (hash-table-ref/default cl m #f)))
                                         names))))
                     names)))
    ;; a cycle (A needs B and B needs A) cannot come from a load; say so if it does
    (for-each (lambda (p)
                (for-each (lambda (m)
                            (if (memq (car p) (cdr (assq m needs)))
                                (error "display-proofs: a citation cycle between" (car p) m)))
                          (cdr p)))
              needs)
    (let loop ((left names) (out '()))
      (if (null? left)
          (reverse out)
          (let ((next (find (lambda (n) (every (lambda (m) (memq m out)) (cdr (assq n needs)))) left)))
            (if (not next) (error "display-proofs: no theorem can come next (a cycle) among" left))
            (loop (delete next left) (cons next out)))))))

;; run the files of the theorems with no trace here: grouped by file, each file once
(define (display-proofs--run-files! names)
  (let* ((todo (filter (lambda (n) (not (hash-table-ref/default *proof-live-trace* n #f))) names))
         (groups (let loop ((ns todo) (acc '()))       ; ((src name ...) ...), first-occurrence order
                   (if (null? ns)
                       (reverse (map (lambda (g) (cons (car g) (reverse (cdr g)))) acc))
                       (let ((src (display-proof--source (car ns))))
                         (if (not src) (error "display-proofs: no proof script found for" (car ns)))
                         (let ((g (assoc src acc)))
                           (if g
                               (begin (set-cdr! g (cons (car ns) (cdr g))) (loop (cdr ns) acc))
                               (loop (cdr ns) (cons (list src (car ns)) acc)))))))))
    (for-each
     (lambda (g)
       (let ((failure
              (call-with-current-continuation
               (lambda (k)
                 (with-exception-handler
                  (lambda (e) (k e))                       ; a warning does not come here
                  (lambda () (display-proof--run-file! (car g) (cdr g)) #f))))))
         (if failure
             (error (string-append "display-proofs: running the proof"
                                   (if (null? (cddr g)) " of " "s of ")
                                   (proof-tex--join (map symbol->string (cdr g)) ", ")
                                   " from " (car g) " failed: "
                                   (if (condition? failure) (condition/report-string failure)
                                       (call-with-output-string (lambda (p) (write failure p)))))))))
     groups)
    (length groups)))

(define (display-proofs--default-pdf names)
  (string-append (get-environment-variable "HOME") "/vnb-proofs/proofs-"
                 (symbol->string (car names))
                 (if (null? (cdr names)) ""
                     (string-append "-and-" (number->string (length (cdr names))) "-more"))
                 ".pdf"))

;; the load-order position of each proven theorem (*proven-theorem-names* is newest first)
(define (display-proofs--load-index)
  (let ((ht (make-strong-eqv-hash-table)))
    (let loop ((l (reverse *proven-theorem-names*)) (i 0))
      (if (pair? l)
          (begin (if (not (hash-table-ref/default ht (car l) #f)) (hash-table-set! ht (car l) i))
                 (loop (cdr l) (+ i 1)))))
    ht))

;; one result used without proof: "P3 (proposition name). statement"
(define (display-proofs--p-tex c)
  (let ((stmt (hash-table-ref/default *theorem-table* c #f)))
    (string-append
     "\\par\\medskip\\noindent\\refstepcounter{vnbpref}\\label{" (proof-reader--ref-key c) "}"
     "\\textbf{\\thevnbpref} (" (proof-reader--cite-noun c)
     " \\texttt{" (proof-tex--escape-tt (symbol->string c)) "}).\\;"
     (fluid-let ((*tex-variable-names* (proof-reader--variable-names stmt '())))
       (proof-reader--statement stmt))
     "\n")))

;; The preamble: Definitions, then Results used without proof here.  ITEMS is the
;; ordered list of (NAME BODY CITED SHOWN).  -> (TEX P-NAMES REMARK-NAMES)
(define (display-proofs--preamble items)
  (let* ((set (map car items))
         (cited (display-proofs--dedup
                 (filter (lambda (c) (not (memq c set))) (apply append (map caddr items)))))
         (source (cons 'LIST
                       (apply append
                              (map (lambda (it)
                                     (cons (lookup-theorem (car it))
                                           (append (cadddr it)
                                                   (filter (lambda (x) x)
                                                           (map (lambda (c) (and (symbol? c) (hash-table-ref/default *theorem-table* c #f)))
                                                                (caddr it))))))
                                   items))))
         (parts (proof-reader--block-parts source cited))
         (defs (car parts))
         (props (cadr parts))
         (idx (display-proofs--load-index))
         (proved-elsewhere? (lambda (c) (memq (provenance-of c) '(proven certified))))
         (axs (filter (lambda (c) (not (proved-elsewhere? c))) props))
         (prs (sort (filter proved-elsewhere? props)
                    (lambda (a b) (< (hash-table-ref/default idx a 1000000000)
                                     (hash-table-ref/default idx b 1000000000)))))
         (pnote (string-append (proof-reader--primitive-note (list source defs))
                              (proof-reader--types-note (list source defs))
                              (proof-reader--rn-note (list source defs))
                              ;; LP-NOTE: each item's recorded formulas (its statement when none)
                              (proof-reader--measure-note
                               (append
                                (apply append
                                       (map (lambda (it)
                                              (proof-reader--note-items
                                               (lookup-theorem (car it))
                                               (if (and (pair? (cddddr it)) (pair? (car (cddddr it))))
                                                   (car (cddddr it))
                                                   '())
                                               '() '()))
                                            items))
                                (proof-reader--note-items #f '() props defs))))))
    (fluid-let ((*proof-reader-numbered* #t))
      (cons
       (string-append
        (if (pair? defs)
            (string-append (proof-reader--section "Definitions")
                           (if (proof-reader--has-numeral? source) proof-reader--numeral-note "")
                           pnote
                           (apply string-append
                                  (map (lambda (d) (string-append (proof-reader--definition-tex d)
                                                                  (proof-reader--remarks-tex (car d))))
                                       defs)))
            (if (string=? pnote "") "" (string-append (proof-reader--section "Notation") pnote)))
        (if (pair? props)
            (string-append
             (proof-reader--section "Results used without proof here")
             "\\noindent The proofs below cite these results; this paper states them and does not prove them.\n"
             (if (pair? axs)
                 (string-append "\\par\\medskip\\noindent\\emph{Axioms and definitional facts.}\\par\n"
                                (apply string-append (map display-proofs--p-tex axs)))
                 "")
             (if (pair? prs)
                 (string-append "\\par\\medskip\\noindent\\emph{Propositions proved elsewhere in the library.}\\par\n"
                                (apply string-append (map display-proofs--p-tex prs)))
                 ""))
            "")
        "\\bigskip\n\n")
       (list (append axs prs)
             (apply append (map (lambda (d) (proof-reader--remarks-of (car d))) defs)))))))

;; a member's body, as display-proof prints it, under the paper's Theorem head
(define (display-proofs--theorem-body name body)
  (let* ((head (proof-reader--stmt-open name))
         (n (string-length head)))
    (if (not (and (>= (string-length body) n) (string=? (substring body 0 n) head)))
        (error "display-proofs: the printout of" name "does not open with its statement"))
    (let* ((rest (substring body n (string-length body)))
           (e (string-search-forward (proof-reader--stmt-close name) rest 0)))
      (string-append "\\begin{vnbtheorem}[" (proof-tex--escape-tt (symbol->string name)) "]"
                     "\\label{" (proof-reader--ref-key name) "}"
                     (substring rest 0 e) "\\end{vnbtheorem}"
                     (substring rest (+ e (string-length (proof-reader--stmt-close name))) (string-length rest))))))

;; the citation links: a member's reads "Theorem j", a preamble result's "Pi", a
;; Remark's (an instance theorem printed after a definition) "Remark k"
(define (display-proofs--retarget text set p-names remarks)
  (let* ((link (lambda (c noun)
                 (let ((k (proof-reader--ref-key c)))
                   (string-append "\\hyperref[" k "]{" noun "\\ref*{" k "}}"))))
         (cap (lambda (s) (string-append (string (char-upcase (string-ref s 0))) (substring s 1 (string-length s)))))
         (text (fold-left (lambda (t m) (display-proofs--replace-all
                                          t (link m (string-append (cap (proof-reader--cite-noun m)) "~"))
                                          (link m "Theorem~")))
                          text set)))
    (fold-left (lambda (t r) (display-proofs--replace-all
                              t (link r (string-append (cap (proof-reader--cite-noun r)) "~"))
                              (link r "Remark~")))
               (fold-left (lambda (t p) (display-proofs--replace-all
                                         t (link p (string-append (cap (proof-reader--cite-noun p)) "~"))
                                         (link p "")))
                          text p-names)
               remarks)))

;; the paper's TeX: every proof run and every body rendered first (nothing is
;; written until the whole text exists).  -> the TeX string
(define (display-proofs--tex names)
  (fluid-let ((*tex-display-fit?* *proof-reader-fit?*)
              (*tex-arith-flat?* *proof-reader-fit?*)
              (*proof-reader-paper-prefix* (proof-reader--key-part (symbol->string (car names))))
              (*proof-reader-paper-set* names))
    (let* ((rendered (map (lambda (n)
                            (proof-reader--body+
                             n (lambda (body)
                                 (list n body (reverse *proof-reader-cited*)
                                       (if (pair? *proof-reader-shown-forms*) (reverse *proof-reader-shown-forms*) '())
                                       ;; LP-NOTE: the top-level formulas with their renamings
                                       (if (pair? *proof-reader-note-forms*) (reverse *proof-reader-note-forms*) '())))))
                          names))
           (order (display-proofs--order names (map (lambda (r) (cons (car r) (caddr r))) rendered)))
           (items (map (lambda (n) (assq n rendered)) order))
           (pre (fluid-let ((*proof-reader-instance-index* (proof-reader--instance-index))
                            (*proof-reader-toc?* #t))
                  (display-proofs--preamble items)))
           (p-names (cadr pre))
           (remarks (caddr pre))
           (doc-pre (let* ((p (proof-reader--preamble))
                           (k (string-search-forward "\\begin{document}" p 0)))
                      (string-append (substring p 0 k)
                                     "\\newtheorem{vnbtheorem}{Theorem}\n"
                                     "\\newcounter{vnbpref}\\renewcommand{\\thevnbpref}{P\\arabic{vnbpref}}\n"
                                     (substring p k (string-length p))))))
      (string-append
       doc-pre
       (proof-reader--title-tex
        (if (null? (cdr order))
            (proof-tex--escape-tt (symbol->string (car order)))
            (string-append "Proofs of " (number->string (length order)) " theorems")))
       proof-reader--toc-tex
       (if (null? (cdr order))
           ""
           (string-append "\\noindent In this order, each after the theorems its proof needs: "
                          (proof-tex--join
                           (let loop ((l order) (i 1) (acc '()))
                             (if (null? l) (reverse acc)
                                 (loop (cdr l) (+ i 1)
                                       (cons (string-append "Theorem " (number->string i) " (\\texttt{"
                                                            (proof-tex--escape-tt (symbol->string (car l))) "})")
                                             acc))))
                           ", ")
                          ".\n\n"))
       (display-proofs--retarget (car pre) order p-names remarks)
       ;; one section per theorem, in the table of contents and the PDF bookmarks
       (proof-tex--join
        (let loop ((l items) (j 1) (acc '()))
          (if (null? l)
              (reverse acc)
              (let* ((it (car l))
                     (nm (symbol->string (car it)))
                     (head (fluid-let ((*proof-reader-toc?* #t))
                             (proof-reader--section
                              (string-append "Theorem " (number->string j) " (\\texttt{" (proof-tex--escape-tt nm) "})")
                              (string-append "Theorem " (number->string j) " (" (proof-reader--pdf-text nm) ")")))))
                (loop (cdr l) (+ j 1)
                      (cons (string-append
                             head
                             (display-proofs--retarget (display-proofs--theorem-body (car it) (cadr it))
                                                       order p-names remarks))
                            acc)))))
        "\n")
       "\\end{document}\n"))))

(define (display-proofs--to-pdf names pdf-path)
  (let ((names (display-proofs--dedup names)))
    (if (null? names) (error "display-proofs: no theorem named"))
    (for-each display-proof--check-name! names)
    (load-option 'synchronous-subprocess)
    (display-proofs--run-files! names)
    (let* ((tex-text (display-proofs--tex names))
           (pdf  (->namestring (merge-pathnames (or pdf-path (display-proofs--default-pdf names)))))
           (base (let ((n (string-length pdf)))
                   (if (and (> n 4) (string-ci=? (substring pdf (- n 4) n) ".pdf")) (substring pdf 0 (- n 4)) pdf)))
           (tex  (string-append base ".tex"))
           (out  (string-append base ".pdf"))
           (dir  (directory-namestring pdf)))
      (tex--ensure-directory! dir)
      (call-with-output-file tex (lambda (port) (write-string tex-text port)))
      ;; an old PDF at the path must not pass for this one
      (if (file-exists? out) (delete-file out))
      ;; twice, a third time if the log asks: the later passes resolve the numbers
      ;; (Definition k, Pi, Theorem j) and the table of contents
      (let ((cmd (string-append "pdflatex -interaction=nonstopmode -output-directory=" dir " " tex " > /dev/null 2>&1")))
        (proof-reader--latex-passes! cmd (string-append base ".log")))
      (cond ((file-exists? out) out)
            (else (display ";; display-proofs: pdflatex produced no PDF (is it installed?); the TeX is ")
                  (display tex) (newline)
                  tex)))))
