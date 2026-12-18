;;; core-replay.scm -- the CORE REPLAYER (core replay, design step 4) and the
;;; prover-side API the Emacs surface calls.
;;;
;;; Design: docs/core-replay-design-2026-11-05.md (s.1 the core, s.3, s.4, s.5 step 4).
;;; Format:  docs/core-page-format.md (the contract, as a specification).
;;;
;;; A CORE PAGE is DATA: a statement and a list of steps, each one call of one kernel
;;; entry point at one named node, with the sequent of that node and the hypothesis
;;; sequents the call produced.  This file re-creates the proof from the page:
;;;
;;;   (core-replay-page PAGE)  ->  (core-replayed N)  |  (refused K CMD REASON)
;;;
;;; on a FRESH proof state, inside a `fluid-let' of every global a proof writes, so
;;; that nothing it does is visible afterwards (no theorem is installed, the fresh
;;; counter, the mint log, the journal and the check counters are restored).
;;;
;;; What it checks, per step K:
;;;   1. the step is well formed and numbered K, its command is one of the core names
;;;      in the DISPATCH TABLE below (no `eval', ever: a command that is not in the
;;;      table is refused, whatever it is);
;;;   2. the page node N it names maps to a replay node (the NODE MAP, matched by
;;;      sequent up to alpha and the mint map, never by number), and that node's
;;;      sequent is the recorded one;
;;;   3. if the replay node is already justified by an inference whose hypotheses are
;;;      the recorded ones, the step is accepted WITHOUT RUNNING (hash-consing; a
;;;      chain); if it is already GROUNDED by another inference it is skipped and
;;;      counted (design R2);
;;;   4. otherwise the entry point is called with the step's arguments (mint names
;;;      mapped to this session's names; `ineq' premises resolved from FORMULAS to
;;;      this node's indices), and the hypothesis sequents of the inferences the call
;;;      recorded must equal the recorded ones, in order, up to alpha and the map;
;;;   5. at a step whose recorded hypotheses mention a page mint not yet mapped, the
;;;      map is LEARNED from the produced hypotheses, and must stay a bijection.
;;; Then, as `qed' does, the root must be grounded.
;;;
;;; Trust: none added.  The replayer calls the same entry points the tactics call,
;;; under the same checkers; it calls no `dg-apply-rule!' itself, so
;;; *kernel-caller-files* is unchanged, and it is in no kernel-hash file.

;;; -----------------------------------------------------------------------
;;; Where pages live.  The exam writes <tree>/core-pages/NAME.core (core-capture.scm);
;;; the hand-written fixtures of the suite are in <tree>/test-core-pages/ and are named
;;; core-fixture-*, so they can never shadow a theorem's page.
(define *core-pages-dirs*
  (list (string-append *prover-dir* "core-pages/")
        (string-append *prover-dir* "test-core-pages/")))

(define (cr--file-name name)              ; as core-capture.scm `cc--page-path' spells it
  (list->string (append-map (lambda (ch) (if (char=? ch #\/) (string->list "%2F") (list ch)))
                            (string->list (symbol->string name)))))

;;; NAME.core, else NAME.core.gz (the exam compresses its pages at load end).
(define (core-page-path name)
  (let ((f (cr--file-name name)))
    (let loop ((ds *core-pages-dirs*))
      (cond ((null? ds) #f)
            ((file-exists? (string-append (car ds) f ".core")) (string-append (car ds) f ".core"))
            ((file-exists? (string-append (car ds) f ".core.gz")) (string-append (car ds) f ".core.gz"))
            (#t (loop (cdr ds)))))))

(define (cr--shell-quote s)
  (string-append "'" (apply string-append
                            (map (lambda (ch) (if (char=? ch #\') "'\\''" (string ch))) (string->list s)))
                 "'"))

;;; `run-shell-command' (gzip) is unassigned until this option is loaded; loaded here,
;;; once, so that an interactive core-page-text prints no `;Loading' lines.
(load-option 'synchronous-subprocess)

;;; -----------------------------------------------------------------------
;;; THE PAGE READER (CORE-GC, 2026-11-11).  MIT's `read' allocated about 1.5 KB per
;;; character of a page (68 GB for the 44 MB of pages of a 250-file slice, 70 s; most
;;; of it is the reader's case folding, `string-downcase' costing ~8 KB per token).
;;; A page is lists, symbols and exact numbers (docs/core-page-format.md s.1), which
;;; this reader reads from the page's BYTES: a comment line (;), `(' `)' and the
;;; dotted tail ` . ', a |barred| symbol (escapes \| and \\), a string (escapes \"
;;; and \\), and a bare token -- a number when `string->number' reads it, else a
;;; symbol.  Anything else -- a byte beyond ASCII, `#', a quote character, a bracket,
;;; another escape, or an upper-case letter in a bare token (which `read' would fold)
;;; -- makes it give up, and the caller reads the text with MIT's `read', so the datum
;;; is always the one `read' returns (checked on 1608 pages: equal?, 0 fallbacks).
;;; (cr--fast-read-bytes BV) -> the first datum of BV, or the symbol
;;; cr--fast-read-failed.
(define (cr--fast-read-bytes bv)
  (let ((n (bytevector-length bv)) (i 0))
    (define (fail) (cr--fast-read-escape 'cr--fast-read-failed))
    (define (byte j) (bytevector-u8-ref bv j))
    (define (ascii-string start end)      ; `utf8->string' of an ASCII range, which it
      (let ((str (make-string (- end start))))   ; does with an 8 KB buffer per call
        (do ((j start (+ j 1))) ((= j end) str)
          (string-set! str (- j start) (integer->char (bytevector-u8-ref bv j))))))
    (define (ws? c) (or (= c 32) (= c 10) (= c 9) (= c 13) (= c 12) (= c 11)))
    (define (delimiter? c)                ; whitespace ( ) ; " |
      (or (ws? c) (= c 40) (= c 41) (= c 59) (= c 34) (= c 124)))
    (define (bad-in-token? c)             ; \ # ' ` , [ ] { }, A-Z, non-ASCII
      (or (= c 92) (= c 35) (= c 39) (= c 96) (= c 44) (= c 91) (= c 93) (= c 123) (= c 125)
          (and (>= c 65) (<= c 90)) (> c 126) (< c 32)))
    (define (skip!)
      (let loop ()
        (if (< i n)
            (let ((c (byte i)))
              (cond ((ws? c) (set! i (+ i 1)) (loop))
                    ((= c 59)                                   ; ; to end of line
                     (let eol () (if (and (< i n) (not (= (byte i) 10)))
                                     (begin (set! i (+ i 1)) (eol))))
                     (loop))
                    (#t #t))))))
    (define (quoted close)                ; I is just after the opening byte; -> string
      (let ((start i))
        (let loop ((plain #t))
          (if (>= i n) (fail))
          (let ((c (byte i)))
            (cond ((> c 126) (fail))
                  ((= c close)
                   (set! i (+ i 1))
                   (if plain
                       (ascii-string start (- i 1))
                       (let ((out (open-output-string)))      ; rare: unescape
                         (let un ((j start))
                           (if (< j (- i 1))
                               (let ((d (byte j)))
                                 (if (= d 92)
                                     (begin (write-char (integer->char (byte (+ j 1))) out) (un (+ j 2)))
                                     (begin (write-char (integer->char d) out) (un (+ j 1)))))))
                         (get-output-string out))))
                  ((= c 92)
                   (if (>= (+ i 1) n) (fail))
                   (let ((d (byte (+ i 1))))
                     (if (not (or (= d close) (= d 92))) (fail))
                     (set! i (+ i 2)) (loop #f)))
                  (#t (set! i (+ i 1)) (loop plain)))))))
    (define (datum)
      (skip!)
      (if (>= i n) (fail))
      (let ((c (byte i)))
        (cond
         ((= c 40)                                              ; (
          (set! i (+ i 1))
          (let ((head (cons #f '())))
            (let loop ((tail head))
              (skip!)
              (if (>= i n) (fail))
              (let ((c (byte i)))
                (cond ((= c 41) (set! i (+ i 1)) (cdr head))   ; )
                      ((and (= c 46) (< (+ i 1) n) (delimiter? (byte (+ i 1))))   ; .
                       (if (eq? tail head) (fail))              ; "(. x)": an error for `read' too
                       (set! i (+ i 1))
                       (let ((d (datum)))
                         (skip!)
                         (if (not (and (< i n) (= (byte i) 41))) (fail))
                         (set! i (+ i 1))
                         (set-cdr! tail d)
                         (cdr head)))
                      (#t (let ((cell (cons (datum) '())))
                            (set-cdr! tail cell)
                            (loop cell))))))))
         ((= c 41) (fail))
         ((= c 124) (set! i (+ i 1)) (string->symbol (quoted 124)))   ; |
         ((= c 34) (set! i (+ i 1)) (quoted 34))                       ; "
         ((bad-in-token? c) (fail))
         (#t
          (let ((start i))
            (let loop ()
              (if (and (< i n) (not (delimiter? (byte i))))
                  (begin (if (bad-in-token? (byte i)) (fail))
                         (set! i (+ i 1)) (loop))))
            (if (and (< i n) (= (byte i) 124)) (fail))
            (let ((tok (ascii-string start i)))
              (or (string->number tok 10)
                  (string->symbol tok))))))))
    (call-with-current-continuation
     (lambda (k)
       (fluid-let ((cr--fast-read-escape k))
         (datum))))))
(define cr--fast-read-escape #f)

;;; The datum of the page BYTES: the fast reader, else MIT's `read' of their text.
(define *cr-fast-read-fallbacks* 0)
(define (cr--read-page-bytes bv)
  (let ((d (cr--fast-read-bytes bv)))
    (if (eq? d 'cr--fast-read-failed)
        (begin (set! *cr-fast-read-fallbacks* (+ *cr-fast-read-fallbacks* 1))
               (read (open-input-string (utf8->string bv))))
        d)))

;;; The datum of a plain page FILE (the exam's read-back at qed, core-capture.scm).
(define (core-page-read-plain-file p)
  (let* ((port (open-binary-input-file p))
         (bv (read-bytevector (file-length p) port)))
    (close-port port)
    (cr--read-page-bytes (if (eof-object? bv) (bytevector) bv))))

;;; The datum of a page file, plain or gzipped (gzip -dc through a string port).
(define (cr--read-page-file p)
  (if (string-suffix? ".gz" p)
      (begin
        (load-option 'synchronous-subprocess)
        (let ((text (call-with-output-string
                     (lambda (port)
                       (run-shell-command (string-append "gzip -dc " (cr--shell-quote p) " < /dev/null")
                                          'output port)))))
          (read (open-input-string text))))
      (call-with-input-file p read)))

;;; The page as the reader returns it, EXPANDED (s.1a of the format: every shared or
;;; difference-written sequent replaced by its full form), or #f when there is no file.
;;; A file that does not hold a (core-page ...) form is an error, not a missing page.
(define (core-page-read name)
  (let ((p (core-page-path name)))
    (and p
         (let ((d (cr--read-page-file p)))
           (if (and (pair? d) (eq? (car d) 'core-page))
               (core-page-expand d)
               (error "core-page-read: not a (core-page ...) form:" p))))))

;;; -----------------------------------------------------------------------
;;; THE COMPACT FORMS (docs/core-page-format.md s.1a).  Every SEQUENT form of the page
;;; -- a step's sequent field, each element of its hyps -- is numbered 1, 2, ... in
;;; reading order.  (sequent-ref J) is sequent J; (sequent-delta J (drop I ...) (add A
;;; ...) [GOAL]) has the assumptions A ... followed by sequent J's assumptions without
;;; the 0-based positions I (strictly increasing), and goal GOAL, else J's goal.  The
;;; expansion returns the page with every such form replaced by a full (sequent ASMS
;;; GOAL); a reference to the same number is the SAME (eq) form, which the replayer
;;; uses to find the node of a step without a search.  A form that does not resolve
;;; becomes (sequent-invalid FORM), and the step that holds it is refused.  A page
;;; with full forms only is returned with its forms unchanged.
(define (cr--drop-positions l ps)
  (let loop ((l l) (i 0) (ps ps) (acc '()))
    (cond ((null? l) (and (null? ps) (reverse acc)))
          ((and (pair? ps) (= (car ps) i)) (loop (cdr l) (+ i 1) (cdr ps) acc))
          (#t (loop (cdr l) (+ i 1) ps (cons (car l) acc))))))

(define (cr--increasing-naturals? l)
  (let loop ((l l) (prev -1))
    (or (null? l)
        (and (exact-nonnegative-integer? (car l)) (> (car l) prev) (loop (cdr l) (car l))))))

(define (core-page-expand page)
  (if (not (and (pair? page) (eq? (car page) 'core-page) (list? page)))
      page
      (let ((table (make-strong-eqv-hash-table)) (n 0))
        (define (lookup j) (and (exact-positive-integer? j) (hash-table-ref/default table j #f)))
        (define (resolve f)
          (cond ((and (pair? f) (eq? (car f) 'sequent)) f)
                ((and (pair? f) (eq? (car f) 'sequent-ref) (pair? (cdr f)) (null? (cddr f)))
                 (lookup (cadr f)))
                ((and (pair? f) (eq? (car f) 'sequent-delta) (list? f) (memv (length f) '(4 5)))
                 (let ((b (lookup (cadr f))) (drop (caddr f)) (add (cadddr f)))
                   (and b
                        (pair? drop) (eq? (car drop) 'drop) (list? drop) (cr--increasing-naturals? (cdr drop))
                        (pair? add) (eq? (car add) 'add) (list? add)
                        (pair? (cdr b)) (list? (cadr b)) (pair? (cddr b))
                        (let ((kept (cr--drop-positions (cadr b) (cdr drop))))
                          (and kept
                               (list 'sequent (append (cdr add) kept)
                                     (if (= (length f) 5) (list-ref f 4) (caddr b))))))))
                (#t #f)))
        (define (seq-form? f)
          (and (pair? f) (memq (car f) '(sequent sequent-ref sequent-delta))))
        (define (number! f)
          (set! n (+ n 1))
          (let ((r (resolve f)))
            (if r (hash-table-set! table n r))
            (or r (list 'sequent-invalid f))))
        (define (step-field x)
          (cond ((seq-form? x) (number! x))
                ((and (pair? x) (eq? (car x) 'hyps) (list? x))
                 (cons 'hyps (map (lambda (h) (if (seq-form? h) (number! h) h)) (cdr x))))
                (#t x)))
        (cons* 'core-page (cadr page)
               (map (lambda (fld)
                      (if (and (pair? fld) (eq? (car fld) 'step) (list? fld)
                               (pair? (cdr fld)) (pair? (cddr fld)) (pair? (cdddr fld)))
                          ;; (step K (at-node N) CMD field ...): the command is not a field
                          (cons* 'step (cadr fld) (caddr fld) (cadddr fld) (map step-field (cddddr fld)))
                          fld))
                    (cddr page))))))

;;; -----------------------------------------------------------------------
;;; Page accessors (unknown fields are ignored, as the contract requires).
(define (cp--field forms tag)
  (let loop ((fs forms))
    (cond ((null? fs) #f)
          ((and (pair? (car fs)) (eq? (caar fs) tag)) (car fs))
          (#t (loop (cdr fs))))))
(define (cp-name page) (cadr page))
(define (cp-statement page) (let ((f (cp--field (cddr page) 'statement))) (and f (cadr f))))
(define (cp-kernel-hash page) (let ((f (cp--field (cddr page) 'kernel-hash))) (and f (cadr f))))
(define (cp-mints page) (let ((f (cp--field (cddr page) 'mints))) (if f (cdr f) '())))
(define (cp-steps page)
  (filter (lambda (f) (and (pair? f) (eq? (car f) 'step))) (cddr page)))

;;; A step: (step K (at-node N) (CMD ARG ...) field ...).  The command is the form
;;; IMMEDIATELY after (at-node N); the fields after it are read by head.
(define (cps-k s) (and (pair? (cdr s)) (cadr s)))
(define (cps-node s)
  (and (pair? (cdr s)) (pair? (cddr s))
       (let ((a (caddr s)))
         (and (pair? a) (eq? (car a) 'at-node) (pair? (cdr a)) (cadr a)))))
(define (cps-cmd s) (and (pair? (cdr s)) (pair? (cddr s)) (pair? (cdddr s)) (cadddr s)))
(define (cps-rest s) (if (and (pair? (cdr s)) (pair? (cddr s)) (pair? (cdddr s))) (cddddr s) '()))
;;; (sequent (ASM ...) GOAL) -> (ASMS GOAL), or #f
(define (cr--seq-form f)
  (and (pair? f) (eq? (car f) 'sequent) (= (length f) 3) (list? (cadr f))
       (list (cadr f) (caddr f))))
(define (cps-sequent s) (let ((f (cp--field (cps-rest s) 'sequent))) (and f (cr--seq-form f))))
(define (cps-sequent-form s) (cp--field (cps-rest s) 'sequent))
(define (cps-hyp-forms s) (let ((f (cp--field (cps-rest s) 'hyps))) (if f (cdr f) '())))
(define (cps-invalid s)                  ; a compact form of the step that did not resolve
  (or (cp--field (cps-rest s) 'sequent-invalid)
      (find (lambda (h) (and (pair? h) (eq? (car h) 'sequent-invalid))) (cps-hyp-forms s))))
(define (cps-hyps s)
  (let ((f (cp--field (cps-rest s) 'hyps)))
    (and f (let ((l (map cr--seq-form (cdr f)))) (and (not (memq #f l)) l)))))

;;; -----------------------------------------------------------------------
;;; THE DISPATCH TABLE.  One row per core command:
;;;   (NAME ENTRY-POINTS ARG-KINDS PROCEDURE)
;;; ENTRY-POINTS names the kernel-map entries the row covers (coverage gate, check 8).
;;; ARG-KINDS: f = formula or term (mint names mapped), name = a symbol taken as is,
;;; nat = a nonnegative integer, f* = any number of formulas (`ineq' premises, resolved
;;; to this node's 1-based indices), t* = any number of terms.
;;; PROCEDURE takes the replay node and the converted arguments and returns what the
;;; entry point returns.  The entry points are referenced by name, resolved at call
;;; time; nothing is evaluated from the page.
(define *core-dispatch*
  (list
   (list 'di      '(pi-direct-inference!)        '()       (lambda (n) (pi-direct-inference! n)))
   (list 'ai      '(pi-antecedent-inference!)    '(f)      (lambda (n f) (pi-antecedent-inference! n f)))
   (list 'pbc     '(pi-proof-by-contradiction!)  '()       (lambda (n) (pi-proof-by-contradiction! n)))
   (list 'oi-l    '(pi-or-intro-left!)           '()       (lambda (n) (pi-or-intro-left! n)))
   (list 'oi-r    '(pi-or-intro-right!)          '()       (lambda (n) (pi-or-intro-right! n)))
   (list 'ew      '(pi-exists-witness!)          '(f)      (lambda (n t) (pi-exists-witness! n t)))
   (list 'ci      '(pi-cartesian-intro!)         '()       (lambda (n) (pi-cartesian-intro! n)))
   (list 'ti      '(pi-tuples-intro!)            '()       (lambda (n) (pi-tuples-intro! n)))
   (list 'ii      '(pi-intersection-intro!)      '()       (lambda (n) (pi-intersection-intro! n)))
   (list 'ui      '(pi-union-intro!)             '(nat)    (lambda (n k) (pi-union-intro! n k)))
   (list 'ni      '(pi-nn-induction!)            '()       (lambda (n) (pi-nn-induction! n)))
   (list 'tfi     '(pi-tfi!)                     '()       (lambda (n) (pi-tfi! n)))
   (list 'tfi3    '(pi-tfi3!)                    '()       (lambda (n) (pi-tfi3! n)))
   (list 'ass     '(pi-assumption!)              '()       (lambda (n) (pi-assumption! n)))
   (list 'ta      '(pi-theorem-assumption!)      '(name)   (lambda (n m) (pi-theorem-assumption! n m)))
   (list 'inst    '(pi-instantiate!)             '(f f)    (lambda (n f t) (pi-instantiate! n f t)))
   (list 'detach! '(pi-detach!)                  '(f)      (lambda (n f) (pi-detach! n f)))
   (list 'bc      '(pi-backchain!)               '(f)      (lambda (n f) (pi-backchain! n f)))
   (list 'cut     '(pi-cut!)                     '(f)      (lambda (n f) (pi-cut! n f)))
   (list 'wk      '(pi-weaken!)                  '(f)      (lambda (n f) (pi-weaken! n f)))
   (list 'ce      '(pi-cartesian-elim!)          '(f nat)  (lambda (n f k) (pi-cartesian-elim! n f k)))
   (list 'te      '(pi-tuples-elim!)             '(f nat)  (lambda (n f k) (pi-tuples-elim! n f k)))
   (list 'ie      '(pi-intersection-elim!)       '(f nat)  (lambda (n f k) (pi-intersection-elim! n f k)))
   (list 'ue      '(pi-union-elim!)              '(f)      (lambda (n f) (pi-union-elim! n f)))
   ;; `mac' addresses every macete by name, the two procedural decomposition macetes
   ;; of library.scm included (install-macete! puts them in the same table).
   (list 'mac     '(<elementary-macete> <macete:cartesian-decompose> <macete:tuple-equality-decompose>)
                  '(name)
                  (lambda (n m) (apply-macete! m n)))
   (list 'macm    '(<elementary-macete>)         '(name)
                  (lambda (n m) (fluid-let ((*macete-spawn-conditions?* #t)) (apply-macete! m n))))
   (list 'mac-h   '(apply-macete-to-assumption!) '(name f) (lambda (n m f) (apply-macete-to-assumption! m f n)))
   (list 'subst   '(pi-eq-subst!)                '(f)      (lambda (n e) (pi-eq-subst! n e)))
   (list 'rfl     '(pi-reflexivity!)             '()       (lambda (n) (pi-reflexivity! n)))
   (list 'qrfl    '(pi-quasi-reflexivity!)       '()       (lambda (n) (pi-quasi-reflexivity! n)))
   (list 'beta    '(pi-functoid-beta!)           '()       (lambda (n) (pi-functoid-beta! n)))
   (list 'lam-t   '(pi-lambda-type!)             '()       (lambda (n) (pi-lambda-type! n)))
   (list 'lam-b   '(pi-lambda-beta!)             '()       (lambda (n) (pi-lambda-beta! n)))
   (list 'lam-b-h '(pi-lambda-beta-hyp!)         '(f)      (lambda (n f) (pi-lambda-beta-hyp! n f)))
   (list 'nth-r   '(pi-nth-reduce!)              '()       (lambda (n) (pi-nth-reduce! n)))
   (list 'len-r   '(pi-length-reduce!)           '()       (lambda (n) (pi-length-reduce! n)))
   (list 'if-true '(pi-if-true!)                 '(f)      (lambda (n t) (pi-if-true! n t)))
   (list 'if-false '(pi-if-false!)               '(f)      (lambda (n t) (pi-if-false! n t)))
   (list 'sep-set '(pi-sep-sethood!)             '()       (lambda (n) (pi-sep-sethood! n)))
   (list 'sep-mi  '(pi-sep-mem-intro!)           '()       (lambda (n) (pi-sep-mem-intro! n)))
   (list 'sep-me  '(pi-sep-mem-elim!)            '(f)      (lambda (n f) (pi-sep-mem-elim! n f)))
   (list 'comp-mi '(pi-comp-mem-intro!)          '()       (lambda (n) (pi-comp-mem-intro! n)))
   (list 'comp-me '(pi-comp-mem-elim!)           '(f)      (lambda (n f) (pi-comp-mem-elim! n f)))
   (list 'iota-d  '(pi-iota-def!)                '(f)      (lambda (n t) (pi-iota-def! n t)))
   (list 'iota-e  '(pi-iota-in-elim!)            '(f)      (lambda (n t) (pi-iota-in-elim! n t)))
   (list 'bu-set  '(pi-big-union-sethood!)       '()       (lambda (n) (pi-big-union-sethood! n)))
   (list 'bu-mi   '(pi-big-union-mem-intro!)     '(f)      (lambda (n w) (pi-big-union-mem-intro! n w)))
   (list 'bu-me   '(pi-big-union-mem-elim!)      '(f)      (lambda (n f) (pi-big-union-mem-elim! n f)))
   ;; The oracles: one step each, certificate-checked (the user's decision).
   (list 'arith   '(pi-arith!)                   '()       (lambda (n) (pi-arith! n)))
   (list 'crs     '(pi-comm-ring-simplify!)      '()       (lambda (n) (pi-comm-ring-simplify! n)))
   (list 'rs      '(pi-ring-simplify!)           '()       (lambda (n) (pi-ring-simplify! n)))
   (list 'ineq    '(pi-ineq!)                    '(f*)
                  (lambda (n . fs) (pi-ineq! n (cr--premise-indices n fs))))
   (list 'sos     '(pi-sos!)                     '(t*)     (lambda (n . ts) (pi-sos! n ts)))))

;;; The structural core names: not steps of a page.  `sp' is the statement, `qed' the
;;; final check, `at-node' the node field.  Together with the 53 rows above: 56.
(define *core-structural* '(sp qed at-node))

;;; Entry points of the kernel map with no core command: unexercised in the library
;;; (reference/KERNEL-MAP.md).  A page cannot name them; a lowering that needs one
;;; must emit a command that is refused.
(define *core-refused-unexercised* '(pi-spec! pi-truth! pi-contraposit!))

(define (core-names) (append (map car *core-dispatch*) *core-structural*))

;;; -----------------------------------------------------------------------
;;; COVERAGE (suite check 8).  Every entry point of reference/kernel-map-static.sexp
;;; has a dispatch row or is on the refused-unexercised list.
(define (core-replay-kernel-entry-points)
  (let* ((p (string-append *prover-dir* "reference/kernel-map-static.sexp"))
         (d (call-with-input-file p read))
         (k (assq 'kernel d)))
    (if (not k) (error "core-replay: no (kernel ...) list in" p))
    (map car (cadr k))))

(define (core-replay-coverage-missing #!optional table refused)
  (let* ((tb (if (default-object? table) *core-dispatch* table))
         (rf (if (default-object? refused) *core-refused-unexercised* refused))
         (covered (append rf (append-map cadr tb))))
    (filter (lambda (e) (not (memq e covered))) (core-replay-kernel-entry-points))))

;;; -----------------------------------------------------------------------
;;; Refusal.  Inside a replay a refusal escapes to the replay's own continuation.
(define *cr--refuse-k* #f)
(define (cr--refuse! reason . irritants)
  (let ((msg (call-with-output-string
              (lambda (port)
                (display reason port)
                (for-each (lambda (x) (write-char #\space port) (cr--write-brief x port)) irritants)))))
    (if *cr--refuse-k* (*cr--refuse-k* msg) (error "core-replay refusal outside a replay:" msg))))

(define (cr--write-brief x port)
  (let ((s (call-with-output-string (lambda (p) (write x p)))))
    (write-string (if (> (string-length s) 300) (string-append (string-head s 297) "...") s) port)))

;;; Call THUNK; an error raised inside it becomes a refusal with the error's text.
(define (cr--guarded thunk)
  (let ((r (call-with-current-continuation
            (lambda (k)
              (with-exception-handler
               (lambda (e) (k (cons '%cr-error e)))
               (lambda () (cons '%cr-ok (thunk))))))))
    (if (eq? (car r) '%cr-ok)
        (cdr r)
        (cr--refuse! (string-append "the entry point raised: "
                                    (let ((e (cdr r)))
                                      (if (condition? e)
                                          (condition/report-string e)
                                          (call-with-output-string (lambda (p) (write e p))))))))))

;;; -----------------------------------------------------------------------
;;; Formulas, maps and comparison.
(define (cr--some p l) (cond ((null? l) #f) ((p (car l)) #t) (#t (cr--some p (cdr l)))))
(define (cr--all p l) (cond ((null? l) #t) ((p (car l)) (cr--all p (cdr l))) (#t #f)))

;;; Apply the mint map M (alist page-name -> session name) to a raw form.
;;; CORE-GC (2026-11-11): a subtree the map does not change is returned AS IS (eq),
;;; not copied: the result is `equal?' to the old copying walk's, and a step's whole
;;; context used to be copied at every step once the map was non-empty.
(define (cr--map M x)
  (if (null? M) x
      (letrec ((walk                     ; X is a form
                (lambda (x M)
                  (cond ((pair? x)
                         (let ((b (cr--binder-parts x)))
                           (if b
                               ;; 2026-11-22: a bound variable is not a mint occurrence;
                               ;; the map is not applied under the binder to the name it binds.
                               (let ((Mi (cr--del-keys (car b) M)))
                                 (cr--rebuild-binder x b (lambda (y) (walk y M)) (lambda (y) (walk y Mi))))
                               (let ((a (walk (car x) M)) (d (tail (cdr x) M)))
                                 (if (and (eq? a (car x)) (eq? d (cdr x))) x (cons a d))))))
                        ((and (symbol? x) (assq x M)) => cdr)
                        (#t x))))
               (tail                     ; X is the rest of a form's list: never a binder
                (lambda (x M)
                  (if (pair? x)
                      (let ((a (walk (car x) M)) (d (tail (cdr x) M)))
                        (if (and (eq? a (car x)) (eq? d (cdr x))) x (cons a d)))
                      (walk x M)))))
        (walk x M))))

;;; 2026-11-22 (flat-lemma-5-4): the walks over a recorded form must not read a
;;; BOUND variable as an occurrence of a page mint.  A cited theorem may bind a
;;; variable spelled like an eigenvariable the proof mints elsewhere (resp-trace-nodes
;;; binds `v3'); counted as a mint, it sent the replay looking for a mint at a step
;;; that minted nothing.  The shapes come from `binder-shape' (expressions.scm).
;;; Returns #f, or (VARS OUTSIDE-INDICES INSIDE-INDICES): positions in X of the
;;; subforms outside and inside the binder's scope.
(define (cr--binder-parts x)
  (let ((sh (and (symbol? (car x)) (binder-shape (car x)))))
    (case sh
      ((simple) (and (list? x) (= (length x) 3) (symbol? (cadr x))
                     (list (list (cadr x)) '() '(2))))
      ((domain) (and (list? x) (= (length x) 4) (symbol? (cadr x))
                     (list (list (cadr x)) '(2) '(3))))
      ((lambda) (and (list? x) (= (length x) 4)
                     (let ((bs (cadr x)))
                       (cond ((symbol? bs) (list (list bs) '(2) '(3)))
                             ((and (pair? bs) (eq? (car bs) 'list) (list? bs)
                                   (cr--all symbol? (cdr bs)))
                              (list (cdr bs) '(2) '(3)))
                             (#t #f)))))
      (else #f))))

(define (cr--del-keys ks M)
  (if (cr--some (lambda (k) (assq k M)) ks)
      (filter (lambda (p) (not (memq (car p) ks))) M)
      M))

;;; X rebuilt with OUT applied to the subforms outside the scope and IN to those
;;; inside; the head and the binding position are kept.  Unchanged -> X itself (eq).
(define (cr--rebuild-binder x b out in)
  (let* ((outs (cadr b)) (ins (caddr b))
         (new (let loop ((l x) (i 0) (acc '()))
                (if (null? l) (reverse acc)
                    (loop (cdr l) (+ i 1)
                          (cons (cond ((memv i outs) (out (car l)))
                                      ((memv i ins) (in (car l)))
                                      (#t (car l)))
                                acc))))))
    (if (cr--all-eq? new x) x new)))

;;; The map applied to a recorded SEQUENT (ASMS GOAL): `equal?' to (cr--map M RS).
;;; CORE-GC (2026-11-11): the replay maps the sequent of every step and of every
;;; recorded hypothesis (400 000 calls on a 1608-page slice, half the replay's time),
;;; and the formulas of those sequents are shared between steps; each formula OBJECT
;;; is mapped once per map M (*cr--map-memo*, replaced when M is).
(define *cr--map-memo* (cons #f #f))        ; (M . eq table formula -> mapped formula)
(define (cr--map-formula M f)
  (if (not (pair? f))
      (cr--map M f)
      (let ((t (if (eq? (car *cr--map-memo*) M)
                   (cdr *cr--map-memo*)
                   (let ((t (make-strong-eqv-hash-table)))
                     (set! *cr--map-memo* (cons M t))
                     t))))
        (or (hash-table-ref/default t f #f)
            (let ((r (cr--map M f)))
              (hash-table-set! t f r)
              r)))))
(define (cr--map-seq M rs)
  (if (or (null? M) (not (and (pair? rs) (list? (car rs)) (pair? (cdr rs)) (null? (cddr rs)))))
      (cr--map M rs)
      (let* ((asms (car rs))
             (mapped (map (lambda (f) (cr--map-formula M f)) asms)))
        (list (if (cr--all-eq? mapped asms) asms mapped)
              (cr--map-formula M (cadr rs))))))
(define (cr--all-eq? a b)
  (cond ((null? a) (null? b)) ((null? b) #f) ((eq? (car a) (car b)) (cr--all-eq? (cdr a) (cdr b))) (#t #f)))

;;; Is every page mint mapped by M?  Then nothing is unmapped and the walk below is
;;; skipped.  The answer is cached for the last M (the map is replaced, never
;;; mutated, when it grows).
(define *cr--all-mapped-cache* (cons #f #f))
(define (cr--all-mapped? mints M)
  (if (and (eq? (car *cr--all-mapped-cache*) M) (pair? M))
      (cdr *cr--all-mapped-cache*)
      (let ((r (cr--all (lambda (mint) (assq mint M)) mints)))   ; not `m': it folds onto M
        (set! *cr--all-mapped-cache* (cons M r))
        r)))

;;; The page mint names occurring in X that M does not map.
(define (cr--unmapped mints M x)
  (if (or (null? mints) (cr--all-mapped? mints M))
      '()
      (cr--unmapped-walk mints M x)))
(define (cr--unmapped-walk mints M x)
  (let ((acc '()))
    (define (walk x bound)                ; X is a form
      (cond ((pair? x)
             (let ((b (cr--binder-parts x)))
               (if b
                   (let ((bi (append (car b) bound)))
                     (for-each (lambda (i) (walk (list-ref x i) bound)) (cadr b))
                     (for-each (lambda (i) (walk (list-ref x i) bi)) (caddr b)))
                   (begin (walk (car x) bound) (tail (cdr x) bound)))))
            ((and (symbol? x) (memq x mints) (not (memq x bound)) (not (assq x M)) (not (memq x acc)))
             (set! acc (cons x acc)))))
    (define (tail x bound)                ; the rest of a form's list: never a binder
      (if (pair? x) (begin (walk (car x) bound) (tail (cdr x) bound)) (walk x bound)))
    (walk x '())
    (reverse acc)))

;;; CORE-GC (2026-11-11): `expand-destructuring-quantifiers' rebuilds every formula
;;; it is given, sugar or not, and the sequent comparison below ran it on a whole
;;; context per comparison (most of the replay's allocation).  A formula with no
;;; sugar form in it comes back `equal?' to itself, so it is returned AS IS; the
;;; test reads the same shapes the expander's clauses read (wff.scm), and anything
;;; it is not sure of goes to the expander, as before.  Under `core-replay-page'
;;; the answer is remembered per formula object (*cr--norm-memo*).
(define (cr--sugar-free? x)
  (let walk ((x x))
    (cond ((not (pair? x)) #t)
          ((not (list? x)) #f)
          ((and (memq (car x) '(FORALL FORSOME))
                (or (and (= (length x) 3) (pair? (cadr x))) (>= (length x) 4)))
           #f)
          ((and (eq? (car x) 'VNB-LAMBDA) (= (length x) 3) (pair? (cadr x)) (eq? (car (cadr x)) 'LIST))
           #f)
          ;; the expander maps over the ARGUMENTS only (the head is kept as it is)
          (#t (let loop ((l (cdr x))) (or (null? l) (and (walk (car l)) (loop (cdr l)))))))))
(define *cr--norm-memo* #f)                 ; eq table formula -> #t (sugar-free), or #f
(define (cr--norm f)
  (cond ((not (pair? f)) f)
        ((and *cr--norm-memo* (hash-table-ref/default *cr--norm-memo* f #f)) f)
        ((cr--sugar-free? f)
         (if *cr--norm-memo* (hash-table-set! *cr--norm-memo* f #t))
         f)
        (#t (expand-destructuring-quantifiers f))))

;;; Does the recorded sequent RS = (ASMS GOAL) (raw, already mapped) equal the
;;; sequent of the node?  Goal up to alpha; context as a set up to alpha, as the
;;; kernel's own `context-same?' compares them.
(define (cr--node-raw n)
  (list (map wff-formula (sequent-node-assumptions n))
        (wff-formula (sequent-node-assertion n))))
(define (cr--seq-equal? rs n)
  (let ((nas (sequent-node-assumptions n))
        (ng (wff-formula (sequent-node-assertion n))))
    ;; CORE-GC (2026-11-11): both paths below demand contexts of one length, so a
    ;; node whose context length differs is rejected first, and the fast path walks
    ;; the node's assumptions in place instead of consing their formulas into a list
    ;; (the node search below calls this once per node of the replay graph).
    (and
     (= (length (car rs)) (length nas))
     ;; fast path: the same formulas in the same order (the common case: the replay
     ;; node was built by the same entry point as the recorded one)
     (or (and (equal? (cadr rs) ng)
              (let loop ((ra (car rs)) (l nas))
                (cond ((null? ra) (null? l))
                      ((null? l) #f)
                      ((equal? (car ra) (wff-formula (car l))) (loop (cdr ra) (cdr l)))
                      (#t #f))))
        (and (alpha-equiv? (cr--norm (cadr rs)) ng)          ; the goal first: no context copy when it differs
             (let ((na (map wff-formula nas)) (ra (map cr--norm (car rs))))
               (and (= (length ra) (length na))
                    (cr--context-same-set? ra na))))))))

;;; The context test of the slow path above: every A of RA satisfies
;;;   (or (member A NA) (cr--some (lambda (B) (alpha-equiv? A B)) NA))
;;; and every B of NA satisfies
;;;   (or (member B RA) (cr--some (lambda (A) (alpha-equiv? A B)) RA)).
;;; CORE-GC (2026-11-11): the same test, evaluated without the quadratic scan in the
;;; common case.  A pair (A, B) at the SAME position with (equal? A B) satisfies the
;;; `member' disjunct of both; an element left over is first tried, by
;;; (alpha-equiv? A B) in the original argument order, against the leftovers of the
;;; other side, and only when that finds nothing is its whole condition evaluated
;;; over the whole list as before.  A witness found among the leftovers is a witness
;;; in the whole list, and a failure among them falls back to the full test, so the
;;; answer is the original's.  (A context of 100-220 formulas in which a few binders
;;; were renamed cost ~10^4 allocating `equal?' and `alpha-equiv?' calls per test.)
(define (cr--context-same-set? ra na)
  (let* ((av (list->vector ra)) (bv (list->vector na)) (k (vector-length av))
         (a-ok (make-vector k #f)) (b-ok (make-vector k #f)))
    (do ((i 0 (+ i 1))) ((= i k))
      (if (equal? (vector-ref av i) (vector-ref bv i))
          (begin (vector-set! a-ok i #t) (vector-set! b-ok i #t))))
    ;; leftovers of RA: a partner among the leftovers of NA, else the full condition
    (let loop-a ((i 0))
      (cond
       ((= i k)
        ;; leftovers of NA that no leftover of RA matched: the full condition
        (let loop-b ((j 0))
          (cond ((= j k) #t)
                ((vector-ref b-ok j) (loop-b (+ j 1)))
                ((let ((b (vector-ref bv j)))
                   (or (member b ra) (cr--some (lambda (a) (alpha-equiv? a b)) ra)))
                 (loop-b (+ j 1)))
                (#t #f))))
       ((vector-ref a-ok i) (loop-a (+ i 1)))
       (#t
        (let ((a (vector-ref av i)))
          (let find ((j 0))
            (cond ((= j k)
                   (if (or (member a na) (cr--some (lambda (b) (alpha-equiv? a b)) na))
                       (loop-a (+ i 1))
                       #f))
                  ((and (not (vector-ref b-ok j)) (alpha-equiv? a (vector-ref bv j)))
                   (vector-set! b-ok j #t)           ; B has a witness A: its condition holds
                   (loop-a (+ i 1)))
                  (#t (find (+ j 1)))))))))))

(define (cr--free-symbols-of-node n)
  (let ((r (cr--node-raw n)))
    (apply append (free-vars (cadr r)) (map free-vars (car r)))))

;;; -----------------------------------------------------------------------
;;; The replay STATE.
(define-record-type <core-replay-state>
  (%make-cr-state page dg root nodemap mintmap mints literals stats seqnode)
  cr-state?
  (page     cr-page)
  (dg       cr-dg)
  (root     cr-root)
  (nodemap  cr-nodemap  set-cr-nodemap!)       ; alist page node id -> sequent node
  (mintmap  cr-mintmap  set-cr-mintmap!)       ; alist page mint name -> session name
  (mints    cr-mints)                          ; the page's mint names
  (literals cr-literals)                       ; free symbols the page uses as themselves
  (stats    cr-stats    set-cr-stats!)         ; (ran shared skipped)
  (seqnode  cr-seqnode))                       ; eq table: recorded hypothesis form -> replay node

;;; Every free symbol of the page that is not a mint name: a mint's image may not be
;;; one of these, or two page names would denote one variable.
(define (cr--page-literals page mints)
  (let ((acc (make-strong-eqv-hash-table)) (seen (make-strong-eqv-hash-table)))
    (define (add! f)
      (if (not (and (pair? f) (hash-table-ref/default seen f #f)))
          (begin
            (if (pair? f) (hash-table-set! seen f #t))
            (for-each (lambda (v) (if (not (memq v mints)) (hash-table-set! acc v #t)))
                      (free-vars f)))))
    (define (add-seq! s) (if s (begin (for-each add! (car s)) (add! (cadr s)))))
    (if (cp-statement page) (add! (cp-statement page)))
    (for-each (lambda (st)
                (let ((f (cps-sequent-form st)))
                  (if (and f (not (hash-table-ref/default seen f #f)))
                      (begin (hash-table-set! seen f #t) (add-seq! (cps-sequent st)))))
                (for-each (lambda (h)
                            (if (not (hash-table-ref/default seen h #f))
                                (begin (hash-table-set! seen h #t) (add-seq! (cr--seq-form h)))))
                          (cps-hyp-forms st)))
              (cp-steps page))
    (hash-table-keys acc)))

;;; The seed of the mint map: '() except in the suite's bijection control (check 2),
;;; which forces a non-injective map.
(define *core-replay-seed-map* '())

(define (cr--make-state page dg root)
  (let ((mints (cp-mints page)))
    (%make-cr-state page dg root (list (cons 1 root)) *core-replay-seed-map*
                    mints (cr--page-literals page mints) (list 0 0 0) (make-strong-eqv-hash-table))))

(define (cr--stat! st i)
  (let ((s (list-copy (cr-stats st))))
    (list-set! s i (+ 1 (list-ref s i)))
    (set-cr-stats! st s)))

;;; Resolve `ineq' premise FORMULAS to 1-based indices of node N's context.
(define (cr--premise-indices n fs)
  (let ((asms (map wff-formula (sequent-node-assumptions n))))
    (map (lambda (f)
           (let ((nf (cr--norm f)))
             (let loop ((as asms) (i 1))
               (cond ((null? as) (cr--refuse! "ineq premise not in the node's context:" f))
                     ((alpha-equiv? nf (car as)) i)
                     (#t (loop (cdr as) (+ i 1)))))))
         fs)))

;;; Compare the produced hypothesis nodes P with the recorded sequents R, in order,
;;; LEARNING the mint map when R mentions an unmapped page mint.  Returns the new map,
;;; or a string saying why they differ.  PARENT is the node the step ran at: a mint's
;;; image is a symbol free in the produced hypotheses and not free in PARENT.
(define (cr--match-hyps st R P parent)
  (let ((M (cr-mintmap st)))
    (define (mismatch M)                 ; first difference under M, as text, or #f
      (if (not (= (length R) (length P)))
          (string-append "the step recorded " (number->string (length R))
                         " hypothesis sequent(s), the entry point produced "
                         (number->string (length P)))
          (let loop ((rs R) (ps P) (i 1))
            (cond ((null? rs) #f)
                  ((cr--seq-equal? (cr--map-seq M (car rs)) (car ps)) (loop (cdr rs) (cdr ps) (+ i 1)))
                  (#t (call-with-output-string
                       (lambda (port)
                         (display "hypothesis " port) (display i port)
                         (display " differs: recorded " port) (cr--write-brief (cr--map M (car rs)) port)
                         (display ", produced " port) (cr--write-brief (cr--node-raw (car ps)) port))))))))
    (let ((U (cr--unmapped (cr-mints st) M R)))
      (if (null? U)
          (or (mismatch M) M)
          (let* ((pfree (cr--free-symbols-of-node parent))
                 (C (let loop ((vs (apply append (map cr--free-symbols-of-node P))) (acc '()))
                      (cond ((null? vs) (reverse acc))
                            ((or (memq (car vs) pfree) (memq (car vs) acc)) (loop (cdr vs) acc))
                            (#t (loop (cdr vs) (cons (car vs) acc)))))))
            (if (or (> (length U) 4) (> (length C) 8))
                (string-append "too many unmapped mints or candidates to learn the map at this step")
                ;; enumerate injective assignments U -> C; take the first that matches
                (let try ((assigns (cr--injections U C)))
                  (cond ((null? assigns)
                         (string-append "no assignment of the page's mint name(s) "
                                        (call-with-output-string (lambda (p) (write U p)))
                                        " to the names this step minted makes the hypotheses agree; "
                                        (or (mismatch M) "")))
                        ((not (mismatch (append (car assigns) M)))
                         (let ((M2 (append (car assigns) M)))
                           (cr--check-bijection! st M2)
                           M2))
                        (#t (try (cdr assigns)))))))))))

;;; All injective maps from the list U into the list C, as alists.
(define (cr--injections us cands)
  (if (null? us) (list '())
      (append-map (lambda (cand)
                    (map (lambda (rest) (cons (cons (car us) cand) rest))
                         (cr--injections (cdr us) (filter (lambda (d) (not (eq? d cand))) cands))))
                  cands)))

;;; The mint map must stay a BIJECTION between page mint names and session names,
;;; and no image may be a name the page uses as itself.
(define (cr--check-bijection! st M)
  (let loop ((m M))
    (if (pair? m)
        (let ((other (find (lambda (e) (and (not (eq? (car e) (caar m))) (eq? (cdr e) (cdar m))))
                           (cdr m))))
          (cond (other
                 (cr--refuse! "the mint map is not a bijection: page names" (caar m) (car other)
                              "both denote" (cdar m)))
                ((memq (cdar m) (cr-literals st))
                 (cr--refuse! "the mint map is not a bijection: page mint" (caar m) "denotes" (cdar m)
                              "which the page also uses as a literal name"))
                (#t (loop (cdr m))))))))

;;; -----------------------------------------------------------------------
;;; ONE STEP.  Returns normally when the step is accepted; refuses (escapes) otherwise.
;;; EXPECTED-K is the step's position (1-based).
(define (cr--find-node st rs)
  (find (lambda (n) (cr--seq-equal? rs n)) (dg-sequent-nodes (cr-dg st))))

(define (cr--resolve-node st page-n rs #!optional form)
  (let ((e (assv page-n (cr-nodemap st))))
    (if e
        (if (cr--seq-equal? rs (cdr e))
            (cdr e)
            (cr--refuse! (string-append "page node " (number->string page-n)
                                        ": its recorded sequent is not the sequent of the replay node it maps to")))
        (let ((n (let ((c (and (not (default-object? form)) form
                               (hash-table-ref/default (cr-seqnode st) form #f))))
                   ;; the node the recorded hypothesis form was matched to, when its
                   ;; sequent is this one (no search); else the search by sequent
                   (if (and c (cr--seq-equal? rs c)) c (cr--find-node st rs)))))
          (if (not n)
              (cr--refuse! (string-append "no replay node matches the recorded sequent of page node "
                                          (number->string page-n))))
          (set-cr-nodemap! st (cons (cons page-n n) (cr-nodemap st)))
          n))))

(define (cr--convert-args st kinds args)
  (let ((M (cr-mintmap st)) (mints (cr-mints st)))
    (define (formula a)
      (let ((u (cr--unmapped mints M a)))
        (if (pair? u) (cr--refuse! "an argument mentions a mint not yet learned:" (car u)))
        (cr--map M a)))
    (let loop ((ks kinds) (as args) (acc '()))
      (cond ((null? ks)
             (if (pair? as) (cr--refuse! "too many arguments"))
             (reverse acc))
            ((memq (car ks) '(f* t*)) (append (reverse acc) (map formula as)))
            ((null? as) (cr--refuse! "too few arguments"))
            ((eq? (car ks) 'f) (loop (cdr ks) (cdr as) (cons (formula (car as)) acc)))
            ((eq? (car ks) 'name)
             (if (not (symbol? (car as))) (cr--refuse! "a name argument is not a symbol:" (car as)))
             (loop (cdr ks) (cdr as) (cons (car as) acc)))
            ((eq? (car ks) 'nat)
             (if (not (exact-nonnegative-integer? (car as)))
                 (cr--refuse! "an index argument is not a nonnegative integer:" (car as)))
             (loop (cdr ks) (cdr as) (cons (car as) acc)))
            (#t (error "core-replay: unknown argument kind" (car ks)))))))

;;; Returns the replay node the step worked at.
(define (cr--run-step! st step expected-k)
  (let ((K (cps-k step)) (N (cps-node step)) (cmd (cps-cmd step))
        (rs (cps-sequent step)) (R (cps-hyps step)))
    (if (not (eqv? K expected-k))
        (cr--refuse! (string-append "step numbers are not dense: expected step "
                                    (number->string expected-k))))
    (if (not (exact-positive-integer? N)) (cr--refuse! "no (at-node N) field, or N is not a positive integer"))
    (if (not (and (pair? cmd) (symbol? (car cmd)) (list? cmd)))
        (cr--refuse! "the command is not a form (CMD ARG ...)"))
    (let ((row (assq (car cmd) *core-dispatch*)))
      (cond ((memq (car cmd) *core-structural*)
             (cr--refuse! "a structural core name is not a step command:" (car cmd)))
            ((not row) (cr--refuse! "not a core command:" (car cmd))))
      (if (cps-invalid step)
          (cr--refuse! "a shared or difference-written sequent does not resolve:" (cadr (cps-invalid step))))
      (if (not rs) (cr--refuse! "no (sequent ASMS GOAL) field"))
      (if (not R) (cr--refuse! "no (hyps (sequent ...) ...) field"))
      (let ((u (cr--unmapped (cr-mints st) (cr-mintmap st) rs)))
        (if (pair? u) (cr--refuse! "the step's sequent mentions a mint not yet learned:" (car u))))
      (let* ((rsm  (cr--map-seq (cr-mintmap st) rs))
             (node (cr--resolve-node st N rsm (cps-sequent-form step)))
             (bind! (lambda (P)            ; recorded hypothesis forms -> the nodes they matched
                      (for-each (lambda (h p) (hash-table-set! (cr-seqnode st) h p))
                                (cps-hyp-forms step) P))))
        (cond
         ;; 3. already justified by a matching inference: accepted without running
         ((and (pair? (sequent-node-in-arrows node))
               (cr--some (lambda (inf)
                           (let ((r (cr--match-hyps st R (inference-node-hypotheses inf) node)))
                             (and (not (string? r))
                                  (begin (set-cr-mintmap! st r)
                                         (bind! (inference-node-hypotheses inf))
                                         #t))))
                         (sequent-node-in-arrows node)))
          (cr--stat! st 1) node)
         ;; grounded by another inference: skipped and counted (design R2)
         ((sequent-node-grounded? node) (cr--stat! st 2) node)
         (#t
          (let* ((args (cr--convert-args st (caddr row) (cdr cmd)))
                 (dg   (cr-dg st))
                 (old  (dg-inference-nodes dg))
                 (res  (cr--guarded (lambda () (apply (cadddr row) node args)))))
            (if (not res) (cr--refuse! "the entry point declined (returned #f)"))
            (let ((new (let loop ((l (dg-inference-nodes dg)) (acc '()))
                         (if (or (null? l) (eq? l old)) acc (loop (cdr l) (cons (car l) acc))))))
              (if (null? new) (cr--refuse! "the entry point recorded no inference"))
              (if (not (eq? (inference-node-conclusion (car new)) node))
                  (cr--refuse! "the entry point recorded its inference at another node"))
              (let ((r (cr--match-hyps st R (append-map inference-node-hypotheses new) node)))
                (if (string? r) (cr--refuse! r))
                (set-cr-mintmap! st r)
                (bind! (append-map inference-node-hypotheses new))
                (cr--stat! st 0)
                node)))))))))

;;; -----------------------------------------------------------------------
;;; The page-level checks before step 1.
(define (cr--check-header! page)
  (if (not (and (pair? page) (eq? (car page) 'core-page) (pair? (cdr page)) (symbol? (cadr page))))
      (cr--refuse! "not a (core-page NAME ...) form"))
  (if (not (cp-statement page)) (cr--refuse! "no (statement ...) field"))
  (let ((h (cp-kernel-hash page)))
    (cond ((not (string? h)) (cr--refuse! "no (kernel-hash \"...\") field"))
          ((string=? h "*") 'hand-written)          ; a hand-written fixture: hash not checked
          ((not (string=? h (cert-kernel-hash)))
           (cr--refuse! (string-append "the page was written under kernel " h
                                       ", this image has kernel " (cert-kernel-hash))))))
  (if (not (cr--all symbol? (cp-mints page))) (cr--refuse! "a mint name is not a symbol")))

;;; The final check, as `qed' makes it: the root is grounded.
(define (cr--final-check! st)
  (if (not (dg-proved? (cr-dg st) (cr-root st)))     ; read from the inferences (2026-12-17)
      (cr--refuse! (string-append "the root is not grounded: "
                                  (number->string (length (filter (lambda (n) (null? (sequent-node-in-arrows n)))
                                                                  (dg-ungrounded-nodes (cr-dg st)))))
                                  " open leaf/leaves"))))

;;; -----------------------------------------------------------------------
;;; (core-replay-page PAGE) -- the batch replay, isolated.
(define *core-replay-last-stats* #f)       ; (ran shared skipped) of the last batch replay
(define *core-replay-last-map* '())        ; its mint map
(define *core-replay-last-output* "")      ; what the entry points printed
(define *core-replay-kernel-refusals* 0)   ; checker refusals met inside replays, counted apart

(define (core-replay-page page0)
  (let* ((page (core-page-expand page0))
         (steps (if (and (pair? page) (list? page)) (cp-steps page) '()))
        (result #f))
    (set! *core-replay-last-output*
      (with-output-to-string
        (lambda ()
          (fluid-let ((*ps* #f)
                      (*proof-script* '()) (*proof-mints* '()) (*proof-hidden-citations* '())
                      (*fresh-mark-at-last-record* *fresh-mark-at-last-record*)
                      (*live-trace* '()) (*current-goal* #f) (*witness-aliases* '())
                      (*vnb-undo-stack* '())
                      (*fresh-counter* *fresh-counter*) (*fresh-log* *fresh-log*)
                      (*proof-used-defs* '()) (*pi-owed-nodes* '())
                      (*dg-journal* '())
                      (*dg-checked-count* *dg-checked-count*) (*dg-check-refusals* *dg-check-refusals*)
                      (*def-audit-total* *def-audit-total*) (*def-audit-uncert* *def-audit-uncert*)
                      (*def-audit-terms* *def-audit-terms*)
                      (*vnb-quiet* #t)
                      (*cr--norm-memo* (make-strong-eqv-hash-table)))
            (let* ((k 0) (cmd 'core-page) (refusals0 (length *dg-check-refusals*)) (st #f))
              (let ((msg (call-with-current-continuation
                          (lambda (esc)
                            (fluid-let ((*cr--refuse-k* esc))
                              (cr--check-header! page)
                              (let* ((w (cr--guarded (lambda () (make-wff (cp-statement page)))))
                                     (old (hash-table-ref/default *theorem-table* (cadr page) #f))
                                     (ps (start-proof w)))
                                ;; a page named like an installed theorem must state it (2026-12-15)
                                (if (and old (not (alpha-equiv? old (wff-formula w))))
                                    (cr--refuse! "the page states something else than the installed theorem of its name"))
                                (set! *ps* ps)
                                (set! st (cr--make-state page (proof-state-dg ps) (proof-state-root ps)))
                                (for-each (lambda (s)
                                            (set! k (+ k 1))
                                            (set! cmd (let ((c (cps-cmd s))) (if (pair? c) (car c) c)))
                                            (cr--run-step! st s k))
                                          steps)
                                (set! k (+ k 1)) (set! cmd 'qed)
                                (cr--final-check! st)
                                #f))))))
                (set! *core-replay-kernel-refusals*
                      (+ *core-replay-kernel-refusals* (- (length *dg-check-refusals*) refusals0)))
                (if st (begin (set! *core-replay-last-stats* (cr-stats st))
                              (set! *core-replay-last-map* (cr-mintmap st))))
                (set! result (if msg (list 'refused k cmd msg) (list 'core-replayed (length steps))))))))))
    result))

(define (core-replay-verdict-string v)
  (if (eq? (car v) 'core-replayed)
      (string-append "verdict: core-replayed " (number->string (cadr v)))
      (string-append "verdict: refused at step " (number->string (cadr v))
                     " (" (call-with-output-string (lambda (p) (write (caddr v) p))) "): "
                     (cadddr v))))

;;; -----------------------------------------------------------------------
;;; THE EMACS API.  Names fixed (the Emacs agent builds against them).

;;; (core-page-text 'NAME) -> the page, one step per line, each preceded by the
;;; line `goal K: TEXT' (the goal of the node the step works at, printed as the
;;; workspace prints a formula, with the page's mint names), then the verdict line.
(define (cr--goal-text s)
  (let ((rs (cps-sequent s)))
    (if (not rs)
        "(no sequent)"
        (let ((t (call-with-current-continuation
                  (lambda (k)
                    (with-exception-handler
                     (lambda (e) (k (call-with-output-string (lambda (p) (write (cadr rs) p)))))
                     (lambda () (expression->string (cadr rs))))))))
          (list->string (map (lambda (ch) (if (char=? ch #\newline) #\space ch)) (string->list t)))))))

(define (core-page-text name)
  (let ((page (core-page-read name)))
    (if (not page)
        (string-append "no core page for " (symbol->string name))
        (let ((v (core-replay-page page)))
          (call-with-output-string
           (lambda (port)
             (for-each (lambda (s)
                         (display "goal " port) (write (cps-k s) port) (display ": " port)
                         (display (cr--goal-text s) port) (newline port)
                         (display "step " port) (write (cps-k s) port) (display ": " port)
                         (write (cps-cmd s) port)
                         (display "    ; node " port) (write (cps-node s) port)
                         (newline port))
                       (cp-steps page))
             (display (core-replay-verdict-string v) port)))))))

;;; The WORKSPACE replay.  The page's statement is opened with `sp' in the workspace
;;; proof state; each `core-replay-next' runs one step on *ps* and pushes an undo mark
;;; (entry (core-step K)), so `core-replay-back' is the ordinary `backup-one'.  Nothing
;;; is recorded in *proof-script*: a qed after a core replay installs nothing the page
;;; audit could re-type, and should not be used.
(define *core-replay-session* #f)   ; #(name page steps-vector state index history ps)

(define (crs--get i) (vector-ref *core-replay-session* i))
(define (crs--set! i v) (vector-set! *core-replay-session* i v))

(define (core-replay-begin name)
  (let ((page (core-page-read name)))
    (cond
     ((not page) (vnb--print-warning (string-append "no core page for " (symbol->string name))) #f)
     (#t
      (sp (make-wff (cp-statement page)))
      (if (not *ps*) (error "core-replay-begin: the statement did not open" name))
      (let ((st (cr--make-state page (proof-state-dg *ps*) (proof-state-root *ps*)))
            (steps (list->vector (cp-steps page))))
        (set! *core-replay-session* (vector name page steps st 0 '() *ps*))
        (unless *vnb-quiet*
          (display ";; core replay of ") (display name) (display ": ")
          (display (vector-length steps)) (display " step(s); (core-replay-next) runs step 1") (newline))
        (vector-length steps))))))

(define (crs--live?)
  (and *core-replay-session* (eq? *ps* (crs--get 6))))

;;; Focus the node the NEXT step works at, when it is already known; else the first
;;; open leaf.
(define (crs--focus-next!)
  (let* ((steps (crs--get 2)) (i (crs--get 4)) (st (crs--get 3)))
    (let ((n (and (< i (vector-length steps))
                  (let* ((s (vector-ref steps i)) (rs (cps-sequent s)))
                    (or (let ((e (assv (cps-node s) (cr-nodemap st)))) (and e (cdr e)))
                        (and rs (null? (cr--unmapped (cr-mints st) (cr-mintmap st) rs))
                             (cr--find-node st (cr--map (cr-mintmap st) rs))))))))
      (if n (focus-on *ps* n) (focus-on-first-open *ps*)))))

(define (core-replay-next)
  (cond
   ((not (crs--live?))
    (vnb--print-warning "core-replay-next: no core replay in the workspace ((core-replay-begin 'NAME) first)")
    #f)
   ((>= (crs--get 4) (vector-length (crs--get 2)))
    (let ((v (call-with-current-continuation
              (lambda (esc)
                (fluid-let ((*cr--refuse-k* esc)) (cr--final-check! (crs--get 3)) #f)))))
      (display (core-replay-verdict-string
                (if v (list 'refused (+ 1 (vector-length (crs--get 2))) 'qed v)
                    (list 'core-replayed (vector-length (crs--get 2))))))
      (newline)
      'done))
   (#t
    (let* ((st (crs--get 3)) (i (crs--get 4)) (step (vector-ref (crs--get 2) i))
           (mark (vnb--take-mark (list 'core-step (+ i 1))))
           (snap (list (cr-nodemap st) (cr-mintmap st) (cr-stats st)))
           (msg (call-with-current-continuation
                 (lambda (esc)
                   (fluid-let ((*cr--refuse-k* esc))
                     (cr--run-step! st step (+ i 1))
                     #f)))))
      (if msg
          (begin
            (if mark (dg-rollback! (vnb-undo-mark-dg-mark mark)))
            (set-cr-nodemap! st (car snap)) (set-cr-mintmap! st (cadr snap)) (set-cr-stats! st (caddr snap))
            (hash-table-clear! (cr-seqnode st))     ; it may name nodes the rollback removed
            (vnb--print-warning (core-replay-verdict-string
                                 (list 'refused (+ i 1) (let ((c (cps-cmd step))) (if (pair? c) (car c) c)) msg)))
            (list 'refused (+ i 1) (cps-cmd step) msg))
          (begin
            (vnb--undo-push! mark)
            (crs--set! 5 (cons snap (crs--get 5)))
            (crs--set! 4 (+ i 1))
            (crs--focus-next!)
            (unless *vnb-quiet*
              (display ";; core step ") (display (+ i 1)) (display ": ") (write (cps-cmd step)) (newline))
            (show)
            (+ i 1)))))))

(define (core-replay-back)
  (cond
   ((not (crs--live?))
    (vnb--print-warning "core-replay-back: no core replay in the workspace") #f)
   ((null? (crs--get 5))
    (vnb--print-warning "core-replay-back: at step 0, nothing to back up") 0)
   ((not (and (pair? *vnb-undo-stack*)
              (equal? (vnb-undo-mark-entry (car *vnb-undo-stack*)) (list 'core-step (crs--get 4)))))
    (vnb--print-warning "core-replay-back: the last workspace step is not a core-replay step; use (undo)")
    (crs--get 4))
   (#t
    (let ((snap (car (crs--get 5))) (st (crs--get 3)))
      (backup-one)
      (set-cr-nodemap! st (car snap)) (set-cr-mintmap! st (cadr snap)) (set-cr-stats! st (caddr snap))
      (hash-table-clear! (cr-seqnode st))         ; it may name nodes the rollback removed
      (crs--set! 5 (cdr (crs--get 5)))
      (crs--set! 4 (- (crs--get 4) 1))
      ;; the state block, so the Focus workspace repaints as after any command
      (crs--focus-next!)
      (show)
      (crs--get 4)))))
