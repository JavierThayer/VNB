;;; vnb-panel-check.el --- drive the real Focus panel and check what it paints
;;;
;;; Run it:
;;;
;;;     emacs --batch -l emacs/vnb-panel-check.el
;;;
;;; It starts a real prover (the band, so ~0.3 s), begins a real proof, and
;;; inspects the panel Emacs actually painted.  Prints
;;;
;;;     === PANEL CHECK: N passed, M failed ===
;;;
;;; and exits non-zero if anything failed.  Takes about half a minute.
;;;
;;; WHY IT EXISTS.  On 2026-09-13 the panel repeated its Keys block ~17 times
;;; on the first `start proof' of a session, and no amount of source reading
;;; found it: `vnb-launch--paint-proof' opens with `erase-buffer', every call
;;; site binds the buffer, and five paints in a row leave exactly one copy.
;;; Every piece was correct alone.  The defect was only reachable through the
;;; whole pipeline -- painter, hover decorator, prover round trip, process
;;; filter -- where the painter re-entered itself and blew
;;; `max-lisp-eval-depth', killing the filter so the panel read "(no proof in
;;; progress)".  A check that drives the pipeline finds that in one run; a
;;; check that calls the painter in isolation certifies it clean forever.
;;;
;;; CONTROL, run before believing it (2026-09-13): against the pre-fix
;;; vnb-launch.el this harness reported 35 Keys blocks, and with the process
;;; filter dying it does not reach the summary at all --
;;;
;;;     error in process filter: Lisp nesting exceeds 'max-lisp-eval-depth'
;;;     emacs exit 255, no "=== PANEL CHECK" line
;;;
;;; so the rule is the suite's: exit status alone means nothing, LOOK FOR THE
;;; SUMMARY LINE.

(defvar vpc--passed 0)
(defvar vpc--failed 0)

(defun vpc-check (name ok &optional detail)
  (if ok
      (setq vpc--passed (1+ vpc--passed))
    (setq vpc--failed (1+ vpc--failed))
    (message "FAIL: %s%s" name (if detail (format "  -- %s" detail) "")))
  ok)

(defun vpc--pump (n)
  (dotimes (_ n) (accept-process-output nil 0.2))
  (dotimes (_ 10) (sit-for 0.2)))

(defun vpc--count (needle)
  (save-excursion
    (goto-char (point-min))
    (let ((n 0))
      (while (search-forward needle nil t) (setq n (1+ n)))
      n)))

(defun vpc--widest ()
  (save-excursion
    (goto-char (point-min))
    (let ((w 0))
      (while (not (eobp))
        (setq w (max w (- (line-end-position) (line-beginning-position))))
        (forward-line 1))
      w)))

(load (expand-file-name "vnb-launch.el"
                        (file-name-directory load-file-name))
      nil t)

(vnb-launch--ensure-prover)
(vnb-launch--show-proof-workspace)
(vnb-launch--send
 "(sp (make-wff-from-string \"forall([x in nn], x in nn)\"))")
(vpc--pump 40)

(with-current-buffer vnb-proof-buffer-name
  ;; THE REGRESSION.  One panel per paint.  The count was 35 in this very
  ;; harness before the re-entrancy guard went in.
  (vpc-check "exactly one Keys block in the panel"
             (= 1 (vpc--count "goal:        d direct-inf"))
             (format "found %d" (vpc--count "goal:        d direct-inf")))
  (vpc-check "exactly one panel title"
             (= 1 (vpc--count "VNB Focus Workspace")))
  ;; The filter died silently before, and THIS is what the user saw.
  (vpc-check "the panel shows the goal, not \"(no proof in progress)\""
             (and (vpc--count "forall([x in nn]")
                  (= 0 (vpc--count "(no proof in progress)"))))
  (vpc-check "the open-goal count is painted"
             (> (vpc--count "1 open goal") 0))
  ;; Every advertised key must be bound, or the block lies.
  (vpc-check "every key the panel advertises is bound"
             (let ((bad '()))
               (dolist (k (split-string
                           "d = + u a A D e m M t F i w b B p y Y f o q n I h r S T W g j < z N"))
                 (unless (commandp (lookup-key vnb-proof-mode-map k))
                   (push k bad)))
               (or (null bad) (progn (message "   unbound: %S" bad) nil))))
  ;; An 80-column terminal frame must not wrap the panel.
  (vpc-check "no panel line exceeds 79 columns"
             (< (vpc--widest) 80)
             (format "widest is %d" (vpc--widest))))

;; The hover table is fetched OUT of the paint now; check the feature still
;; arrives rather than being quietly switched off by the fix.
(vpc-check "hover table fetched" (hash-table-p vnb-hover--table))
(with-current-buffer vnb-proof-buffer-name
  (vpc-check "the sequent is hover-decorated"
             (let ((hits 0) (pos (point-min)))
               (while (setq pos (next-single-property-change pos 'help-echo))
                 (when (get-text-property pos 'help-echo) (setq hits (1+ hits))))
               (> hits 0))))


;; ----- (c) a paste into a COMPOUND_TEXT application (notes-68, 2026-11-01) -----
;; The user's paste of the panel into his notes read "$A)$)$)...(B" and
;; "%G<turnstile>%@": the COMPOUND_TEXT encoding of the rule line and of the
;; turnstile, shown raw by an application that does not decode it.  Ask the
;; selection converter what it would hand such an application for the panel's
;; own text.  CONTROL: the stock converter returns ESC $ ( A ... ESC ( B.
(with-current-buffer vnb-proof-buffer-name
  (let* ((text (buffer-substring (point-min) (point-max)))
         (conv (cdr (assq 'COMPOUND_TEXT selection-converter-alist)))
         (out  (and conv (funcall conv 'PRIMARY 'COMPOUND_TEXT text)))
         (data (if (consp out) (cdr out) out)))
    (vpc-check "COMPOUND_TEXT copy of the panel carries no ESC charset sequence"
               (and (stringp data) (not (string-match-p "\e" data))
                    (string-match-p "|-" data))
               (and (stringp data)
                    (let ((i (string-match "\e" data)))
                      (and i (format "%S at %d" (substring data i (min (length data) (+ i 8))) i)))))
    (vpc-check "UTF8_STRING copy of the panel keeps the turnstile"
               (let* ((u (xselect-convert-to-string 'PRIMARY 'UTF8_STRING text))
                      (b (if (consp u) (cdr u) u)))
                 (and (stringp b)
                      (string-match-p (regexp-quote (encode-coding-string "\u22a2" 'utf-8)) b))))))

;; ----- (b) a Scratch Workspace form that moves the proof and RETURNS A VALUE -----
;; The [65] mismatch (2026-11-01): the panel showed a leaf that was not the
;; prover's focus.  A form evaluated by C-j runs under *vnb-quiet*, so its state
;; blocks are suppressed, and a form that returned a value got no repaint after
;; it.  CONTROL: on the old vnb.el the panel stays on [0] while the prover is on [1].
(defun vpc--prover-focus-num ()
  (string-to-number (vnb-eval-string "(sequent-node-number (proof-state-focus *ps*))")))
(defun vpc--panel-focus-num ()
  (plist-get (plist-get (vnb-launch--parse-state vnb-proof--last-state) :focus) :num))
(with-temp-buffer
  (scheme-mode)
  (insert "(begin (di) 7)")
  (vnb-command-eval-print))
(vpc--pump 10)
(vpc-check "after a value-returning Scratch form, the panel's focus is the prover's focus"
           (equal (vpc--panel-focus-num) (vpc--prover-focus-num))
           (format "panel [%s], prover [%s]" (vpc--panel-focus-num) (vpc--prover-focus-num)))
(vnb-launch--send "(undo)") (vpc--pump 15)
(vpc-check "and (undo) brings both back to [0]"
           (and (eql 0 (vpc--panel-focus-num)) (eql 0 (vpc--prover-focus-num))))

;; ----- TeX mode must not repaint itself in a loop (the user, 2026-10-06) -----
;; "The pdf view of the Focus sequent (key T) does not scroll down to the
;; bottom; the string view is fine."  The TeX fetch repainted through
;; `vnb-pf-refresh', which sends `(show)'; the answer is a state block, which
;; repaints from the top and schedules the fetch again -- a cycle several times
;; a second, each one erasing the buffer under the reader.  Count the state
;; updates while nothing happens: CONTROL -- on the old code the count grows
;; during the second pump.
(defvar vpc--state-updates 0)
(defun vpc--count-state-update (&rest _) (setq vpc--state-updates (1+ vpc--state-updates)))
(advice-add 'vnb-launch--on-state-update :before #'vpc--count-state-update)
(setq vnb-focus-render-tex t)
(let ((n0 vpc--state-updates))
  (vnb-pf--fetch-tex)                   ; what `T' does after flipping the flag
  (vpc--pump 15)
  ;; One fetch is one paint from the cache: no `(show)', so no state block.
  ;; The old code produced ~40 a second here (traced 2026-10-06).
  (vpc-check "TeX mode: one fetch sends no (show) and starts no repaint loop"
             (= n0 vpc--state-updates)
             (format "%d state update(s) in ~5 s after one fetch"
                     (- vpc--state-updates n0))))
(with-current-buffer vnb-proof-buffer-name
  (vpc-check "TeX mode: the sequent is painted from the TeX cache"
             (and (vnb-pf--tex-data-for-current-state) t))
  ;; A repaint of the SAME state keeps the reader's place.  CONTROL: the old
  ;; painter ended every paint at `point-min'.
  (let ((target (max 1 (- (point-max) 5))))
    (goto-char target)
    (vnb-launch--paint-proof)
    (vpc-check "a same-state repaint keeps point where the reader left it"
               (= (point) target)
               (format "point %d, was %d" (point) target))))
(setq vnb-focus-render-tex nil)
(advice-remove 'vnb-launch--on-state-update #'vpc--count-state-update)
(vnb-pf-refresh) (vpc--pump 10)

;; And the proof still runs: di, then ass.
(vnb-launch--send "(di)")  (vpc--pump 20)
(vnb-launch--send "(ass)") (vpc--pump 20)
(with-current-buffer vnb-proof-buffer-name
  (vpc-check "di then ass closes the goal"
             (> (vpc--count "Proof complete.") 0)))


;; ----- a stored proof's graph (the book of all theorems, 2026-10-03) -----
;; qed the harness proof, then browse it by NAME: graph-of replays the page.
(vnb-launch--send "(qed 'vpc-harness-theorem)") (vpc--pump 20)
(vnb-graph-browse-theorem "vpc-harness-theorem")
(vpc--pump 5)
(with-current-buffer vnb-graph-buffer-name
  (vpc-check "graph of a stored theorem: replayed from its page, every node grounded"
             (and (derived-mode-p 'vnb-graph-mode)
                  (> (length vnb-graph--nodes) 1)
                  (cl-every (lambda (nd) (car (vnb-graph--field nd 'grounded))) vnb-graph--nodes))
             (format "%d node(s)" (length vnb-graph--nodes))))

;; ----- the deduction-graph display mode (the user, 2026-10-03) -----
;; After di + ass the proof is complete: every node is GROUNDED, the root is [0].
(vnb-graph-browse)
(vpc--pump 5)
(with-current-buffer vnb-graph-buffer-name
  (vpc-check "graph mode: the buffer is in vnb-graph-mode and holds nodes"
             (and (derived-mode-p 'vnb-graph-mode) (> (length vnb-graph--nodes) 1))
             (format "%d node(s)" (length vnb-graph--nodes)))
  (vpc-check "graph mode: the node is painted Focus-style (Assumptions / rule / the turnstile symbol)"
             (and (= 1 (vpc--count "Assumptions:")) (= 1 (vpc--count "\u22a2 "))))
  (vnb-graph-goto 0)
  (vpc-check "graph mode: C-c g 0 shows the root"
             (= 0 (car (aref vnb-graph--nodes vnb-graph--index))))
  ;; `format-mode-line' is empty under --batch (no window), so the status text
  ;; the mode line carries is tested at its source.
  (vpc-check "graph mode: the status reads [GROUNDED] by RULE from [N]"
             (let ((st (vnb-graph--status-string (aref vnb-graph--nodes vnb-graph--index))))
               (and (string-match-p "\\[GROUNDED\\] by [a-z-]+ from \\[[0-9]+\\]" st) t))
             (vnb-graph--status-string (aref vnb-graph--nodes vnb-graph--index)))
  (vpc-check "graph mode: the hypothesis number under the sequent is a button"
             (save-excursion (goto-char (point-min))
                             (and (search-forward "Justified by" nil t)
                                  (next-button (point)) t)))
  (vnb-graph-next)
  (vpc-check "graph mode: C-c n moves to the next node" (= vnb-graph--index 1))
  (vnb-graph-prev)
  (vpc-check "graph mode: C-c p moves back" (= vnb-graph--index 0))
  (vpc-check "graph mode: the advertised keys are bound"
             (cl-every (lambda (k) (commandp (lookup-key vnb-graph-mode-map (kbd k))))
                       '("C-c n" "C-c p" "C-c g" "n" "p" "g" "r" "l")))
  (vpc-check "graph mode: the toolbar has the arrows and go-to"
             (and (assq 'vnb-gtb-prev (cdr tool-bar-map))
                  (assq 'vnb-gtb-next (cdr tool-bar-map))
                  (assq 'vnb-gtb-goto (cdr tool-bar-map)))))

;; ----- the toolbar's Save Script button -----
;; It was gated on `vnb-pf--proof-live-p', which goes nil at `qed' -- so the
;; button greyed itself out at the exact moment a user reaches for Save, while
;; `W' (ungated) worked.  Read the :enable form out of the real toolbar keymap
;; and evaluate it, rather than testing a stand-in predicate.
(defun vpc--toolbar-entry (item)
  "The raw (SYMBOL menu-item NAME COMMAND . PLIST) cell for toolbar ITEM.
Read from the keymap alist, not via `lookup-key\=', which resolves the
menu-item down to the bare command and drops the :enable form -- and it is
the :enable form that is on trial here."
  (assq item (cdr vnb-launch--toolbar-map)))

(defun vpc--toolbar-enabled-p (item)
  (let* ((entry (vpc--toolbar-entry item))
         (form  (and entry (plist-get (nthcdr 4 entry) :enable))))
    (if form (eval form t) 'no-enable-form)))

(vnb-launch--install-toolbar)
(vpc-check "the Save Script toolbar item exists"
           (eq (nth 3 (vpc--toolbar-entry 'vnb-tb-save-script))
               'vnb-pf-save-proof-script))
(vpc-check "Save Script is enabled with the proof COMPLETE"
           (eq t (and (vpc--toolbar-enabled-p 'vnb-tb-save-script) t))
           "greyed out after qed -- but the script outlives the proof")

;; ----- (a) rfl's refusal says WHICH subterm to type (notes-68, the [65] goal) -----
;; With x, y in RR in context, rfl refuses  x^2 + y^2 - abs(x)*abs(y) = (same):
;; the definedness certificate does not reach `x ^ 2 + y ^ 2' (the parser's head
;; for ^ is POWER; the certificate's number-class walk knows only ^).  The refusal
;; reached the panel, but named the whole goal.  CONTROL: the old message does not
;; contain "smallest subterm".
;; Since W1 (2026-11-08) the certificate reaches the [65] term itself and rfl CLOSES it,
;; so the check uses a goal rfl still refuses: an untyped application g(x) inside it.
(vnb-launch--send
 "(sp (make-wff-from-string \"forall([x in rr, g], g(x) * x + x = g(x) * x + x)\"))")
(vpc--pump 20)
(vnb-launch--send "(begin (di) (di))") (vpc--pump 20)
(vnb-launch--send "(rfl)") (vpc--pump 20)
(vpc-check "rfl's refusal on the [65] goal names the subterm to type"
           (and vnb--last-note
                (string-match-p "smallest subterm not certified is g(x)" vnb--last-note))
           vnb--last-note)
(with-current-buffer vnb-proof-buffer-name
  (vpc-check "and the refusal is on the Focus panel"
             (> (vpc--count "smallest subterm not certified") 0)))

;; ----- the core page: show it, replay it (core-replay design s.5a) -----
;; Against the REAL commands (core-replay.scm, in the band) and a REAL page: the
;; prover proves `vpc-core-demo' here with the capture installed, the lowering
;; writes its page to core-pages/ and it is gzipped, as the exam does it.  The stub
;; (emacs/core-replay-stub.scm) is kept for one case only, "no core page", below.
(vpc-check "core page: the prover lowers and writes a real page (capture, qed, gzip)"
           (string-match-p
            "page-written"
            (or (vnb-eval-string
                 (concat "(begin (core-capture-install!)"
                         " (fluid-let ((*cc-write-pages?* #t))"
                         "  (sp (make-wff-from-string \"forall([x in nn], x in nn)\")) (di) (ass) (qed 'vpc-core-demo))"
                         " (core-capture-uninstall!) (core-capture-gzip-pages!)"
                         " (if (core-page-path 'vpc-core-demo) 'page-written 'no-page))")
                 60)
                "")))
(vpc--pump 5)
(let ((buf (vnb-show-core-proof "vpc-core-demo")))
  (with-current-buffer buf
    (vpc-check "core page: shown read-only, one line per step, with its verdict"
               (and (derived-mode-p 'vnb-core-mode) buffer-read-only
                    (= 2 (vpc--count "step "))
                    (= 1 (vpc--count "step 1: (di)")) (= 1 (vpc--count "step 2: (ass)"))
                    (= 1 (vpc--count "verdict: core-replayed 2")))
               (buffer-string))
    (vpc-check "core page: the goal of a step (the prover's goal K: line) is on hover, and printed on the toggle"
               (let ((hover (save-excursion (goto-char (point-min))
                                            (search-forward "step 2:")
                                            (get-text-property (point) 'help-echo))))
                 (vnb-core-toggle-goals)
                 (prog1 (and (stringp hover) (string-match-p "in nn" hover)
                             (not (string-match-p "carries no goal" hover))
                             (= 2 (vpc--count "goal: ")))
                   (vnb-core-toggle-goals)))
               (buffer-string))
    (vnb-core-replay-start) (vpc--pump 10)
    (vpc-check "core replay: begin starts the proof, 2 steps, none run"
               (and (eql vnb-core--count 2) (eql vnb-core--at 0)
                    (eql 0 (vpc--panel-focus-num)))
               (format "count %S at %S" vnb-core--count vnb-core--at))
    (vnb-core-forward) (vpc--pump 10)
    (vnb-core-forward) (vpc--pump 10)
    (vpc-check "core replay: two Forwards run both steps and the Focus panel says complete"
               (and (eql vnb-core--at 2)
                    (with-current-buffer vnb-proof-buffer-name
                      (> (vpc--count "Proof complete.") 0)))
               (format "at %S" vnb-core--at))
    (vnb-core-forward) (vpc--pump 5)
    (vpc-check "core replay: a third Forward answers done"
               (and (eql vnb-core--at 2) (> (vpc--count "-- done") 0)))
    (vnb-core-back) (vpc--pump 10)
    (vpc-check "core replay: Back takes one step back and the panel shows the open goal"
               (and (eql vnb-core--at 1)
                    (> (vpc--count "> step 2: (ass)") 0)
                    (with-current-buffer vnb-proof-buffer-name
                      (> (vpc--count "1 open goal") 0)))
               (format "at %S" vnb-core--at))))
(vnb-eval-string "(begin (let ((p (core-page-path 'vpc-core-demo))) (if p (delete-file p))) 'ok)")
(with-current-buffer (vnb-show-core-proof "vpc-no-such-theorem")
  (vpc-check "core page (real commands): a theorem without one says \"no core page\" and offers no replay"
             (and (> (vpc--count "no core page for vpc-no-such-theorem") 0)
                  (= 0 (vpc--count "[Forward]")))))
;; the stub, for the "no core page" case only
(vnb-eval-string (format "(load %S)" (expand-file-name "core-replay-stub.scm"
                                                       (file-name-directory load-file-name))))
(with-current-buffer (vnb-show-core-proof "vpc-no-such-theorem")
  (vpc-check "core page (stub): a theorem without one says \"no core page\" and offers no replay"
             (and (> (vpc--count "no core page for vpc-no-such-theorem") 0)
                  (= 0 (vpc--count "[Forward]")))))
(vpc-check "View Proof as PDF (write-proof-tex) gets the long command budget: a certified theorem's file is run first"
           (and (= (vnb--budget-for "(write-proof-tex 'foo \"/tmp/x.tex\")") vnb-long-command-budget)
                (= (vnb--budget-for "(write-proof-reader 'foo \"/tmp/x.tex\")") vnb-long-command-budget)
                (string-match-p "vnb--budgeted" (format "%S" (symbol-function 'vnb-view-proof-pdf)))))
(vpc-check "Show / Replay Core Proof are on the VNB menu and the right-click menu"
           (and (cl-some (lambda (e) (and (vectorp e) (eq (aref e 1) 'vnb-show-core-proof))) vnb-launch--menu)
                (cl-some (lambda (e) (and (vectorp e) (eq (aref e 1) 'vnb-replay-core-proof))) vnb-launch--menu)
                (string-match-p "vnb-thm-core-proof-at-point"
                                (format "%S" (symbol-function 'vnb-thm-context-menu)))))

;; r84 (the user, 2026-12-05): Case Split... as a command; a theorem proved in the session completes
(vpc-check "Case Split... sends (use-em P), and (use-em) on empty input; it is on the menu and on C"
           (let ((sent '()))
             (cl-letf (((symbol-function 'vnb-launch--send-tactic) (lambda (s) (push s sent))))
               (vnb-pf-case-split "x = 0")
               (vnb-pf-case-split "  ")
               (vnb-pf-case-split "\"x in a\""))
             (and (equal (reverse sent) '("(use-em \"x = 0\")" "(use-em)" "(use-em \"x in a\")"))
                  (eq (lookup-key vnb-proof-mode-map "C") 'vnb-pf-case-split)
                  (let ((found nil))
                    (cl-labels ((walk (x) (cond ((and (vectorp x) (> (length x) 1) (eq (aref x 1) 'vnb-pf-case-split))
                                                 (setq found t))
                                                ((consp x) (mapc #'walk x)))))
                      (walk vnb-launch--menu))
                    found))))
(vpc-check "the prover takes the Case Split form: two open goals, P and not(P)"
           (let ((r (vnb-eval-string
                     (concat "(begin (sp (make-wff \"forall([x in zz], x <= 1 and 0 <= x implies x = 0 or x = 1)\"))"
                             " (di) (di) (use-em \"x = 0\") (length (dk-open-leaves)))"))))
             (eql (string-to-number (format "%s" r)) 2)))
;; zz-ineq and the hypothesis pickers (2026-12-05)
(defun vpc--menu-has (cmd)
  (let ((found nil))
    (cl-labels ((walk (x) (cond ((and (vectorp x) (> (length x) 1) (eq (aref x 1) cmd))
                                 (setq found t))
                                ((consp x) (mapc #'walk x)))))
      (walk vnb-launch--menu))
    found))
(vpc-check "Inequality (ineq)... sends (ineq N ...) from #N picks, bare (ineq) on none; menu, <, delegate"
           (let ((sent '()))
             (cl-letf (((symbol-function 'vnb-launch--send-tactic) (lambda (s) (push s sent))))
               (vnb-pf-ineq '("#2 a <= x" "#5 x <= a + 1"))
               (vnb-pf-ineq '("3"))
               (vnb-pf-ineq '()))
             (and (equal (reverse sent) '("(ineq 2 5)" "(ineq 3)" "(ineq)"))
                  (condition-case nil (progn (vnb-pf-ineq '("x <= 1")) nil) (user-error t))
                  (eq (lookup-key vnb-proof-mode-map "<") 'vnb-pf-ineq)
                  (eq (cdr (assq 'ineq vnb-cmd--delegate-map)) 'vnb-pf-ineq)
                  (vpc--menu-has 'vnb-pf-ineq))))
(vpc-check "Apply Implication (detach!)... sends (detach! N) from a #N pick, a quoted formula otherwise; menu, j, delegate"
           (let ((sent '()))
             (cl-letf (((symbol-function 'vnb-launch--send-tactic) (lambda (s) (push s sent))))
               (vnb-pf-detach "#3 x in nn implies 1 <= x")
               (vnb-pf-detach "x in nn implies 1 <= x"))
             (and (equal (reverse sent) '("(detach! 3)" "(detach! \"x in nn implies 1 <= x\")"))
                  (eq (lookup-key vnb-proof-mode-map "j") 'vnb-pf-detach)
                  (eq (cdr (assq 'detach! vnb-cmd--delegate-map)) 'vnb-pf-detach)
                  (vpc--menu-has 'vnb-pf-detach))))
(vpc-check "Integer Arithmetic (zz-ineq) sends (zz-ineq); menu and z"
           (let ((sent '()))
             (cl-letf (((symbol-function 'vnb-launch--send-tactic) (lambda (s) (push s sent))))
               (vnb-pf-zz-ineq))
             (and (equal sent '("(zz-ineq)"))
                  (eq (lookup-key vnb-proof-mode-map "z") 'vnb-pf-zz-ineq)
                  (vpc--menu-has 'vnb-pf-zz-ineq))))
(vpc-check "Normalize Atoms (normalize) sends (normalize); menu and N"
           (let ((sent '()))
             (cl-letf (((symbol-function 'vnb-launch--send-tactic) (lambda (s) (push s sent))))
               (vnb-pf-normalize))
             (and (equal sent '("(normalize)"))
                  (eq (lookup-key vnb-proof-mode-map "N") 'vnb-pf-normalize)
                  (vpc--menu-has 'vnb-pf-normalize))))
(vpc-check "use-em is delegated to Case Split..., and M-x vnb-cmd-case-split exists"
           (and (eq (cdr (assq 'use-em vnb-cmd--delegate-map)) 'vnb-pf-case-split)
                (commandp 'vnb-cmd-case-split)
                (eq (indirect-function 'vnb-cmd-case-split) (indirect-function 'vnb-pf-case-split))))
(vpc-check "the hypothesis pickers read the focus assumptions, numbered as the panel numbers them"
           (let ((vnb-proof--last-state
                  "1 open goal(s).\nFocus:\n  [7] x <= a + 1, a <= x, forall([y, z in zz], y = z), x in zz  =>  x = a"))
             (equal (vnb-pf--hyp-candidates)
                    '("#1 x <= a + 1" "#2 a <= x" "#3 forall([y, z in zz], y = z)" "#4 x in zz"))))
;; needs a band built with the zz-ineq section of driver-kit.scm
(vpc-check "the prover takes (zz-ineq): a <= x <= a + 1 over ZZ closes, the same over RR does not"
           (let ((r1 (vnb-eval-string
                      (concat "(begin (sp (make-wff \"forall([x in zz, a in zz], a <= x and x <= a + 1 implies x = a or x = a + 1)\"))"
                              " (zz-ineq) (proof-done? *ps*))")))
                 (r2 (vnb-eval-string
                      (concat "(begin (sp (make-wff \"forall([x in rr, a in rr], a <= x and x <= a + 1 implies x = a or x = a + 1)\"))"
                              " (zz-ineq) (proof-done? *ps*))"))))
             (and (string-match-p "#t" (format "%s" r1))
                  (string-match-p "#f" (format "%s" r2))))
           "rebuild the band with the new driver-kit.scm first")
;; needs a band built with the normalize section of driver-kit.scm
(vpc-check "the prover takes (normalize): 0 = x against x = 0, then prop closes"
           (let ((r (vnb-eval-string
                     (concat "(begin (sp (make-wff \"forall([x], x in nn implies (x in nn implies not(0 = x) implies 1 <= x) implies not(x = 0) implies 1 <= x)\"))"
                             " (di) (di) (di) (di) (normalize) (prop) (proof-done? *ps*))"))))
             (string-match-p "#t" (format "%s" r)))
           "rebuild the band with the new driver-kit.scm first")
(vpc-check "a qed clears the theorem-name completion pools; another form does not"
           (progn
             (setq vnb-thm--names-cache '("a") vnb-thm--proved-cache '("a"))
             (vnb-thm--forget-names-after-qed "(ai 2)")
             (and vnb-thm--names-cache vnb-thm--proved-cache
                  (progn (vnb-thm--forget-names-after-qed "(qed 'zz-zero-or-one)")
                         (and (null vnb-thm--names-cache) (null vnb-thm--proved-cache)))
                  (progn (setq vnb-thm--names-cache '("a"))
                         (vnb-thm--forget-names-after-qed "(tba-qed! 'foo)")
                         (null vnb-thm--names-cache))
                  (memq #'vnb-thm--forget-names-after-qed comint-input-filter-functions)
                  t)))

(message "=== PANEL CHECK: %d passed, %d failed ===" vpc--passed vpc--failed)
(kill-emacs (if (> vpc--failed 0) 1 0))
