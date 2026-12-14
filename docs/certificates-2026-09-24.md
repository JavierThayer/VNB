# Proof certificates: a load that runs no proof (design, 2026-09-24)

The user's decision of 2026-09-24 (evening): the everyday load installs theorems from
CERTIFICATES written by a run that proved and checked them; the proofs run separately, in the
VNB test. The question that produced it: "I don't understand why a load has to include any
proofs. Isn't that the point of the VNB test that I thought was supposed to run separately?"
The answer at the time of the question: since `VNB_SKIP_PROOFS` was removed (2026-07-09) every
load re-runs every proof, because a `qed` is the only door to the theorem table and nothing on
disk holds a checked proof apart from the run; the band caches one whole load. The cold load
took 77 minutes on 2026-09-24 (2911 proofs, `docs/batch27-2026-09-24.md`).

## What a certificate is

One file per theorem-library file, `certificates/<path-of-the-file>.cert` (in the tree and in
the tarball, so the laptop receives them with the sources), one record per `qed` of the file,
in file order:

    (name STATEMENT-HASH STATEMENT
          (cites (NAME . STATEMENT-HASH) ...)     ; every name the ledger read off the script
          (bill ...) (oracles ...)                 ; what record-proof-debt! computed
          (kernel KERNEL-HASH) (date "...") (host "..."))

* STATEMENT is the S-expression `cmd-qed` installed (after `expand-destructuring-quantifiers`);
  STATEMENT-HASH is `bc-md5` of `bc-canon` of it (band-dump.scm: the canonical text of a formula,
  alpha-stable, counter-minted names relabelled).
* `cites` are the names `record-proof-debt!` read off the script (plus `*proof-hidden-citations*`),
  each with the hash of the statement that name had when the proof ran.
* KERNEL-HASH is `bc-md5` over the SOURCE text of the files that may call `dg-apply-rule!`
  (`*kernel-caller-files*`, audit.scm) and the four rule-checker files. The tactics, the kit and
  the drivers are NOT in the key: they are untrusted (every inference they produce is checked),
  so a kit change cannot invalidate a proof that was checked.
* The record is what `qed` knows at the moment it installs: nothing is recomputed from the
  graph, nothing is read from another file.

A certificate is VALID in a load when: the statement at `sp` hashes to STATEMENT-HASH; every
`(NAME . H)` in `cites` names a theorem already installed in this load with statement hash H
(load order guarantees the cited names come first); the kernel hash matches this tree's.

## The three positions of the switch: `VNB_CERTIFIED=on | off | strict`

* `on` (the default of `./prover`, `--band-if-fresh` when the band is stale, the laptop):
  a theorem whose certificate is valid is installed from it, its proof skipped; a theorem with
  no valid certificate is PROVED as today, and its certificate written when the load is of the
  canonical tree (`*vnb-write-certs*`; a probe on a worker writes none). This is the re-prove
  path: it runs only for what the certificates do not cover, and it heals the store.
* `off` (the VNB test; `prover --build-band`, the exam after an integration): every proof runs,
  every certificate is rewritten. The band it saves is the cache of THAT run.
* `strict` (a gate): certified theorems are installed, nothing is re-proved; a theorem without a
  valid certificate is listed and the load exits non-zero. It answers "do the certificates cover
  this tree?" without a single proof.

## How a proof is skipped

The unit of skipping is the proof, not the file, because 128 of 488 theorem-library files hold
their `sp` ... `qed` inside a larger form (a `define`, a `quietly`, a loop) and only 334 files
(1800 of 2911 theorems) have the two as consecutive top-level forms.

`prover-load--file` loads a proof file FORM BY FORM (read, then `eval` in the file's
environment), instead of one `load`. In `on` and `strict` modes:

1. `sp` hashes its statement and looks it up in the current file's certificate. On a valid
   record it installs the theorem (`theory-add-theorem!` under provenance `certified`, the bill
   and oracles from the record, then the same post-install steps `qed` runs from the statement:
   `register-proven-theorem!`, the `-rev` companion, view specialisation), sets the SKIP STATE
   to that record's name, and ESCAPES the current top-level form (a continuation the loader
   holds).
2. While the skip state is set, every top-level form that ERRORS is swallowed: the driver's
   tactic calls find no proof in progress and fail, a `define` whose value is a tactic result
   fails, and none of it matters. A form that succeeds (a `define` of a helper, a `notation!`, a
   `topic!`) takes effect as usual. `(qed 'NAME)` in skip state checks NAME against the record
   and clears the state; any other `qed`, or an `sp`, in skip state is an error of the loader.
3. At the end of the file the loader checks that every name of the file's certificate is
   installed. If one is missing (an `sp` never ran because the escape skipped the enclosing
   form, a helper defined between `sp` and `qed` was needed after it), the file is RETRACTED
   (`retract-theorem!` of each of its names, extend-band.scm) and RELOADED in `off` mode with a
   warning naming the file: the certified load is an optimisation with the exam as its fallback,
   never a different result.

`off` mode is the loader as it is today, one `load` per file.

## What the bill says

A theorem installed from a certificate has provenance `certified`, which the ledger treats as
`proven` for debt (its bill is the record's), and every report that counts proofs shows the
two counts apart: `N proven in this session, M certified (exam of DATE on HOST)`. A `qed` bill
line for a certified theorem prints `certified (exam 2026-09-24) modulo {...}`. The word
`proven` alone means the proof ran in this image.

## What moves

* The page audit runs over the proofs that RAN in this session (a certified theorem has no
  graph here); the exam audits all of them. This closes the extend-band step-7 question.
* `--band-if-fresh` with a stale band: a certified load (minutes) instead of a full load. The
  2026-09-24 opt-in `VNB_BAND_STALE_OK` is superseded once this lands.
* The closure rule of extend-band (reload every citer of a changed statement) is the `cites`
  check of a certificate, per theorem, done by the loader: a citer whose cited statement changed
  simply has no valid certificate and is re-proved.
* `vnb-test` is `VNB_CERTIFIED=off ./prover --build-band`: the header now says so.

## What it costs

Measured 2026-09-24 (worker-04, heap 120000): a cold load 4607 s, of which proofs ~2750 s, page
audit 1048 s, gates 55 s, reference 35 s. A certified load runs none of the first two: the
reading and `eval` of 488 files' non-proof forms (seconds each, 2 s per file measured on the
extension path), the gates and the reference writers, the certificate checks (a hash per
statement). Expected: 3 to 5 minutes, independent of how hard the proofs were to find.

## Controls (the suite)

Accepted / refused pairs for: a valid certificate skips the proof (no tactic runs: a counter);
a changed statement re-proves; a changed cited statement re-proves the citer and only the
citer; a changed kernel file invalidates everything; `strict` lists the uncovered theorem and
exits non-zero; the fallback retracts and reloads a file whose `sp` sits inside a `define`; a
probe on a worker writes no certificate; the two counts in the load summary; the bill line of a
certified theorem. And the exam itself: a cold load in `off` mode followed by a `strict` load of
the same tree installs the same theorem table (`vnb-band-compare` between the two bands: zero
content differences).

## 2026-09-26: hidden dependencies in the key (`uses`)

The user's decision of 2026-09-26: a certificate also records the macetes the kernel saw fire
during the proof, so that a changed definition that no statement and no citation names still
invalidates the certificates that used it. The record gains a third hash list, beside `cites` and
`defs`:

    (uses (NAME . HASH) ...)

* SOURCE. `dg-apply-rule!` (deduction-graphs.scm) adds the NAME of every inference tagged
  `(macete NAME L R)` or `(macete-hyp NAME L R)` to `*proof-used-defs*`, after the rule checker has
  accepted the inference; the recording has no effect on the verdict. The list is emptied at every
  `sp` (by the certificates hook that runs at the end of `sp`). `cites` is what the ledger reads off
  the script; `uses` is what the kernel checked, and the two are kept independent, so a name may
  appear in both. The ledger does not see an accessor read by `slot` (the accessor macete is no
  theorem, and the script records `slot`, not the macete), a compound macete (logged as an
  uncredited citation), or a rewrite fired inside a tactic.
* HASH. `cert-use-hash`: `T` + the statement hash for a theorem and `F` + the definition hash for a
  functoid (as for `cites`); otherwise `M` + the hash of the rewrite rule the macete checker reads
  for the name (`rkw--macete-definition/compute`: for an accessor, `(ACC s) -> (NTH k s)`; for a
  functor projection, the component of the functor's body). The checker's memo is bypassed, because
  it keys a non-theorem on `#f` and would return the rule as first read after a redefinition.
* RULES THAT NAME NOTHING. `functoid-beta`, `nth-reduce`, `length-reduce` and `lambda-beta` have
  bare tags. Each contracts a redex that occurs literally in the goal. Such a term enters the goal
  through the statement, a cited theorem or a macete unfold, and each of these is already covered by
  the key. `slot` fires an accessor macete or an instance macete, so it is recorded under that
  macete's name.
* VALIDITY. `cert-record-invalid-reason` checks `uses` in the same way as `cites` (reason:
  `uses changed: NAME`). A record with no `uses` field, which includes every record written before
  2026-09-26, is invalid in `on` and `strict` mode (reason: `no uses list`). Consequently the
  integration of this change is an exam (`VNB_CERTIFIED=off`), which rewrites the whole store.
* CANONICAL TEXT. `cert-canon` writes a functoid record as `(%lambdoid KIND BINDINGS BODY)`.
  Previously it wrote the record with `write`, which prints `#[functoid NN]`, where NN is an object
  hash that differs from one image to the next.
* THE KERNEL-FILE LIST. The files that may call `dg-apply-rule!` are listed once, as
  `*cert-kernel-caller-files*` in certificates.scm, which loads before the first proof. audit.scm
  binds `*kernel-caller-files*` to that list, so the certificate key and the fatal
  kernel-callers-audit read the same list. To add a file, edit the list in certificates.scm.
  `cert-kernel-files-audit` is kept; it fails only if audit.scm is given a literal list again.
  `deduction-graphs.scm` now contributes to the kernel hash: it holds `dg-apply-rule!`, the checker
  dispatch and the grounding propagation, and until 2026-09-26 an edit to it left every certificate
  valid.


## 2026-09-27: the kernel hash widened; the checker memo keyed by its source object

The user's decisions of 2026-09-27 on the two open items of batch 34-37's page: `deduction-graphs.scm` stays
in the kernel hash, and `expressions.scm` and `sequents.scm` join it (`*cert-kernel-files*`,
certificates.scm), since every checker reads formulas and sequents through them. The cost was one exam.

The checker's definition memo (`*rkw--def-memo*`, rule-checkers-rewrite.scm) used to be keyed by the THEOREM
object alone, which is `#f` for a functoid, an accessor or a functor projection: such a rule redefined in the
same image (an extend-band reload) went on being checked against its old reading, while the certificate's
`M` hash, computed without the memo, saw the new one. The key is now the object the answer was computed from
(`rkw--definition-witness`: the theorem, the functoid registration, the accessor entry, or both for a
projection), and a suite check redefines a functoid in place and reads the new body back.


## 2026-10-17: the definition closure (CERT-KEY)

The user's decision on META-10's finding 1. Until then, a record's `defs` were the defined heads its statement
mentions, and a head's own definition was not looked into. The META statements name the def-functoid `DERIVABLE`,
whose body names `CORE-RULE`; `CORE-RULE` was changed, and 415 theorems were installed from records that could not see
the change. A `def-constant` whose defining axiom carries another name (`(def-constant 'CLT '(clt-def ...))`, and
CTX-SET, SEQ-SET, SENT and others) was not in `defs` at all, because it names neither a theorem nor a functoid.

- A *defined head* is a symbol that names an installed theorem, a def-functoid, or a `library-definitions` entry.
- Its *definition* is one of the following:
  - a def-functoid's body;
  - the installed statements of a library-definitions entry's defining axioms;
  - a theorem named like the head, but only when its provenance is `definitional`.
- A proven, asserted or primitive statement that mentions a head is not the head's definition and is not followed. It
  says something about the head; it does not fix what the head means, and a change in it reaches its users through
  `cites`.
- `defs` is the transitive closure: the heads of the statement, plus, recursively, the heads of each one's definition.
  The walk is cycle-safe and leaves out the theorem's own name.
- A library-definitions head is hashed `D` + the hash of all its defining axioms. Every other head keeps its `T` or `F`
  hash.
- The validity test recomputes the closure of the live statement. It refuses a record that lacks a name of that closure
  ("definition closure: X not in the record") or whose recorded hash differs ("definition of X changed").
- The per-head step is memoised on the definition objects (compared by `eq?`).
- Cost: about 0.1 ms per record; 720 ms of CPU over the whole store.
- Measured against the store of ef5271a, 3 964 of 4 991 records became invalid once.
- The same change fixed a loader defect (META-10 finding 2). After a skipped proof's `qed`, the next top-level form used
  to run with its whole output captured and its errors swallowed, so a proof that ran in that form lost its `;; qed`
  line. Such a form now writes through a gated port, read at every write: output is dropped only while a skipped proof
  is in progress. An error is swallowed only when it is raised while a skip state holds.

## 2026-10-18: definitions the checker reads (CERT-KEY-2)

The user's decision: "Record beta in uses. Each beta step adds the functoid it reduced, with its body's fingerprint, the
way a named unfold does today."

**A `functoid-beta` step has no name to record.**
- The builder (`pi-functoid-beta!`) and the checker (`chk-functoid-redex?`) contract only `(apply-functoid <record>
  args)`, where the head is an ANONYMOUS lambdoid record and never a registered name.
- A lambdoid reaches a goal only literally, through one of three routes, and each is already in the key:
  - the statement (its hash);
  - a cited theorem's statement (`cites`);
  - a named unfold of a def-functoid whose body holds the lambdoid (`(macete NAME ...)`, `uses`).
- The suite pins this (PIN (a)): SQ's body is a lambdoid application; T unfolds SQ at 3, beta-reduces and computes;
  changing SQ's body invalidates T through `uses`. This already held before the change.
- `lambda-beta` (a VNB-LAMBDA set term), `nth-reduce` and `length-reduce` contract redexes that are literal in the goal.
  They read no table, so the same argument applies to them.

**Where a definition's body does decide an inference without a named macete: the definedness certificate.**
- The checkers re-run `pi--defined?` and walk a def-functoid application through its instantiated body (R4-F:
  `pi--sob-walk`, `pi--sep-form`, `chk-sob`, `chk-sep-form`, `chk-value-may-be-class?`).
- They also read a predicate's defining IFF (`pi--pred-def-conjuncts`).

**What changed.**
- Each of those reads now notes the head's name while a checker runs: `pi--registry-ref`, `pi--functoid-body`,
  `pi--functoid-params`, `pi--pred-def-conjuncts`, `chk-functoid-entry`, and the local `registry-ref` of
  `chk-value-may-be-class?`.
- The names are collected in `*dg-defs-read*` (deduction-graphs.scm, `dg-note-read-def!`), which is `#f` outside a
  check.
- When the verdict is `#t`, the names join `*proof-used-defs*`. The certificate then keys them with `cert-use-hash`
  exactly like a named unfold (`F` + the body; `T` + the IFF's statement). A refused inference records nothing.
- The names are read off the checker's relation, so a builder's read counts only when the checker repeats it.
- With checking off (`VNB_NO_RULE_CHECK=1`), nothing is noted.
- The functoid hash is now memoised on the registry entry.
- CONTROL (b) in the suite: lemma L (asserted) puts `G(LIST(c1, c2)) in RR` in context. `rfl` on
  `LIST(c1, c2) = LIST(c1, c2)` is licensed only through G's body. T's statement does not mention G, and L's statement
  does not change with G's body, so before this change T stayed certified when G's body changed. A further check shows
  the dependency is real: with G's body `EMPTY-SET`, the same `rfl` no longer closes.

deduction-graphs.scm, primitive-inferences.scm and two rule-checker files are kernel files, so this change
invalidates every record once. It rides the same exam night as CERT-KEY.

## 2026-12-12: files carried by the weeknight exam

The user's decision: proof files that take over 5 minutes run weekly, everything else nightly. On a weeknight the
sliced exam installs such a file from its certificates on every slice, if its text, its certificates and the kernel
hash are those of its last exam run, that run is at most 8 days old, and every record is valid in the tree examined.
A file that defines, declares, sets a global or proves from a queue is never carried (`second_load_hazard`), since
a slice may have to load a carried file a second time. The rule and the store are in `exam_carry.py`; load.scm (`exam-slice-carry!`) repeats the test in the image.

- The validity test is the one above, unchanged. Nothing is added to the key.
- ACCEPTED RISK: the key does not cover the tactics and the kit. A tactic change that breaks a slow file's script is
  found on the next full night (Sunday UTC, a kernel change, or `--full`), not the next night.
