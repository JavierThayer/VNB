#!/usr/bin/env python3
"""exam-slice-merge.py -- merge the N slices of a sliced exam into one tree.

    exam-slice-merge.py --dest TREE SLICE_DIR_1 ... SLICE_DIR_N [--reference-from K] [--dry-run]
                        [--carry CARRY.json --carry-store DIR [--carry-result OUT.json]]

Each SLICE_DIR holds what one slice's load wrote, pulled back from its worker:
    exam-slice/manifest.tsv        (load.scm, exam-slice-load-end!)
    exam-slice/core-results.tsv    (idem; the core replay's verdicts per theorem)
    certificates/                  (the whole store as that worker left it)
    core-pages/                    (*.core.gz of the proofs that RAN on that worker)
    reference/                     (optional; only the slice named by --reference-from is used)
SLICE_DIR_k is slice k (the order of the arguments is the slice number).

What it does, refusing (exit 1, nothing written) on any inconsistency:
 1. CHECK the manifests: every slice loaded the SAME contained proof files in the SAME
    order (one load list), each file is `off' in exactly one slice and that slice is the
    one its row names, and every manifest names N slices' worth of files.  A CARRIED file
    (exam_carry.py) is the exception: `carried' in every slice, no proof run; it must be one
    CARRY.json names, its certificate must be the stored one and the store must still hold its
    core pages, scripts and replay verdicts, which are merged in place of an owner's.  Its
    theorems are counted apart everywhere: never among the examined or the core-replayed.
 2. CERTIFICATES: for every file, TREE/certificates/<file>.cert := the OWNING slice's
    copy (the slice that loaded it in off mode); when the owner has none (a file whose
    every qed went away), TREE's is deleted.  Records written by a NON-owning slice
    (a theorem re-proved there because its certificate was invalid at the start of the
    night, or a fallback file) are ignored: the owner ran the same proof in off mode.
 3. CORE PAGES: TREE/core-pages/ is replaced by the union of each theorem's page from
    the slice that owns its file (theorem -> file read off the merged certificates);
    a page of a theorem in no certificate (a proof outside the contained files -- the
    generated projections and functorials, which run on every worker) is taken from
    slice 1.
 4. SUMMARY.txt: rebuilt from the per-theorem verdicts of the owners, in the format
    cc--summary-lines prints (core-capture.scm), so vnb-nightly-exam's readers parse it.
 5. REFERENCE (optional, --reference-from K): TREE/reference/ := SLICE_DIR_K/reference/.
Prints one line per step; `--dry-run' checks and counts without writing.
"""
import argparse, glob, json, os, shutil, sys
sys.dont_write_bytecode = True       # no __pycache__ in the tree
import exam_carry as ec

ap = argparse.ArgumentParser()
ap.add_argument('--dest', required=True)
ap.add_argument('--reference-from', type=int, default=0)
ap.add_argument('--dry-run', action='store_true')
ap.add_argument('--scripts-out', help='write the owners\' scripts of the major theorems (exam-slice/scripts.sexp of each slice) to this file')
ap.add_argument('--carry', help='the decisions exam-slice-plan.py wrote (--carry-out)')
ap.add_argument('--carry-store')
ap.add_argument('--carry-result', help='write what was carried, as merged, to this file (json)')
ap.add_argument('slices', nargs='+')
a = ap.parse_args()
N = len(a.slices)
def die(msg):
    print('exam-slice-merge: REFUSED -- ' + msg, file=sys.stderr); sys.exit(1)

# ---------------------------------------------------------------- 1. manifests
man = []
for k, d in enumerate(a.slices, 1):
    p = os.path.join(d, 'exam-slice', 'manifest.tsv')
    if not os.path.exists(p): die('slice %d has no %s' % (k, p))
    rows = [l.rstrip('\n').split('\t') for l in open(p) if not l.startswith('#') and l.strip()]
    man.append(rows)
order = [r[0] for r in man[0]]
owner = {}
carried_in = {}         # file -> the slices that carried it
source_md5 = {}
for k, rows in enumerate(man, 1):
    if [r[0] for r in rows] != order:
        die('slice %d loaded a different list of proof files than slice 1 (load lists differ)' % k)
    for r in rows:
        if int(r[1]) < 1 or int(r[1]) > N: die('slice %d: %s placed in slice %s of %d' % (k, r[0], r[1], N))
        if len(r) > 6 and source_md5.setdefault(r[0], r[6]) != r[6]:
            die('slice %d loaded another text of %s than an earlier slice' % (k, r[0]))
        if r[2] == 'carried':
            if int(r[4]): die('slice %d: %s is carried but %s of its proofs ran' % (k, r[0], r[4]))
            carried_in.setdefault(r[0], []).append(k); continue
        if (r[2] == 'off') != (int(r[1]) == k):
            die('slice %d: %s is %s but placed in slice %s' % (k, r[0], r[2], r[1]))
        if r[2] == 'off': owner[r[0]] = k
# ---- the carried files: every slice carried it, the plan named it, the store still holds it
plan_carry = {}
if a.carry:
    with open(a.carry) as fh: plan_carry = {c['file']: c for c in json.load(fh)['carried']}
carried = {}            # file -> its stored meta
for f, ks in carried_in.items():
    if f in owner: continue                              # its owner ran it: an examined file
    if len(ks) != N: die('%s was carried in %d of %d slices and examined by none' % (f, len(ks), N))
    if f not in plan_carry or not a.carry_store: die('%s was carried, but the plan does not say so' % f)
    m = ec.load_meta(a.carry_store, f)
    if not m or any(m[x] != plan_carry[f][x] for x in ('run', 'source_md5', 'cert_md5')): die('%s was carried, but the store holds another run of it' % f)
    if source_md5.get(f) != m['source_md5']: die('%s was carried, but the text the slices loaded is not the stored one' % f)
    why = ec.check_items(a.carry_store, m)
    if why: die('%s was carried, but %s' % (f, why))
    for k, d in enumerate(a.slices, 1):
        p = ec.cert_path(d, f)
        if not os.path.exists(p) or ec.md5_file(p) != m['cert_md5']: die('%s was carried, but slice %d holds other certificates of it' % (f, k))
    carried[f] = m
for f in order:
    if f not in owner and f not in carried: die('%s was examined by no slice' % f)
for f in plan_carry:
    if f in owner:
        note = [r[7] for r in man[owner[f] - 1] if r[0] == f and len(r) > 7]
        print('exam-slice-merge: planned as carried, RUN by slice %d: %s%s' % (owner[f], f, ' -- ' + note[0] if note and note[0] else ''))
place = [int(r[1]) for r in man[0]]
for k, rows in enumerate(man[1:], 2):
    if [int(r[1]) for r in rows] != place: die('slice %d placed the files differently from slice 1 (plans differ)' % k)
proven = sum(int(r[4]) for rows in man for r in rows if r[2] == 'off')
reproven = sum(int(r[4]) for rows in man for r in rows if r[2] == 'on')
ncarried = sum(len(m['theorems']) for m in carried.values())
print('exam-slice-merge: %d slices, %d proof files, %s; %d proofs run off-mode, %d re-run outside their slice'
      % (N, len(order), '%d examined once, %d CARRIED (%d theorems not proved tonight)' % (len(owner), len(carried), ncarried) if carried else 'each examined once',
         proven, reproven))
for f, m in sorted(carried.items()):
    print('exam-slice-merge: carried %s: %d theorems, last run %s' % (f, len(m['theorems']), ec.stamp_date(m['run'])))

# ---------------------------------------------------------------- 2. certificates
def cert(d, f): return os.path.join(d, 'certificates', f + '.cert')
def names_in(p):
    with open(p, errors='replace') as fh:
        return [l[1:].split(' ', 1)[0] for l in fh if l.startswith('(') and not l.startswith('(vnb-certificate-file')]
# ---- USER 12-11 "detect now" (CFLAP option c): flag a certificate rewrite that changes ONLY `uses' fields
def sx_parse(text):
    """Minimal s-expression reader for certificate records: lists, strings, atoms."""
    out, stack, i, n = [], [], 0, len(text)
    cur = out
    while i < n:
        c = text[i]
        if c == ';':
            while i < n and text[i] != '\n': i += 1
        elif c == '(':
            stack.append(cur); new = []; cur.append(new); cur = new; i += 1
        elif c == ')':
            cur = stack.pop(); i += 1
        elif c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == '\\' else 1
            cur.append(text[i:j + 1]); i = j + 1
        elif c.isspace():
            i += 1
        else:
            j = i
            while j < n and not text[j].isspace() and text[j] not in '()";': j += 1
            cur.append(text[i:j]); i = j
    return out
def strip_uses(rec):
    return [x for x in rec if not (isinstance(x, list) and x and x[0] == 'uses')]
def uses_only_change(old_path, new_path):
    """None if anything besides `uses' differs; else the record names whose `uses' changed."""
    try:
        old = sx_parse(open(old_path, errors='replace').read())
        new = sx_parse(open(new_path, errors='replace').read())
    except Exception:
        return None
    if len(old) != len(new): return None
    names = []
    for a, b in zip(old, new):
        if a == b: continue
        if strip_uses(a) != strip_uses(b): return None
        names.append(a[0] if a and isinstance(a[0], str) else '?')
    return names
uses_only = 0

copied = deleted = same = 0
thm_owner = {}
thm_file = {}           # theorem -> position of its file in the load list
for f in order:
    src = cert(a.slices[owner.get(f, 1) - 1], f); dst = cert(a.dest, f)     # a carried file's is the same in every slice
    if os.path.exists(src):
        for n in names_in(src): thm_owner[n] = owner.get(f, 0); thm_file[n] = order.index(f)
        if os.path.exists(dst) and open(src, 'rb').read() == open(dst, 'rb').read():
            same += 1; continue
        copied += 1
        print('exam-slice-merge: rewritten %s (slice %d)' % (f, owner.get(f, 0)))   # USER 12-10 "measure it": name every rewrite
        uo = uses_only_change(dst, src) if os.path.exists(dst) else None
        if uo is not None:
            uses_only += 1
            print('exam-slice-merge: uses-only %s: %s' % (f, ' '.join(uo)))
        if not a.dry_run:
            os.makedirs(os.path.dirname(dst), exist_ok=True); shutil.copyfile(src, dst + '.tmp'); os.replace(dst + '.tmp', dst)
    elif os.path.exists(dst):
        deleted += 1
        print('exam-slice-merge: deleted %s' % f)
        if not a.dry_run: os.remove(dst)
print('exam-slice-merge: certificates: %d unchanged, %d rewritten, %d deleted (%d theorems)' % (same, copied, deleted, len(thm_owner)))
print('exam-slice-merge: certificates rewritten for uses only: %d (a load-order flap, CFLAP; the record is otherwise unchanged)' % uses_only)

# ---------------------------------------------------------------- 3. core pages
def page_name(fn): return fn[:-len('.core.gz')].replace('%2F', '/')
pages = {}            # file name -> source path
extra = 0
for k, d in enumerate(a.slices, 1):
    for p in glob.glob(os.path.join(d, 'core-pages', '*.core.gz')):
        fn = os.path.basename(p); n = page_name(fn)
        o = thm_owner.get(n, 1)
        if o == k: pages[fn] = p
        else: extra += 1
for f, m in carried.items():
    for n in m['theorems']: pages[ec.page_file(n)] = os.path.join(a.carry_store, ec.key(f), 'pages', ec.page_file(n))
lost = [n for n in thm_owner if (n.replace('/', '%2F') + '.core.gz') not in pages]
print('exam-slice-merge: core pages: %d kept from their owners%s, %d duplicates from non-owners ignored, %d theorems of the certificates without a page'
      % (len(pages) - ncarried, ', %d from the store of the carried files' % ncarried if carried else '', extra, len(lost)))
if not a.dry_run:
    cp = os.path.join(a.dest, 'core-pages')
    new = cp + '.merge-new'
    shutil.rmtree(new, ignore_errors=True); os.makedirs(new)
    for fn, p in pages.items(): shutil.copyfile(p, os.path.join(new, fn))

# ---------------------------------------------------------------- 4. SUMMARY.txt
lowered, failed, lines, stats = set(), {}, {}, {}
for k, d in enumerate(a.slices, 1):
    p = os.path.join(d, 'exam-slice', 'core-results.tsv')
    if not os.path.exists(p): continue
    # the rows of each kind are written newest first (core-capture's lists): reversed here,
    # so the seq number is the qed order within the slice
    rows = [l.rstrip('\n').split('\t') for l in open(p, errors='replace')]
    rows.reverse()
    for seq, r in enumerate(rows):
        if r[0] == 'stat':
            stats.setdefault(r[1], []).append(r[2]); continue
        n = r[1] if r[0] in ('lowered', 'failed') else r[2]
        if thm_owner.get(n, 1) != k: continue
        if r[0] == 'lowered': lowered.add(n)
        elif r[0] == 'failed': failed[n] = r[2]
        elif r[0] == 'line': lines.setdefault(r[1], []).append(((thm_file.get(n, -1), seq), r[3]))
# in load order: the file's place in the load list, then the qed order inside the slice (a
# theorem outside the contained files -- run on every worker -- is placed first)
lines = {k: [t for _, t in sorted(v)] for k, v in lines.items()}
nb = len(lines.get('kernel-bill', [])); no = len(lines.get('kernel-oracles', []))
nref = len(lines.get('core-replay-refused', [])); nrai = len(lines.get('core-replay-raised', []))
replay_on = any(v == '1' for v in stats.get('replay_on', []))
replay_s = sum(int(v) for v in stats.get('replay_s', []))
out = []
out.append(';; kernel-bill: %d agree, %d differ' % (len(lowered) - nb, nb))
out += lines.get('kernel-bill', [])[:40]
out.append(';; kernel-oracles: %d differ' % no)
out += lines.get('kernel-oracles', [])[:20]
out.append(';; core-lowering: %d page(s) lowered, %d failed (merged from %d slices by exam-slice-merge.py; per-slice step counts are in each slice log)'
           % (len(lowered), len(failed), N))
if replay_on:
    out.append(';; core-replay: core-replayed %d of %d (%d refused, %d raised; replay %d s wall, summed over %d slices)'
               % (len(lowered) - nref - nrai, len(lowered), nref, nrai, replay_s, N))
    out += lines.get('core-replay-refused', []) + lines.get('core-replay-raised', [])
if carried:
    out.append(';; carried: %d file(s), %d theorem(s) NOT examined in this exam: installed from the certificates of their last run, counted in no line above'
               % (len(carried), ncarried))
    for f, m in sorted(carried.items()):
        out.append(';;   carried: %s (%d theorems, last run %s)' % (f, len(m['theorems']), ec.stamp_date(m['run'])))
        out += ['%s [in the run of %s]' % (r[3], ec.stamp_date(m['run'])) for r in m['results'] if r[0] == 'line']
text = '\n'.join(out) + '\n'
print('exam-slice-merge: SUMMARY: ' + out[0][3:] + ('; ' + [l for l in out if l.startswith(';; core-replay:')][0][3:] if replay_on else ''))
if not a.dry_run:
    with open(os.path.join(new, 'SUMMARY.txt'), 'w') as fh: fh.write(text)
    old = cp + '.merge-old'
    shutil.rmtree(old, ignore_errors=True)
    if os.path.exists(cp): os.rename(cp, old)
    os.rename(new, cp); shutil.rmtree(old, ignore_errors=True)

# ---------------------------------------------------------------- 4b. the major theorems' scripts
if a.scripts_out:
    kept = {}
    for k, d in enumerate(a.slices, 1):
        p = os.path.join(d, 'exam-slice', 'scripts.sexp')
        if not os.path.exists(p): die('slice %d has no %s' % (k, p))
        for l in open(p, errors='surrogateescape'):
            if not l.startswith('('): continue
            n = l[1:].split(' ', 1)[0].rstrip(')')
            if thm_owner.get(n, 1) == k: kept[n] = l
    for f in carried: kept.update(ec.stored_scripts(a.carry_store, f))
    if not a.dry_run:
        with open(a.scripts_out + '.tmp', 'w', errors='surrogateescape') as fh:
            for n in sorted(kept): fh.write(kept[n] if kept[n].endswith('\n') else kept[n] + '\n')
        os.replace(a.scripts_out + '.tmp', a.scripts_out)
    print('exam-slice-merge: scripts of the major theorems: %d, from their owners%s' % (len(kept), ' and the store of the carried files' if carried else ''))

# ---------------------------------------------------------------- 5. reference
if a.reference_from:
    src = os.path.join(a.slices[a.reference_from - 1], 'reference')
    if not os.path.isdir(src): die('slice %d has no reference/' % a.reference_from)
    if not a.dry_run:
        dst = os.path.join(a.dest, 'reference')
        subprocess_ok = os.system("rsync -a --delete '%s/' '%s/'" % (src, dst)) == 0
        if not subprocess_ok: die('rsync of reference/ failed')
    print('exam-slice-merge: reference/ from slice %d' % a.reference_from)
if a.carry_result and not a.dry_run:
    with open(a.carry_result, 'w') as fh:
        json.dump({'carried_files': len(carried), 'carried_theorems': ncarried, 'examined_files': len(owner),
                   'carried': [{'file': f, 'theorems': len(m['theorems']), 'last_run': ec.stamp_date(m['run'])} for f, m in sorted(carried.items())]}, fh)
print('exam-slice-merge: done' + (' (dry run: nothing written)' if a.dry_run else ''))
