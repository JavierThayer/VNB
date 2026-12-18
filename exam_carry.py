#!/usr/bin/env python3
"""exam_carry.py -- the CARRIED files of the sliced exam: which night runs everything, the
store of what a slow file's last run wrote, and its checks.  Integrator tooling; read by
exam-slice-plan.py, exam-slice-merge.py and vnb-nightly-exam-sliced.

    exam_carry.py night --now STAMP [--full] [--kernel-change] [--compare]
        prints `full REASON' or `weeknight'
    exam_carry.py skip-ok --last LAST.json --night full|weeknight
        exit 0 when a tree the last exam passed may be skipped tonight
    exam_carry.py update --run RUN --store DIR --threshold S SLICE_DIR_1 ... SLICE_DIR_N
        after a PASSED night: keep the products of every file that ran longer than S seconds

THE RULE.  A SLOW file (proof time above the threshold in its last exam run) is CARRIED on a
weeknight -- installed from its certificates on every slice, its proofs not run -- when its
source is the one that ran (md5), its certificates are the ones that run wrote (md5) and are
valid in tonight's tree, the kernel hash is the one of that run, the run is at most 8 days old,
and the store still holds everything that run wrote of it.  Any doubt: the file runs.  Every
file runs on a FULL night: an exam that starts on a Sunday (UTC), a kernel change, --full, and
a --compare run.

THE STORE, one directory per file (its load-list key, `/' written %2F):
    meta.json      file, run (the stamp of the exam that ran it), source_md5, cert_md5, kernel,
                   cpu_ms, theorems {NAME: {stmt, page, script}} (the statement hash, the md5 of
                   the core page and of the script line), results (its rows of core-results.tsv)
    pages/         the core pages, as core-pages/ names them
    scripts.sexp   `(NAME . SCRIPT)', one line per theorem of the file
"""
import argparse, datetime, hashlib, json, os, re, shutil, sys

MAX_AGE_DAYS = 8
THRESHOLD_S = 300

def md5_bytes(b): return hashlib.md5(b).hexdigest()
def md5_file(p):
    h = hashlib.md5()
    with open(p, 'rb') as fh:
        for c in iter(lambda: fh.read(1 << 20), b''): h.update(c)
    return h.hexdigest()
def stamp_time(s): return datetime.datetime.strptime(s, '%Y%m%dT%H%M%SZ')
def stamp_date(s): return s[:4] + '-' + s[4:6] + '-' + s[6:8]
def key(f): return f.replace('/', '%2F')
def page_file(n): return n.replace('/', '%2F') + '.core.gz'
def cert_path(root, f): return os.path.join(root, 'certificates', f + '.cert')

def cert_records(p):
    """NAME -> statement hash, and the set of kernel hashes, of a certificate file.  One record
    per line, `(NAME "HASH" STATEMENT ... (kernel "HASH"))', as cert-write-file! writes them."""
    names, kernels = {}, set()
    with open(p, errors='replace') as fh:
        for l in fh:
            if not l.startswith('('): continue
            i = l.rfind('(kernel "')
            kernels.add(l[i + 9:l.index('"', i + 9)] if i >= 0 else 'none')
            if l.startswith('(vnb-certificate-file'): continue
            n, rest = l[1:].split(' ', 1)
            names[n] = rest[1:rest.index('"', 1)] if rest.startswith('"') else None
    return names, kernels

def all_have_decls(p):
    """Every record names the declarations its proof rests on (certificates.scm, 2026-12-17)."""
    with open(p, errors='replace') as fh:
        return all(' (decls' in l for l in fh if l.startswith('(') and not l.startswith('(vnb-certificate-file'))

HASH_PAIR = re.compile(r'\(([^\s()"]+) \. "([TFDMSKPBN])([0-9a-f]{32})"\)')
def recorded_pairs(p):
    """Every (NAME, KIND, HASH) the records of a certificate file depend on."""
    with open(p, errors='replace') as fh:
        for l in fh:
            if l.startswith('(') and not l.startswith('(vnb-certificate-file'):
                for m in HASH_PAIR.finditer(l): yield m.groups()

class StoreHashes:
    """What tonight's certificate store says each name hashes to: the statement hash of every
    recorded theorem, and the definition hashes its records carry."""
    def __init__(self, certdir, skip):
        self.stmt, self.other = {}, {}
        for d, _, fs in os.walk(certdir):
            for x in fs:
                if not x.endswith('.cert'): continue
                p = os.path.join(d, x)
                self.stmt.update(cert_records(p)[0])
                if os.path.relpath(p, certdir)[:-5] in skip: continue
                for n, k, h in recorded_pairs(p):
                    if k != 'T': self.other.setdefault((n, k), set()).add(h)
    def stale(self, p):
        """A name on which the records of P disagree with the rest of the store, or None."""
        for n, k, h in recorded_pairs(p):
            if k == 'T':
                if self.stmt.get(n, h) != h: return n
            elif self.other.get((n, k), {h}) != {h}: return n
        return None

def load_meta(store, f):
    try:
        with open(os.path.join(store, key(f), 'meta.json')) as fh: m = json.load(fh)
        return m if m.get('file') == f else None
    except (OSError, ValueError): return None

def stored_files(store):
    out = []
    if os.path.isdir(store):
        for d in sorted(os.listdir(store)):
            if not d.endswith(('.new', '.old')): out.append(d.replace('%2F', '/'))
    return out

def stored_scripts(store, f):
    out = {}
    with open(os.path.join(store, key(f), 'scripts.sexp'), errors='surrogateescape') as fh:
        for l in fh:
            if l.startswith('('): out[l[1:].split(' ', 1)[0].rstrip(')\n')] = l
    return out

def check_items(store, meta):
    """None when the store holds every item META names, unaltered; else what is wrong."""
    d = os.path.join(store, key(meta['file']))
    try: scripts = stored_scripts(store, meta['file'])
    except OSError: return 'stored scripts missing'
    for n, t in meta['theorems'].items():
        p = os.path.join(d, 'pages', page_file(n))
        if not os.path.exists(p): return 'stored core page missing: ' + n
        if md5_file(p) != t['page']: return 'stored core page altered: ' + n
        if n not in scripts: return 'stored script missing: ' + n
        if md5_bytes(scripts[n].encode(errors='surrogateescape')) != t['script']: return 'stored script altered: ' + n
    return None

# A slice that finds, in its image, that a proof of a carried file has to run after all retracts
# the file and loads it a second time (load.scm, exam-slice-carry!).  That is right for a file of
# proofs, whose state is per theorem name and is retracted.  It is not shown to be right for a
# file whose load changes other state of the prover: one that defines or declares, sets a global,
# or proves from a queue that the first load empties ((view-typing-flush!)).  Such a file is not
# carried.  *k9-skip-links* is the exception: load.scm resets it before every load of a file.
SECOND_LOAD = re.compile(r"""\((?:def-(?:functoid|functor|constant|predicate|operator|struct|view|by-|comment|english)
    | declare- | notation | install- | load[\s)] | [^\s()]*flush!
    | (?:set!|set-c[ad]r!|hash-table-[a-z/]*!)\s+\*(?!k9-skip-links\*))[^\s()]*""", re.X | re.I)
def second_load_hazard(src):
    """A form of the proof file SRC for which a second load is not shown to be harmless, or None."""
    with open(src, errors='replace') as fh:
        for l in fh:
            m = SECOND_LOAD.search(l.split(';', 1)[0])
            if m: return m.group(0)
    return None

def refusal(store, meta, tree, kernel, now, last_stamp, hashes):
    """None when META's file may be carried tonight; else why it runs."""
    f = meta['file']
    src = os.path.join(tree, f + '.scm'); cert = cert_path(tree, f)
    if not os.path.exists(src) or md5_file(src) != meta['source_md5']: return 'the file changed since its last run'
    h = second_load_hazard(src)
    if h: return 'it is not a file of proofs alone: ' + h
    if not os.path.exists(cert) or md5_file(cert) != meta['cert_md5']: return 'its certificates changed since its last run'
    if meta['kernel'] != kernel: return 'the kernel changed since its last run'
    names, kernels = cert_records(cert)
    if kernels != {kernel}: return 'a certificate of another kernel'
    if not all_have_decls(cert): return 'a certificate without the list of declarations'
    if names != {n: t['stmt'] for n, t in meta['theorems'].items()}: return 'its stored items are of other statements'
    age = stamp_time(now) - stamp_time(meta['run'])
    if age > datetime.timedelta(days=MAX_AGE_DAYS) or age < datetime.timedelta(0):
        return 'its last run is of %s, more than %d days ago' % (stamp_date(meta['run']), MAX_AGE_DAYS)
    if last_stamp and last_stamp > meta['run']: return 'it ran again on %s in an exam that did not pass' % stamp_date(last_stamp)
    n = hashes().stale(cert)
    if n: return 'a certificate is not valid: %s changed' % n
    return check_items(store, meta)

def night(now, full=False, kernel_change=False, compare=False):
    if full: return 'full (asked for: --full)'
    if kernel_change: return 'full (kernel change)'
    if compare: return 'full (a compare run)'
    if stamp_time(now).weekday() == 6: return 'full (Sunday UTC)'
    return 'weeknight'

# ---------------------------------------------------------------- the update after a passed night
def read_tsv(p):
    with open(p, errors='replace') as fh:
        return [l.rstrip('\n').split('\t') for l in fh if l.strip() and not l.startswith('#')]

def update(run, store, threshold_s, slices):
    stamp = os.path.basename(run.rstrip('/'))[len('run-'):]
    stamp_time(stamp)
    os.makedirs(store, exist_ok=True)
    listed, ran = set(), set()
    for d in slices:
        rows = read_tsv(os.path.join(d, 'exam-slice', 'manifest.tsv'))
        listed |= {r[0] for r in rows}
        slow = [r for r in rows if r[2] == 'off' and int(r[3]) > threshold_s * 1000 and int(r[4]) > 0]
        ran |= {r[0] for r in rows if r[2] == 'off'}
        for f in [r[0] for r in rows if r[2] == 'off' and r not in slow]: drop(store, f)
        if not slow: continue
        results, replay_on = {}, False
        for r in read_tsv(os.path.join(d, 'exam-slice', 'core-results.tsv')):
            if r[0] == 'stat': replay_on = replay_on or r[1:3] == ['replay_on', '1']
            else: results.setdefault(r[1] if r[0] in ('lowered', 'failed') else r[2], []).append(r)
        sp, scripts = os.path.join(d, 'exam-slice', 'slow-scripts.sexp'), {}
        if os.path.exists(sp):
            with open(sp, errors='surrogateescape') as fh:
                for l in fh:
                    if l.startswith('('): scripts[l[1:].split(' ', 1)[0].rstrip(')\n')] = l
        for r in slow:
            why = keep(store, stamp, d, r, results, scripts, replay_on)
            if why: drop(store, r[0])
            print('exam-carry: %s: %s' % (r[0], 'NOT kept, it runs again next time -- ' + why if why else
                  'kept (%d s, run %s)' % (int(r[3]) // 1000, stamp)))
    for f in stored_files(store):
        if f not in listed: drop(store, f); print('exam-carry: %s: dropped, no longer in the load list' % f)

def drop(store, f):
    shutil.rmtree(os.path.join(store, key(f)), ignore_errors=True)

def keep(store, stamp, d, row, results, scripts, replay_on):
    f = row[0]
    if len(row) < 7 or len(row[6]) != 32: return 'no source md5 in the manifest'
    if not replay_on: return 'it ran without the core replay'
    cert = cert_path(d, f)
    if not os.path.exists(cert): return 'no certificate'
    names, kernels = cert_records(cert)
    if len(kernels) != 1: return 'certificates of several kernels'
    dst = os.path.join(store, key(f)); new = dst + '.new'
    shutil.rmtree(new, ignore_errors=True); os.makedirs(os.path.join(new, 'pages'))
    thms, res = {}, []
    with open(os.path.join(new, 'scripts.sexp'), 'w', errors='surrogateescape') as out:
        for n, h in names.items():
            p = os.path.join(d, 'core-pages', page_file(n))
            why = 'no core page of ' + n if not os.path.exists(p) else 'no script of ' + n if n not in scripts else None
            if why: shutil.rmtree(new); return why
            q = os.path.join(new, 'pages', page_file(n)); shutil.copyfile(p, q)
            out.write(scripts[n])
            thms[n] = {'stmt': h, 'page': md5_file(q), 'script': md5_bytes(scripts[n].encode(errors='surrogateescape'))}
            res += results.get(n, [])
    meta = {'file': f, 'run': stamp, 'source_md5': row[6], 'cert_md5': md5_file(cert), 'kernel': kernels.pop(),
            'cpu_ms': int(row[3]), 'theorems': thms, 'results': res}
    with open(os.path.join(new, 'meta.json'), 'w') as fh: json.dump(meta, fh)
    drop(store, f); os.rename(new, dst)
    return None

def main():
    ap = argparse.ArgumentParser(); sub = ap.add_subparsers(dest='cmd', required=True)
    p = sub.add_parser('night'); p.add_argument('--now', required=True)
    for o in ('--full', '--kernel-change', '--compare'): p.add_argument(o, action='store_true')
    p = sub.add_parser('skip-ok'); p.add_argument('--last', required=True); p.add_argument('--night', required=True)
    p = sub.add_parser('update'); p.add_argument('--run', required=True); p.add_argument('--store', required=True)
    p.add_argument('--threshold', type=float, default=THRESHOLD_S); p.add_argument('slices', nargs='+')
    a = ap.parse_args()
    if a.cmd == 'night': print(night(a.now, a.full, a.kernel_change, a.compare))
    elif a.cmd == 'skip-ok':
        with open(a.last) as fh: carried = json.load(fh).get('carried_files', 0)
        sys.exit(1 if a.night.startswith('full') and carried else 0)
    else: update(a.run, a.store, a.threshold, a.slices)
if __name__ == '__main__': main()
