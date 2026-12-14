#!/usr/bin/env python3
"""exam-slice-plan.py -- cut the contained proof files into N slices for the sliced exam.

    exam-slice-plan.py --tree TREE --n N --out PLAN.tsv [--times TIMES.tsv ...] [--report]
                       [--carry-store DIR --kernel HASH --now STAMP --night full|weeknight
                        --threshold SECONDS --carry-out CARRY.json]

Writes PLAN.tsv, one line per file, `K<TAB>FILE' (FILE = the load-list key,
e.g. theorem-library/goursat), the format load.scm's VNB_EXAM_SLICE_PLAN reads.

The files: every certificate file of TREE/certificates/ (a contained proof file with
at least one qed) plus every file named in a --times manifest.  A contained proof
file the plan does not name is placed by load.scm by a fixed hash, so a missing file
unbalances a night but is never left unexamined.

THE CARRIED FILES (exam_carry.py has the rule).  With --carry-store, the files whose last
exam run took longer than --threshold are looked up in the store; on a weeknight one that
passes every test is planned as CARRIED, by a line
`K<TAB>FILE<TAB>carry<TAB>SOURCE-MD5<TAB>CERTIFICATE-MD5'.  load.scm tests it again in the
image and runs it in slice K if a certificate is not valid there.  --carry-out receives the
decision on every slow file: {"night", "threshold_s", "carried": [...], "slow_run": [...]}.

The weight of a file, in CPU ms, best first:
  1. its MEASURED off-mode time: the cpu_ms of its `off' row in the newest --times
     file that has one (the manifest.tsv each slice of a sliced night writes; the
     orchestrator keeps them in ~/mailbox/metrics/exam-slice/);
     (or the store's, when that run is older than every --times file);
  2. else an ESTIMATE from the last exam's core pages (TREE/core-pages/<name>.core.gz,
     the gzipped size, summed over the file's theorems) and its theorem count:
     A_MS_PER_BYTE * bytes + B_MS_PER_THEOREM * theorems.  The constants were fitted
     2026-11-12 on worker-08 (scratchpad/triage/EXAM-SLICE-REPORT.md).
Then LPT: heaviest first, each to the slice with the least weight so far.
"""
import argparse, glob, json, os, re, sys
sys.dont_write_bytecode = True       # no __pycache__ in the tree
import exam_carry as ec

A_MS_PER_BYTE = 0.25
B_MS_PER_THEOREM = 300.0

ap = argparse.ArgumentParser()
ap.add_argument('--tree', required=True)
ap.add_argument('--n', type=int, required=True)
ap.add_argument('--out', required=True)
ap.add_argument('--times', action='append', default=[])
ap.add_argument('--report', action='store_true')
ap.add_argument('--only', help='plan only the files listed in this file (one load-list key per line; a cut-down test)')
ap.add_argument('--carry-store'); ap.add_argument('--kernel'); ap.add_argument('--now')
ap.add_argument('--night', default='full'); ap.add_argument('--carry-out')
ap.add_argument('--threshold', type=float, default=ec.THRESHOLD_S)
a = ap.parse_args()
if a.carry_store and not (a.kernel and a.now and a.carry_out):
    sys.exit('exam-slice-plan: --carry-store wants --kernel, --now and --carry-out')
if a.n < 1: sys.exit('exam-slice-plan: --n must be >= 1')

certdir = os.path.join(a.tree, 'certificates')
names = {}          # file -> [theorem names]
for p in glob.glob(os.path.join(certdir, '**', '*.cert'), recursive=True):
    f = os.path.relpath(p, certdir)[:-len('.cert')]
    ns = []
    with open(p, errors='replace') as fh:
        for line in fh:
            if line.startswith('(') and not line.startswith('(vnb-certificate-file'):
                ns.append(line[1:].split(' ', 1)[0])
    names[f] = ns

measured = {}       # file -> cpu_ms of an off row; later --times files win
last_run = {}       # file -> the newest stamp with an off row
for t in a.times:
    if not os.path.exists(t): continue
    m = re.match(r'\d{8}T\d{6}Z', os.path.basename(t)); stamp = m.group(0) if m else ''
    with open(t) as fh:
        for line in fh:
            if line.startswith('#'): continue
            r = line.rstrip('\n').split('\t')
            if len(r) >= 4 and r[2] == 'off':
                measured[r[0]] = float(r[3]); last_run[r[0]] = max(last_run.get(r[0], ''), stamp)
            names.setdefault(r[0], [])

if a.only:
    keep = set(open(a.only).read().split())
    names = {f: ns for f, ns in names.items() if f in keep}

# ---------------------------------------------------------------- the carried files
carried, slow_run = {}, []          # file -> its stored meta; [{file, why}]
if a.carry_store:
    metas = {f: ec.load_meta(a.carry_store, f) for f in ec.stored_files(a.carry_store)}
    for f, m in metas.items():
        if m and f in names and m['run'] >= last_run.get(f, ''): measured[f] = float(m['cpu_ms'])
    slow = sorted(f for f in names if measured.get(f, 0) > a.threshold * 1000)
    cache = []
    def hashes():
        if not cache: cache.append(ec.StoreHashes(certdir, {f for f in slow if metas.get(f)}))
        return cache[0]
    for f in slow:
        if a.night != 'weeknight': why = a.night
        elif not metas.get(f): why = 'nothing stored of its last run'
        else: why = ec.refusal(a.carry_store, metas[f], a.tree, a.kernel, a.now, last_run.get(f), hashes)
        if why: slow_run.append({'file': f, 'why': why, 'cpu_s': round(measured[f] / 1000)})
        else: carried[f] = metas[f]
    with open(a.carry_out + '.tmp', 'w') as fh:
        json.dump({'night': a.night, 'threshold_s': a.threshold, 'slow_run': slow_run,
                   'carried': [{'file': f, 'run': m['run'], 'last_run': ec.stamp_date(m['run']), 'cpu_s': round(m['cpu_ms'] / 1000),
                                'theorems': len(m['theorems']), 'source_md5': m['source_md5'], 'cert_md5': m['cert_md5']}
                               for f, m in sorted(carried.items())]}, fh, indent=1)
    os.replace(a.carry_out + '.tmp', a.carry_out)

pages = os.path.join(a.tree, 'core-pages')
def page_bytes(n):
    p = os.path.join(pages, n.replace('/', '%2F') + '.core.gz')
    return os.path.getsize(p) if os.path.exists(p) else 0

weight, source = {}, {}
for f, ns in names.items():
    if f in carried:
        weight[f] = 0.0; source[f] = 'carried'
    elif f in measured:
        weight[f] = measured[f]; source[f] = 'measured'
    else:
        weight[f] = A_MS_PER_BYTE * sum(page_bytes(n) for n in ns) + B_MS_PER_THEOREM * len(ns)
        source[f] = 'estimated'

load = [0.0] * a.n
plan = {}
for f in sorted(weight, key=lambda f: (-weight[f], f)):
    k = min(range(a.n), key=lambda i: (load[i], i))
    plan[f] = k + 1; load[k] += weight[f]

with open(a.out + '.tmp', 'w') as fh:
    fh.write('# exam-slice plan: N=%d, %d files (%d measured, %d estimated%s)\n'
             % (a.n, len(plan), sum(1 for f in plan if source[f] == 'measured'),
                sum(1 for f in plan if source[f] == 'estimated'),
                '; %d carried, %d theorems' % (len(carried), sum(len(m['theorems']) for m in carried.values())) if a.carry_store else ''))
    for k in range(a.n):
        fh.write('# slice %d: predicted %.0f s of proof work\n' % (k + 1, load[k] / 1000))
    for f in sorted(plan):
        c = '\tcarry\t%s\t%s' % (carried[f]['source_md5'], carried[f]['cert_md5']) if f in carried else ''
        fh.write('%d\t%s%s\n' % (plan[f], f, c))
os.replace(a.out + '.tmp', a.out)
if a.report:
    for k in range(a.n):
        print('slice %d: %4d files, predicted %6.0f s' % (k + 1, sum(1 for f in plan if plan[f] == k + 1), load[k] / 1000))
    if a.carry_store:
        print('night: %s; slow files (over %g s in their last run): %d carried, %d run' % (a.night, a.threshold, len(carried), len(slow_run)))
        for f, m in sorted(carried.items()):
            print('  carried: %s (%d theorems, last run %s, %d s)' % (f, len(m['theorems']), ec.stamp_date(m['run']), m['cpu_ms'] / 1000))
        for r in slow_run: print('  slow, runs: %s (%d s) -- %s' % (r['file'], r['cpu_s'], r['why']))
