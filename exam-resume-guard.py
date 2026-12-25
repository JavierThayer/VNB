#!/usr/bin/env python3
"""exam-resume-guard.py -- what a --resume of the sliced exam may record (2026-12-23).

The defect (META M13-A2, 2026-12-23, ORDINARY): `vnb-nightly-exam-sliced --resume RUN' recorded as passed
the tree as it was AT THE RESUME, though the slices of RUN ran an older tree.  A proof file installed
between the slices and the resume was recorded as examined, never ran, and the next night skipped on
"tree passed".  The fix (the user: "fix resume"):

  snapshot --tree T --run RUN   at the start of a run: RUN/tree-sources.md5, one line "MD5  PATH" for every
                                source file of the tree (*.scm, *.sexp) outside the generated and scratch
                                directories.  Written before any slice is pushed.
  check --tree T --run RUN      at a resume: compare the tree with what the slices ran.
      exit 0  the sources are those of the slices: the resume records the tree as usual.
      exit 3  only the suite files (test-suite.scm, test-suite-negative.scm) differ: the resume may go on
              (its suite runs on them), but it must NOT record the tree as the one the slices examined; the
              caller records a tree name that no later night can match, so the next night runs.  Printed.
      exit 1  REFUSED: any other source file was changed, added or removed since the slices ran -- a proof
              file, load.scm, a structure-library file (vocabulary files install statements and define what
              proofs read), a tactic or kit file, a kernel file -- so what it does never ran in this exam.
              Rerun the exam.  Printed.  (META review 2026-12-23: structure-library and kernel files refuse.)
      exit 2  usage or read error.
  A run started before this guard has no snapshot: the check then compares the proof files of the slices'
  manifests (exam-slice/manifest.tsv, source md5 column) with the tree and refuses on any difference or on a
  manifest without that column; if they agree it exits 3 (the rest of the tree cannot be compared).
"""
import hashlib, os, sys

SKIP_DIRS = {'.git', 'scratchpad', 'scratch', 'core-pages', 'certificates', 'reference', 'archive', 'docs',
             'exam-slice', '.claude', 'node_modules'}
EXTS = ('.scm', '.sexp')

def md5_file(p):
    h = hashlib.md5()
    with open(p, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''): h.update(b)
    return h.hexdigest()

def sources(tree):
    out = {}
    for root, dirs, files in os.walk(tree):
        rel = os.path.relpath(root, tree)
        if rel == '.': dirs[:] = [d for d in dirs if d not in SKIP_DIRS]
        dirs[:] = [d for d in dirs if not d.startswith('.')]
        for f in files:
            if f.endswith(EXTS):
                p = os.path.join(root, f)
                if os.path.islink(p): continue
                out[os.path.normpath(os.path.relpath(p, tree))] = md5_file(p)
    return out

SUITE_ONLY = {'test-suite.scm', 'test-suite-negative.scm'}

def proof_side(path):
    # everything that can change what the slices proved or installed; only the suite files are exempt
    return path not in SUITE_ONLY

def snapshot(tree, run):
    s = sources(tree)
    tmp = os.path.join(run, 'tree-sources.md5.tmp')
    with open(tmp, 'w') as fh:
        for p in sorted(s): fh.write('%s  %s\n' % (s[p], p))
    os.replace(tmp, os.path.join(run, 'tree-sources.md5'))
    print('exam-resume-guard: snapshot of %d source files' % len(s))
    return 0

def read_snapshot(p):
    d = {}
    with open(p) as fh:
        for line in fh:
            line = line.rstrip('\n')
            if not line: continue
            m, path = line.split('  ', 1)
            d[path] = m
    return d

def manifests(run):
    out = []
    for name in sorted(os.listdir(run)):
        p = os.path.join(run, name, 'exam-slice', 'manifest.tsv')
        if name.startswith('slice-') and os.path.isfile(p): out.append(p)
    return out

def check(tree, run):
    snap = os.path.join(run, 'tree-sources.md5')
    if os.path.exists(snap):
        old, new = read_snapshot(snap), sources(tree)
        changed = sorted(p for p in set(old) | set(new) if old.get(p) != new.get(p))
        if not changed:
            print('exam-resume-guard: the tree is the one the slices ran (%d source files)' % len(new)); return 0
        how = lambda p: 'added' if p not in old else ('removed' if p not in new else 'changed')
        bad = [p for p in changed if proof_side(p)]
        if bad:
            print('exam-resume-guard: REFUSED -- %d source file(s) other than the suite differ from what the slices '
                  'ran; what they do never ran in this exam.  Rerun the exam.' % len(bad))
            for p in bad: print('  %s  %s' % (how(p), p))
            others = [p for p in changed if not proof_side(p)]
            if others: print('  (and %d other file(s) differ)' % len(others))
            return 1
        print('exam-resume-guard: only the suite differs from what the slices ran (%d file(s)); the resume goes '
              'on, but records a tree no later night can match:' % len(changed))
        for p in changed: print('  %s  %s' % (how(p), p))
        return 3
    # a run without a snapshot: the proof files of the manifests only
    mans = manifests(run)
    if not mans:
        print('exam-resume-guard: REFUSED -- no snapshot and no slice manifest in %s' % run); return 1
    seen, bad = {}, []
    for mp in mans:
        with open(mp) as fh:
            for line in fh:
                if line.startswith('#') or not line.strip(): continue
                r = line.rstrip('\n').split('\t')
                if len(r) < 7 or len(r[6]) != 32:
                    print('exam-resume-guard: REFUSED -- %s has no source md5 for %s' % (mp, r[0])); return 1
                seen[r[0]] = r[6]
    for f, m in sorted(seen.items()):
        p = os.path.join(tree, f + '.scm')
        if not os.path.exists(p): bad.append('removed  ' + f)
        elif md5_file(p) != m: bad.append('changed  ' + f)
    if bad:
        print('exam-resume-guard: REFUSED -- %d proof file(s) differ from the slices\' manifests (no snapshot in this '
              'run).  Rerun the exam.' % len(bad))
        for b in bad: print('  ' + b)
        return 1
    print('exam-resume-guard: no snapshot in this run; the %d proof files of the manifests agree, the rest of the '
          'tree cannot be compared, so the resume records a tree no later night can match' % len(seen))
    return 3

def main(argv):
    if len(argv) != 6 or argv[1] not in ('snapshot', 'check') or argv[2] != '--tree' or argv[4] != '--run':
        print(__doc__, file=sys.stderr); return 2
    tree, run = argv[3], argv[5]
    if not os.path.isdir(tree) or not os.path.isdir(run):
        print('exam-resume-guard: no such directory: %s or %s' % (tree, run), file=sys.stderr); return 2
    return snapshot(tree, run) if argv[1] == 'snapshot' else check(tree, run)

if __name__ == '__main__':
    sys.exit(main(sys.argv))
