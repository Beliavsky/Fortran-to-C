"""How well xf2c translates sfort's test programs, from their original
source and from the Fortran that sfort's backend writes (--emit-fortran).

For each sampled program of sfort's tests/programs: build it with gfortran
and run it (the expected output); write sfort's emitted Fortran; translate
each source to C with xf2c.py --run; and compare the C program's output
with gfortran's using fcompare (numbers by value, so compact output
matches). Each result is ok, or the stage that failed: xf2c (it rejects
the source), C (the C does not compile), crash (nonzero exit status that
gfortran's program does not have), differs (wrong output), timeout.

    python tools/sfort_scan.py SFORT_EXE SFORT_TESTS_DIR OUTDIR [N] [--xf2c PATH]

N programs (default 150), chosen with a fixed seed so runs are comparable.
Writes OUTDIR/results.txt (name, original result, emitted result, the
messages) and OUTDIR/NAME/ with the sources, C and logs of each program.
"""
import glob
import os
import random
import re
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
from fcompare import compare  # noqa: E402

args = [a for a in sys.argv[1:]]
xf2c = os.path.join(os.path.dirname(HERE), 'xf2c.py')
if '--xf2c' in args:
    i = args.index('--xf2c')
    xf2c = os.path.abspath(args[i + 1])
    del args[i:i + 2]
if len(args) < 3:
    print(__doc__)
    sys.exit(2)
sfort, tests_dir, out = os.path.abspath(args[0]), args[1], os.path.abspath(args[2])
n = int(args[3]) if len(args) > 3 else 150


def run_xf2c(src, d):
    """The stage at which xf2c on src failed and its message, or (None,
    the C program's output) and the C program's exit status."""
    try:
        r = subprocess.run([sys.executable, xf2c, os.path.basename(src), '--run'], cwd=d, capture_output=True,
                           timeout=300, stdin=subprocess.DEVNULL)
    except subprocess.TimeoutExpired:
        return 'timeout', '', 0
    txt = (r.stdout + r.stderr).decode(errors='replace').replace('\r', '')
    with open(os.path.join(d, os.path.basename(src) + '.log'), 'w', encoding='utf-8', newline='') as f:
        f.write(txt)
    m = re.search(r'^Run \(transformed-c\): (PASS|FAIL \(exit (-?\d+)\).*)\n', txt, re.M)
    if m:
        return None, txt[m.end():], int(m.group(2) or 0)
    if re.search(r'^Build \(transformed-c\): FAIL', txt, re.M) or re.search(r'\.c:\d+:\d+: error', txt):
        e = re.search(r'\.c:\d+:\d+: error: (.*)', txt)
        return 'C', e.group(1)[:120] if e else '', 0
    for line in txt.splitlines():
        if re.search(r'unrecognized|not supported|unsupported|validation failed|Error|error', line):
            return 'xf2c', line[:150], 0
    return 'xf2c', (txt.strip().splitlines() or [''])[-1][:150], 0


def one(t):
    name = os.path.splitext(os.path.basename(t))[0]
    # (A program with expected output of its own, or input, is not compared
    # with gfortran's.)
    if os.path.exists(t[:-4] + '.out') or os.path.exists(t[:-4] + '.in'):
        return None
    d = os.path.join(out, name)
    shutil.rmtree(d, ignore_errors=True)
    os.makedirs(d)
    g = subprocess.run(['gfortran', '-w', t, '-o', os.path.join(d, 'g.exe')], capture_output=True, cwd=d)
    if g.returncode:
        return None
    try:
        gr = subprocess.run([os.path.join(d, 'g.exe')], cwd=d, capture_output=True, timeout=30,
                            stdin=subprocess.DEVNULL)
    except subprocess.TimeoutExpired:
        return None
    want = gr.stdout.decode(errors='replace')
    shutil.copy(t, d)
    subprocess.run([sfort, '--emit-fortran', t, '-o', os.path.join(d, 'e_' + name + '.f90')], capture_output=True,
                   stdin=subprocess.DEVNULL)
    res = [name]
    for f in (name + '.f90', 'e_' + name + '.f90'):
        if not os.path.exists(os.path.join(d, f)):
            res += ['-', '']
            continue
        stage, text, status = run_xf2c(os.path.join(d, f), d)
        if stage is None:
            if status != gr.returncode:
                stage, text = 'crash', 'exit status %d (gfortran: %d)' % (status, gr.returncode)
            else:
                diff = compare(want, text) if want.strip() else 'no expected output'
                stage, text = ('ok', '') if diff is None else ('differs', diff.split('\n')[0])
        res += [stage, text]
    return res


tests = sorted(glob.glob(os.path.join(tests_dir, '*.f90')))
random.seed(5)
random.shuffle(tests)
os.makedirs(out, exist_ok=True)
tally = {}
with ThreadPoolExecutor(3) as ex, open(os.path.join(out, 'results.txt'), 'w', encoding='utf-8') as f:
    for r in ex.map(one, tests[:n]):
        if r is None:
            continue
        name, so, mo, se, me = r
        for k in ('orig ' + so, 'emit ' + se):
            tally[k] = tally.get(k, 0) + 1
        f.write('%s\t%s\t%s\t%s\t%s\n' % (name, so, se, mo, me))
        f.flush()
        print(name, so, se, flush=True)
    f.write(repr(sorted(tally.items())) + '\n')
print(sorted(tally.items()))
