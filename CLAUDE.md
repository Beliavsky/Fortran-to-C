# Working on xf2c (Fortran-to-C)

xf2c translates Fortran to C. It is written in Python: `xf2c.py` is a thin
wrapper around `xf2c_driver.py`; the translation is in `xf2c_core.py` (about
38,000 lines), with helpers in `xf2c_*.py`, `f2c_*_utils.py`, `fortran_scan.py`
and `xc_post.py`. The generated C uses the runtime `fortran_runtime.c`/`.h`.

`python xf2c.py prog.f90 --run` translates, builds with gcc and runs;
`--run-both` also builds the original with gfortran and compares the outputs.
xf2c's output is deliberately compact (it does not imitate gfortran's
list-directed formatting): compare outputs by value, with `fcompare.py`.

## History of this directory (2026-12-26)

- GitHub `Beliavsky/Fortran-to-C` had an April 2026 upload. The work after it
  (to 2026-10-13) was done in `c:\python\fortran\f2c`, a folder inside the
  author's local Pure-Fortran clone, whose git history tracked part of it.
- This clone was made from GitHub, and that folder's history (273 commits,
  extracted with `git subtree split`) was merged in: `main` is 275 commits
  ahead of `origin/main`, not yet pushed (push to a branch first:
  `git push -u origin main:oct-2026`).
- Files the old folder had but git never tracked were copied in by hand.
  More remain there: `c:\python\fortran\f2c` is the place to look for a file
  a test or a program needs. Do not edit that folder; copy from it.
- `c:\python\Fortran-to-Cpp` is a separate project (a local repository, no
  remote): a fork of this translator that writes C++, with work from June
  2026 on parameterized derived types and type-bound procedures
  (`xf2c_pdt.py`, `xf2c_tbp.py`). Fixes there may be worth porting here.

## Setup and tests

- Python: `c:\Programs\Python313\python.exe` has pytest; the miniconda Python
  first on PATH in cmd does not.
- `c:\Programs\Python313\python.exe -m pytest tests -q` (about 40 minutes).
  `fortran_files.txt` lists the Fortran programs of the regression test; the
  programs and their input files (`nums.txt`, `sales.txt`, `data.txt`,
  `words.txt`, `spy_efa_eem_tlt_lqd.csv`) are in this directory.
- First run here: `results_20261226_0525pm.txt`: 311 passed, 56 failed,
  4 xfailed, nearly all for files left in the old folder. Fixed on
  2026-12-26 by copying them in: 36 test programs; `gfortran_random_wrappers.f90`
  (built with programs that call RANDOM_NUMBER under `--run-both`); and
  helpers that lived in `c:\python\fortran` (the parent directory of the
  old folder), which the code finds in its own directory first now:
  `xfree.py` (fixed to free form), `xcommon.py` (COMMON rewriting) with
  `fortran_build.py`, `xmake_to_list.py` (Makefile parser), and `xbindc.py`.
- Beware: in the old layout, modules in `c:\python\fortran` were found
  silently. `xf2c_core.py` imports `xbindc` (BIND(C) procedures) and does
  without it if missing, so its absence showed only as BIND(C) headers
  rejected. `xreduce_fail.py` still imports `xextract_fortran_slice`, which
  is only in `c:\python\fortran`.
- Generated files (`temp_*`, `*.exe`, `*.o`, `*.mod`, files the programs write
  such as `squares.txt`, `numbers.txt`, `deleteme.txt`, `demo_inquire.txt`)
  belong in `.gitignore`, not in commits.

## Translating sfort's output

sfort (`c:\fortran\sfort`, a Fortran interpreter) has a backend that writes
plain Fortran (`sfort --emit-fortran prog.f90 -o out.f90`): it resolves
generics, removes COMMON (as module variables), and so on. One aim is to
translate that output to C with xf2c, so constructs sfort writes matter most.

`tools/sfort_scan.py` measures it: for a sample of sfort's test programs it
translates the original and sfort's output, and classifies each result (ok,
xf2c rejects, C does not compile, crash, wrong output):

    python tools/sfort_scan.py c:\fortran\sfort\build\gfortran_AC2F9A38A8D273D0\app\sfort.exe c:\fortran\sfort\tests\programs OUTDIR 150

Results on 2026-12-26 (`tools/results/sfort_scan_20261226.txt`; 124 usable
programs): correct C from the original 21 (the April version: 15), from
sfort's output 27 (April: 21). Of sfort's output that fails:

- xf2c rejects it (41): the implicit-none check does not know the
  intrinsics `associated`, `shiftl`, `dshiftl`, `iany`, `ichar`, `lge`, `bge`,
  `selected_char_kind`, `bessel_jn`, `bessel_yn`, `atan2d`, `loc`, or the
  attribute `contiguous` (17); `select type` (11); `namelist` and
  `do concurrent` (2 each); `deallocate` of a component, `flush`, assignment
  to a substring of an array element (`c(3)(2:3) = 'XY'`), procedure-pointer
  components, parameterized derived types.
- The C does not compile (36): syntax errors in the C written (10);
  intrinsics with no C translation, such as `size`, `kind`, `shape`, `sum`,
  `any`, `all`, `count`, `pack`, `transpose` (6); unknown type names (3).
- The C crashes (8): OPEN with `newunit=` or `recl=`, and INQUIRE, exit with
  status 1 and no message (4); allocatable arrays and components (2).
- Wrong output (9): module variables changed by a module procedure print 0
  in the main program (3 programs; matters most, since sfort turns COMMON
  into module variables); fixed-length CHARACTER not padded with blanks;
  zero-size arrays; E format and FORMAT statements; a procedure argument
  bound to the wrong function.
- Worse than the April version, both fixed on 2026-12-26: `random_seed(get=)`
  of an allocatable array passed size 1 ("Array size of GET is too small");
  `NameError: name 'byref_scalars' is not defined` for an elemental
  function in list-directed output. Left: `random_seed(get=s(1:8))` writes
  `s(1:8)` into the C; `maxval(norms(a))`, where `norms` returns an array of
  `size(a, 2)` elements, writes `size(2, 2)` into the C (the extent of an
  array function's result in terms of its actual arguments).

Suggested order: module variables; the intrinsics (in
the implicit-none check and in the C runtime together); OPEN with `newunit=`
and `recl=`; then the statements xf2c rejects.

## Conventions

- The author makes the commits: give `git add`/`git commit` commands rather
  than running them. Commit messages are one line, with no Co-Authored-By or
  other attribution lines.
- Keep the compact output; fix translations, not formatting.
