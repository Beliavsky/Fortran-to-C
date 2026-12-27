# Fortran-to-C

`xf2c.py` is a Python source-to-source transpiler, developed with Codex, that converts a substantial subset of Fortran into readable C.

It is intended for:

- understanding and inspecting translated code
- building small and medium Fortran examples as C programs
- regression-testing Fortran and generated C side by side
- growing coverage incrementally from real Fortran codes

It is not positioned as a full Fortran compiler. It emits C source and then uses a C compiler such as `gcc` or `clang`.

## Current Status

The project currently handles a broad practical subset of Fortran used in the example corpus in this repository, including:

- `program`, `module`, `use`, contained procedures
- `function`, `subroutine`, optional arguments, generic interfaces with module procedures
- simple derived types, selected type-bound procedures, and selected operator overloading
- `allocatable`, `pointer`, `target`, `save`, `parameter`
- scalar and array expressions
- array constructors, array sections, lower bounds other than `1`
- `size`, `shape`, `lbound`, `ubound`
- `sum`, `product`, `minval`, `maxval`, `count`, `any`, `all`, `dot_product`
- `spread`, `reshape` including `order=`, `pack`
- `minloc`, `maxloc`, `findloc`
- `forall`
- scalar complex numbers and common complex intrinsics
- allocatable strings and many common CHARACTER operations
- list-directed output and a growing subset of formatted I/O
- stream I/O, `rewind`, and `backspace`
- `select case`, including character selectors and numeric ranges
- `where`, `associate`, and `allocate` with `source=` or `mold=`
- internal reads and writes, including into array sections
- generic resolution, defined operators, and array-valued function results
- `bind(c)` procedures (with [xbindc.py](xbindc.py))
- `common` blocks, rewritten as module variables before translation (with [xcommon.py](xcommon.py))
- fixed-form source (`.f`, or `--fixed-form`), converted to free form before translation (with [xfree.py](xfree.py))

The generated C includes only the standard headers and runtime it uses, and combines declarations with their initialization where possible.

Coverage is still incomplete. The project is driven by real examples, so unsupported features are added as they are encountered and generalized.

## Requirements

- Python 3
- A Fortran compiler for `--run-both` or `--compile-both`
  - typically `gfortran`
- A C compiler for generated C
  - `gcc` is the default target
  - `clang` is also supported
  - `cl.exe` support exists as an option, but `gcc` is the primary target and `clang` is secondary
- `pytest`, to run the test suite

## Main Files

- [xf2c.py](xf2c.py): thin CLI entry point
- [xf2c_driver.py](xf2c_driver.py): CLI, build, run, and orchestration
- [xf2c_core.py](xf2c_core.py): main transpilation logic
- [fortran_scan.py](fortran_scan.py): scanning and validation
- [fortran_runtime.c](fortran_runtime.c): shared C runtime helpers
- [fortran_runtime.h](fortran_runtime.h): shared runtime declarations
- [xc_post.py](xc_post.py): conservative C readability cleanup
- [xnormalize.py](xnormalize.py): output normalization used by `--pretty`
- [xf2c_batch.py](xf2c_batch.py): cross-platform runner for many Fortran files
- [xf2c_example_md.py](xf2c_example_md.py): export a Fortran example, generated C, and both outputs to Markdown

Helpers of the translator:

- [f2c_expr_utils.py](f2c_expr_utils.py), [f2c_type_utils.py](f2c_type_utils.py), [f2c_call_utils.py](f2c_call_utils.py): expression scanning, C type compatibility, and call lowering, split out of `xf2c_core.py`
- [xf2c_derived.py](xf2c_derived.py): local derived types
- [xf2c_textutil.py](xf2c_textutil.py): text utilities
- [xfree.py](xfree.py): fixed-form to free-form conversion
- [xcommon.py](xcommon.py) and [fortran_build.py](fortran_build.py): rewriting `common` blocks as module variables
- [xbindc.py](xbindc.py): `bind(c)` procedures

Running many programs and testing:

- [xf2c_program_batch.py](xf2c_program_batch.py): runner for complete programs of several files, from source-list manifests or a Makefile
- [xmake_to_list.py](xmake_to_list.py): list the programs a Makefile builds, for `xf2c_program_batch.py`
- [fcompare.py](fcompare.py): compare a program's output with the expected, allowing for different formatting of numbers
- [tools/sfort_scan.py](tools/sfort_scan.py): measure how well xf2c translates the test programs of [sfort](https://github.com/Beliavsky/sfort), from their source and from the Fortran sfort's backend writes
- [tests](tests): the pytest suite

## Basic Usage

Generate C:

```cmd
python xf2c.py xhello.f90
```

Write generated C to stdout as well:

```cmd
python xf2c.py xhello.f90 --tee
```

Compile generated C:

```cmd
python xf2c.py xhello.f90 --compile
```

Compile and run generated C:

```cmd
python xf2c.py xhello.f90 --run
```

Build and run both the original Fortran and the generated C:

```cmd
python xf2c.py xhello.f90 --run-both
```

Normalize displayed output from both runs for easier comparison:

```cmd
python xf2c.py xhello.f90 --run-both --pretty
```

## Output Files

By default, generated C is written as:

```text
temp_<source-stem>.c
```

Examples:

- `xhello.f90` -> `temp_xhello.c`
- `xstream.f90` -> `temp_xstream.c`

Use `--out` to choose the output filename explicitly:

```cmd
python xf2c.py xhello.f90 --out hello_transpiled.c
```

## Useful Options

```text
--out FILE         write generated C to FILE (default: temp_<stem>.c)
--tee              print generated C
--compile          compile generated C
--compile-c        compile generated C only, no link
--run              compile and run generated C
--run-both         run original Fortran and generated C
--run-diff         with --run-both, compare the two outputs
--time-both        with --run-both, time each executable run
--terse            with --run-both, print only the two programs' output
--compile-both     build original Fortran and generated C
--compile-both-c   compile original Fortran and generated C only, no link
--one-line         collapse simple one-statement C blocks
--annotate         add original-Fortran comments before translated code
--partial          keep only procedures whose translation (and that of their dependencies) succeeds
--raw              disable C postprocessing (--postprocess, the default, enables it)
--no-banner        omit the generated-by comment at the top of the C
--single-file      embed runtime helpers directly into the generated C file
--clang            compile generated C with clang
--msvc             compile generated C with cl.exe
--pretty           normalize displayed run output only
--no-validate      skip pre-validation
--max-errors N     show at most N diagnostics (0: all)
--std STD          language mode for validation, as --std=f2023
--free-form        treat the input as free form, whatever its extension
--fixed-form       treat the input as fixed form, whatever its extension
--mode-each        process each of several input files independently
--out-dir DIR      output directory, with --mode-each
--summary          print a table of per-file build results
```

Examples:

```cmd
python xf2c.py xmean_sd.f90 --run-both --pretty
python xf2c.py xreturns.f90 --compile --tee
python xf2c.py xstream.f90 --single-file --run
python xf2c.py xcomplex.f90 --compile --clang
```

## Raw vs Postprocessed C

By default, generated C is postprocessed for readability.

That cleanup currently does conservative transformations such as:

- removing dead loop labels
- simplifying constant integer expressions
- reducing redundant parentheses
- consolidating declarations
- improving generated temporary names

To see the raw transpiler output:

```cmd
python xf2c.py xsum_dim.f90 --raw --tee
```

## Shared Runtime vs Single File

By default, generated programs include and link the shared runtime:

- [fortran_runtime.h](fortran_runtime.h)
- [fortran_runtime.c](fortran_runtime.c)

This keeps emitted C shorter and more readable.

If you want one standalone generated C file:

```cmd
python xf2c.py xread.f90 --single-file
```

## Running Many Examples

Run several files directly:

```cmd
python xf2c_batch.py xhello.f90 xlogical.f90
```

Use an optional manifest file:

```cmd
python xf2c_batch.py --file-list fortran_files.txt
```

Limit how many files are processed:

```cmd
python xf2c_batch.py --file-list fortran_files.txt --limit 5
```

The default `xf2c.py` options used by the batch runner are:

```text
--run-both --tee
```

Override them if needed:

```cmd
python xf2c_batch.py xhello.f90 --opts "--compile"
```

For complete programs of several source files, `xf2c_program_batch.py` reads manifests that list each program's sources in compilation order (`*_files.txt` by default), a list of programs written by `xmake_to_list.py`, or a Makefile:

```cmd
python xf2c_program_batch.py --root path\to\project
python xf2c_program_batch.py --makefile path\to\Makefile
```

## Testing

The test suite translates, builds, and runs the programs listed in [fortran_files.txt](fortran_files.txt) with `--run-both` and compares the outputs with gfortran's, besides tests of particular features and of the batch runners:

```cmd
python -m pytest tests -q
```

It takes about an hour. On 2026-12-27: 361 passed, 10 xfailed (programs with known gaps).

xf2c's output is compact rather than a copy of gfortran's list-directed formatting, so to compare a program's output with gfortran's by value, use `fcompare.py`: numbers match when they agree to the precision of the one printed with fewer digits, and spacing is ignored.

```cmd
python fcompare.py expected.txt actual.txt
```

## Example

- [xreturns_stats.md](xreturns_stats.md): example page showing the Fortran source, generated C, and both outputs for a program that reads stock prices and computes returns statistics and correlations. Many other examples are [here](https://github.com/Beliavsky/Fortran-to-C-Examples).

## What Works Well Today

The project is strongest on:

- numerically oriented procedural code
- arrays and common array intrinsics
- string handling used in practical examples
- small module-based programs
- source inspection and debugging of translated output

The generated C is intended to be readable, especially with the default postprocessing enabled.

## Current Limitations

This is still a subset transpiler. You should expect gaps.

Known limits include:

- some formatted I/O patterns are still unsupported
- some advanced module and interface cases still need work
- polymorphic and richer object-oriented Fortran is only partially handled
- fixed-form code is converted to free form first, so it is supported as far as that conversion and the translation of the result go
- `gcc` is the primary supported C compiler; `clang` is useful; `msvc` is not a current priority

If a construct is unsupported, the transpiler usually emits a clear validation or `/* unsupported: ... */` marker showing what still needs lowering.

## Recommended Workflow

For a new example:

1. Run:

```cmd
python xf2c.py your_file.f90 --run-both --pretty
```

2. If validation fails, fix or extend the transpiler.

3. If C builds but output differs, inspect:

```cmd
python xf2c.py your_file.f90 --run-both
python xf2c.py your_file.f90 --tee
```

4. Keep a small regression example and rerun it after each extension.

## Project Direction

The long-term goal is broad practical coverage of Fortran-to-C translation while keeping generated C understandable.

This project is best thought of as:

- a Fortran-to-C transpiler
- a source-to-source compiler in workflow style

but not a replacement for a full native Fortran compiler.
