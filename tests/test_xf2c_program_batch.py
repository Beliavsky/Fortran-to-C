from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path


REPO_ROOT = Path(__file__).resolve().parents[1]


def test_program_batch_reads_manifest_and_targets_last_source(tmp_path: Path) -> None:
    manifest_dir = tmp_path / "corpus"
    manifest_dir.mkdir()
    (manifest_dir / "kind.f90").write_text("module kind_mod\nimplicit none\nend module kind_mod\n")
    (manifest_dir / "helper.f90").write_text("module helper_mod\nimplicit none\nend module helper_mod\n")
    (manifest_dir / "xdemo.f90").write_text("program demo\nimplicit none\nprint *, 'ok'\nend program demo\n")
    (manifest_dir / "demo_files.txt").write_text("kind.f90\nhelper.f90\nxdemo.f90\n")

    proc = subprocess.run(
        [
            sys.executable,
            str(REPO_ROOT / "xf2c_program_batch.py"),
            str(manifest_dir / "demo_files.txt"),
            "--xf2c",
            str(REPO_ROOT / "xf2c.py"),
            "--opts=--compile",
        ],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=False,
    )

    assert proc.returncode == 0, proc.stdout + proc.stderr
    assert "[TARGET] xdemo.f90" in proc.stdout
    assert "[BUILD] gfortran kind.f90 helper.f90 xdemo.f90" in proc.stdout
    assert "TOTAL=1 PASS=1 FAIL=0 SKIP=0" in proc.stdout
    assert "Total time:" in proc.stdout
    assert "Time compiling Fortran:" in proc.stdout
    assert "Time transpiling:" in proc.stdout
    assert "Time compiling C:" in proc.stdout


def test_program_batch_combines_manifest_sources_for_xf2c(tmp_path: Path) -> None:
    manifest_dir = tmp_path / "corpus"
    manifest_dir.mkdir()
    (manifest_dir / "m.f90").write_text(
        "module m\nimplicit none\ncontains\nfunction thrice(x) result(y)\nreal, intent(in) :: x\nreal :: y\ny = 3*x\nend function thrice\nend module m\n"
    )
    (manifest_dir / "xthrice.f90").write_text(
        "program xthrice\nuse m\nimplicit none\nprint *, thrice(10.0)\nend program xthrice\n"
    )
    (manifest_dir / "demo_files.txt").write_text("m.f90\nxthrice.f90\n")

    proc = subprocess.run(
        [
            sys.executable,
            str(REPO_ROOT / "xf2c_program_batch.py"),
            str(manifest_dir / "demo_files.txt"),
            "--xf2c",
            str(REPO_ROOT / "xf2c.py"),
            "--opts=--compile",
        ],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=False,
    )

    assert proc.returncode == 0, proc.stdout + proc.stderr
    assert "[BUILD] gfortran m.f90 xthrice.f90" in proc.stdout
    assert "[PASS] demo_files.txt" in proc.stdout


def test_program_batch_shows_failure_output_by_default_and_can_hide_it(tmp_path: Path) -> None:
    manifest_dir = tmp_path / "corpus"
    manifest_dir.mkdir()
    (manifest_dir / "xok.f90").write_text("program xok\nimplicit none\nprint *, 'ok'\nend program xok\n")
    (manifest_dir / "broken_files.txt").write_text("xok.f90\n")
    xf2c_stub = tmp_path / "xf2c_fail.py"
    xf2c_stub.write_text("import sys\nprint('stub xf2c failure')\nsys.exit(7)\n", encoding="utf-8")

    proc_show = subprocess.run(
        [
            sys.executable,
            str(REPO_ROOT / "xf2c_program_batch.py"),
            str(manifest_dir / "broken_files.txt"),
            "--xf2c",
            str(xf2c_stub),
            "--opts=--compile --max-errors 3",
        ],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=False,
    )

    assert proc_show.returncode != 0
    shown = proc_show.stdout + proc_show.stderr
    assert "[FAIL] broken_files.txt" in shown
    assert "stub xf2c failure" in shown

    proc_hide = subprocess.run(
        [
            sys.executable,
            str(REPO_ROOT / "xf2c_program_batch.py"),
            str(manifest_dir / "broken_files.txt"),
            "--xf2c",
            str(xf2c_stub),
            "--opts=--compile --max-errors 3",
            "--no-fail-output",
        ],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=False,
    )

    assert proc_hide.returncode != 0
    hidden = proc_hide.stdout + proc_hide.stderr
    assert "[FAIL] broken_files.txt" in hidden
    assert "stub xf2c failure" not in hidden


def test_program_batch_reads_multi_program_list_with_dir_header(tmp_path: Path) -> None:
    corpus = tmp_path / "corpus"
    corpus.mkdir()
    (corpus / "m.f90").write_text(
        "module m\nimplicit none\ncontains\ninteger function inc(i)\ninteger, intent(in) :: i\ninc = i + 1\nend function inc\nend module m\n"
    )
    (corpus / "xone.f90").write_text("program xone\nuse m\nimplicit none\nprint *, inc(1)\nend program xone\n")
    (corpus / "xtwo.f90").write_text("program xtwo\nuse m\nimplicit none\nprint *, inc(2)\nend program xtwo\n")
    program_list = tmp_path / "program_list.txt"
    program_list.write_text(f"dir: {corpus}\nm.f90 xone.f90\nm.f90 xtwo.f90\n")

    proc = subprocess.run(
        [
            sys.executable,
            str(REPO_ROOT / "xf2c_program_batch.py"),
            "--program-list",
            str(program_list),
            "--xf2c",
            str(REPO_ROOT / "xf2c.py"),
            "--opts=--compile",
        ],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=False,
    )

    assert proc.returncode == 0, proc.stdout + proc.stderr
    assert "[TARGET] xone.f90" in proc.stdout
    assert "[TARGET] xtwo.f90" in proc.stdout
    assert "TOTAL=2 PASS=2 FAIL=0 SKIP=0" in proc.stdout


def test_program_batch_scans_makefile_programs(tmp_path: Path) -> None:
    corpus = tmp_path / "corpus"
    corpus.mkdir()
    (corpus / "m.f90").write_text(
        "module m\nimplicit none\ncontains\ninteger function twice(i)\ninteger, intent(in) :: i\ntwice = 2*i\nend function twice\nend module m\n"
    )
    (corpus / "xmain.f90").write_text("program xmain\nuse m\nimplicit none\nprint *, twice(3)\nend program xmain\n")
    (corpus / "Makefile").write_text(
        "EXE = xmain\n"
        "OBJS = m.o xmain.o\n"
        "$(EXE): $(OBJS)\n"
        "\tgfortran $(OBJS) -o $(EXE)\n"
        "m.o: m.f90\n"
        "xmain.o: xmain.f90\n"
    )

    proc = subprocess.run(
        [
            sys.executable,
            str(REPO_ROOT / "xf2c_program_batch.py"),
            "--makefile",
            str(corpus / "Makefile"),
            "--xf2c",
            str(REPO_ROOT / "xf2c.py"),
            "--opts=--compile",
        ],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=False,
    )

    assert proc.returncode == 0, proc.stdout + proc.stderr
    assert "[PROGRAM] xmain" in proc.stdout
    assert "[BUILD] gfortran m.f90 xmain.f90" in proc.stdout
    assert "TOTAL=1 PASS=1 FAIL=0 SKIP=0" in proc.stdout


def test_program_batch_makefile_keeps_target_named_module_before_main_program(tmp_path: Path) -> None:
    corpus = tmp_path / "corpus"
    corpus.mkdir()
    (corpus / "garch.f90").write_text(
        "module garch_mod\nimplicit none\ncontains\ninteger function answer()\nanswer = 42\nend function answer\nend module garch_mod\n"
    )
    (corpus / "garch_main.f90").write_text(
        "program garch_main\nuse garch_mod\nimplicit none\nprint *, answer()\nend program garch_main\n"
    )
    (corpus / "Makefile").write_text(
        "garch.exe: garch_main.o garch.o\n"
        "\tgfortran garch_main.o garch.o -o garch.exe\n"
        "garch_main.o: garch_main.f90\n"
        "garch.o: garch.f90\n"
    )

    proc = subprocess.run(
        [
            sys.executable,
            str(REPO_ROOT / "xf2c_program_batch.py"),
            "--makefile",
            str(corpus / "Makefile"),
            "--xf2c",
            str(REPO_ROOT / "xf2c.py"),
            "--opts=--compile",
        ],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=False,
    )

    assert proc.returncode == 0, proc.stdout + proc.stderr
    assert "[BUILD] gfortran garch.f90 garch_main.f90" in proc.stdout
    assert "TOTAL=1 PASS=1 FAIL=0 SKIP=0" in proc.stdout


def test_program_batch_max_fail_stops_after_n_failures(tmp_path: Path) -> None:
    corpus = tmp_path / "corpus"
    corpus.mkdir()
    (corpus / "xbad1.f90").write_text("program xbad1\nimplicit none\nprint *, 'bad1'\nend program xbad1\n")
    (corpus / "xbad2.f90").write_text("program xbad2\nimplicit none\nprint *, 'bad2'\nend program xbad2\n")
    program_list = tmp_path / "program_list.txt"
    program_list.write_text(f"dir: {corpus}\nxbad1.f90\nxbad2.f90\n")
    xf2c_stub = tmp_path / "xf2c_fail.py"
    xf2c_stub.write_text("import sys\nprint('stub xf2c failure')\nsys.exit(7)\n", encoding="utf-8")

    proc = subprocess.run(
        [
            sys.executable,
            str(REPO_ROOT / "xf2c_program_batch.py"),
            "--program-list",
            str(program_list),
            "--xf2c",
            str(xf2c_stub),
            "--opts=--compile --max-errors 3",
            "--max-fail",
            "1",
            "--no-fail-output",
        ],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=False,
    )

    assert proc.returncode == 1
    assert "[TARGET] xbad1.f90" in proc.stdout
    assert "[TARGET] xbad2.f90" not in proc.stdout
    assert "[STOP] reached --max-fail 1" in proc.stdout
    assert "TOTAL=1 PASS=0 FAIL=1 SKIP=0" in proc.stdout


def test_program_batch_can_keep_combined_source(tmp_path: Path) -> None:
    corpus = tmp_path / "corpus"
    corpus.mkdir()
    (corpus / "xbad.f90").write_text("program xbad\nimplicit none\nprint *, 'bad'\nend program xbad\n")
    (corpus / "bad_files.txt").write_text("xbad.f90\n")
    xf2c_stub = tmp_path / "xf2c_fail.py"
    xf2c_stub.write_text("import sys\nprint('stub xf2c failure')\nsys.exit(7)\n", encoding="utf-8")

    proc = subprocess.run(
        [
            sys.executable,
            str(REPO_ROOT / "xf2c_program_batch.py"),
            str(corpus / "bad_files.txt"),
            "--xf2c",
            str(xf2c_stub),
            "--opts=--compile --max-errors 3",
            "--keep-source",
            "--no-fail-output",
        ],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=False,
    )

    assert proc.returncode != 0
    match = re.search(r"^\[KEEP\] combined source: (.+)$", proc.stdout, re.MULTILINE)
    assert match, proc.stdout
    kept_path = Path(match.group(1).strip())
    try:
        assert kept_path.is_file()
        assert "xf2c_program_batch source: xbad.f90" in kept_path.read_text(encoding="utf-8")
    finally:
        kept_path.unlink(missing_ok=True)


def test_program_batch_fortran_build_fail_skips_xf2c_and_not_max_fail(tmp_path: Path) -> None:
    corpus = tmp_path / "corpus"
    corpus.mkdir()
    (corpus / "xbad.f90").write_text("program xbad\nimplicit none\nprint *, missing\nend program xbad\n")
    (corpus / "xok.f90").write_text("program xok\nimplicit none\nprint *, 'ok'\nend program xok\n")
    program_list = tmp_path / "program_list.txt"
    program_list.write_text(f"dir: {corpus}\nxbad.f90\nxok.f90\n")
    marker = tmp_path / "xf2c_marker.txt"
    xf2c_stub = tmp_path / "xf2c_pass.py"
    xf2c_stub.write_text(
        "import pathlib, sys\n"
        f"pathlib.Path({str(marker)!r}).write_text(pathlib.Path({str(marker)!r}).read_text() + 'called\\n' if pathlib.Path({str(marker)!r}).exists() else 'called\\n')\n"
        "sys.exit(0)\n",
        encoding="utf-8",
    )

    proc = subprocess.run(
        [
            sys.executable,
            str(REPO_ROOT / "xf2c_program_batch.py"),
            "--program-list",
            str(program_list),
            "--xf2c",
            str(xf2c_stub),
            "--opts=--compile",
            "--max-fail",
            "1",
            "--no-fail-output",
        ],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=False,
    )

    assert proc.returncode == 1
    assert "[FORTRAN FAIL]" in proc.stdout
    assert "[TARGET] xok.f90" in proc.stdout
    assert "[FORTRAN PASS]" in proc.stdout
    assert "[PASS]" in proc.stdout
    assert "[STOP] reached --max-fail" not in proc.stdout
    assert "TOTAL=2 PASS=1 FAIL=0 SKIP=0 FORTRAN_FAIL=1" in proc.stdout
    assert "FAILED FORTRAN BUILDS:" in proc.stdout
    assert marker.read_text(encoding="utf-8") == "called\n"


def test_program_batch_combined_fortran_build_fail_skips_xf2c_and_not_max_fail(tmp_path: Path) -> None:
    corpus = tmp_path / "corpus"
    corpus.mkdir()
    (corpus / "xok.f").write_text(
        "      program xok\n"
        "      print *,\n"
        "     & 'ok'\n"
        "      end\n"
    )
    program_list = tmp_path / "program_list.txt"
    program_list.write_text(f"dir: {corpus}\nxok.f\n")
    marker = tmp_path / "xf2c_marker.txt"
    xf2c_stub = tmp_path / "xf2c_pass.py"
    xf2c_stub.write_text(
        "import pathlib, sys\n"
        f"pathlib.Path({str(marker)!r}).write_text('called\\n')\n"
        "sys.exit(0)\n",
        encoding="utf-8",
    )
    proc = subprocess.run(
        [
            sys.executable,
            str(REPO_ROOT / "xf2c_program_batch.py"),
            "--program-list",
            str(program_list),
            "--xf2c",
            str(xf2c_stub),
            "--opts=--compile",
            "--max-fail",
            "1",
            "--keep-source",
        ],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=False,
    )

    assert proc.returncode == 1
    assert "[FORTRAN PASS]" in proc.stdout
    assert "[COMBINED FORTRAN FAIL]" in proc.stdout
    assert "[STOP] reached --max-fail" not in proc.stdout
    assert "TOTAL=1 PASS=0 FAIL=0 SKIP=0 FORTRAN_FAIL=0 COMBINED_FORTRAN_FAIL=1" in proc.stdout
    assert "FAILED COMBINED FORTRAN BUILDS:" in proc.stdout
    assert not marker.exists()
