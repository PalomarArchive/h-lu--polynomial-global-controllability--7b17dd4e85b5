#!/usr/bin/env python3
"""Offline replay. Run from a fresh, writable extraction. No installation steps."""
import argparse
import difflib
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
PY = [sys.executable, "-B"]
VERSION = "4.33.0"
ORIGINAL = "4b2fb1739d9dde92dce4d56e1fb433f15a0b89636f5839b00c7ddc9fd9903a3e"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EVENTS = []


def emit(line):
    print(line, flush=True)
    EVENTS.append(line)


def execute(command, directory, *, expected=0, stdin="", env=None):
    p = subprocess.run(command, cwd=directory, env=env, text=True, encoding="utf-8",
                       input=stdin, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode != expected:
        sys.stderr.write(p.stdout)
        raise SystemExit(f"exit {p.returncode} instead of {expected} from {command[0:4]}")
    return p.stdout.strip()


def replay_python(scratch):
    code = ROOT / "code"
    env = dict(os.environ, TMPDIR=str(scratch), PYTHONDONTWRITEBYTECODE="1",
               PYTHONNOUSERSITE="1", PYTHONUTF8="1")
    env.pop("PYTHONPATH", None)

    def invoke(*args, expected=0):
        result = execute(PY + list(args), code, expected=expected, env=env)
        for line in result.splitlines():
            emit(line)
        return result

    emit("[Article: integer reductions]")
    invoke("check_short.py")
    invoke("check_current.py")
    for name in ("integer-root", "half-root"):
        output = scratch / (name+".json")
        invoke("short.py", f"integer-examples/{name}.json", "--output", str(output))
        if output.read_bytes() != (ROOT/"output"/"short"/output.name).read_bytes():
            raise SystemExit("direct example differs")
    for stage in ("base", "affine", "scalar", "integer"):
        invoke("current.py", "examples/unbounded.json", "--stage", stage)

    emit("[Article: finite certificates]")
    invoke("check_certificates.py")
    for system, j, family, flags, status in [
        ("cubic", 1, "unit", [], 0),
        ("escape", 1, "overlap", [], 0),
        ("integrator", 2, "timed", ["--prescribed"], 0),
        ("cubic", 2, "unit", [], 1),
    ]:
        emit(f"{system}.json  j={j}  {family}.json" + ("  --prescribed" if flags else ""))
        result = invoke("certificate.py", f"certificates/{system}.json", str(j),
                        f"certificates/{family}.json", *flags, expected=status)
        if status == 1 and result != "REJECT interiors do not cover the requested box":
            raise SystemExit("wrong reason for rejecting the proposed cover")
        if status == 0 and not result.startswith("ACCEPT "):
            raise SystemExit("missing positive verdict")

    emit("[Legacy nonnegative construction: separate regression suite]")
    invoke("check.py")
    for name in ("root", "no-root"):
        output = scratch / (name+".json")
        invoke("h10.py", f"h10-examples/{name}.json", "--output", str(output))
        if output.read_bytes() != (ROOT/"output"/"examples"/output.name).read_bytes():
            raise SystemExit("legacy example differs")
    emit("PASS Python")


def replay_lean(scratch):
    emit("[Lean: standard library, partial algebra only]")
    binary = shutil.which(os.environ.get("LEAN", "lean"))
    if not binary:
        raise SystemExit("Lean 4.33.0 required. Set LEAN to the installed executable.")
    binary = os.path.abspath(binary)
    env = dict(os.environ, LEAN_PATH=str(scratch), TMPDIR=str(scratch))
    version = execute([binary, "--version"], scratch, env=env)
    if f"version {VERSION}," not in version:
        raise SystemExit(f"Expected Lean {VERSION}, found {version}")
    emit("Lean " + VERSION)
    files = [ROOT / "lean" / (name+".lean") for name in ("Algebra", "Classification")]
    if hashlib.sha256(files[0].read_bytes()).hexdigest() != ORIGINAL:
        raise SystemExit("the original Algebra.lean has changed")
    names = []
    for src, expected in zip(files, (35, 8), strict=True):
        shutil.copyfile(src, scratch / src.name)
        declarations = re.findall(r"^theorem\s+(\S+)", src.read_text(encoding="utf-8"), re.M)
        if len(declarations) != expected:
            raise SystemExit(f"unexpected theorem count in {src.name}")
        names.extend("ReachabilityAudit."+name for name in declarations)
        output = execute([binary, "-o", src.stem+".olean", src.name], scratch, env=env)
        if output:
            raise SystemExit("unexpected Lean diagnostic\n"+output)
        emit(f"OK  {src.name} ({expected} theorem declarations)")

    query = "import Classification\n"+"".join(f"#print axioms {n}\n" for n in names)
    answer = execute([binary, "--stdin"], scratch, stdin=query, env=env)
    found = set()
    axioms = set()
    for line in answer.splitlines():
        match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|"
                             r"depends on axioms: \[(.*)\])", line)
        if not match:
            raise SystemExit("unrecognized axiom report: "+line)
        found.add(match.group(1))
        if match.group(2):
            axioms.update(a.strip() for a in match.group(2).split(","))
    if found != set(names) or len(found) != len(names) or not axioms <= ALLOWED:
        raise SystemExit(f"unexpected declarations or axioms: {found ^ set(names)}, {axioms}")
    emit(f"OK  #print axioms for {len(names)} theorems: "+", ".join(sorted(axioms)))
    emit("PASS Lean")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    partial = parser.add_mutually_exclusive_group()
    partial.add_argument("--python-only", action="store_true")
    partial.add_argument("--lean-only", action="store_true")
    args = parser.parse_args()
    if sys.version_info < (3, 10):
        raise SystemExit("Use Python 3.10 or newer.")
    with TemporaryDirectory(prefix="audit-", dir=ROOT) as temp:
        if not args.lean_only:
            replay_python(Path(temp))
        if not args.python_only:
            replay_lean(Path(temp))
    if args.python_only or args.lean_only:
        return
    expected = (ROOT / "EXPECTED.txt").read_text(encoding="utf-8").splitlines()
    if EVENTS != expected:
        print("\n".join(difflib.unified_diff(expected, EVENTS, "expected", "actual", lineterm="")))
        raise SystemExit("output differs from EXPECTED.txt")
    print("PASS complete transcript matches EXPECTED.txt")


if __name__ == "__main__":
    main()
