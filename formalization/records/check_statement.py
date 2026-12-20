"""Read the four pairs using Mathlib alone, then prove exactly those definitions with Bridge."""
import os
from pathlib import Path
import subprocess
import sys

from check_records import ROOT, RECORDS, require, verify_statement


def run(cmd, env, data=None):
    p = subprocess.run(cmd, cwd=ROOT, env=env, text=True, input=data,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        sys.stderr.write(p.stdout)
        raise SystemExit(p.returncode)
    return p.stdout


def main():
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SRC_PATH", None)
    env.setdefault("LEAN_NUM_THREADS", "3")
    paths = run(["lake", "--no-cache", "env", "printenv", "LEAN_PATH"], env).strip()
    entries = [Path(entry).resolve() for entry in paths.split(os.pathsep)]
    local = ROOT / ".lake/build/lib/lean"
    require(local in entries, "Missing project import directory")
    package_dir = ROOT / ".lake/packages"
    lean_dir = Path(run(["lean", "--print-prefix"], env).strip()).resolve() / "lib/lean"
    extern = [p for p in entries if p != local]
    require(all(p == lean_dir or p.is_relative_to(package_dir) for p in extern),
            "Unexpected import path while reading the standalone statement")

    src = (RECORDS / "PaperCheck.lean").read_text()
    before = src[:src.index("theorem validity")]
    require(before.startswith("import Bridge\n") and "GC." not in before,
            "The statement must be independent of project definitions")
    bare = before.replace("import Bridge\n", "import Mathlib\n", 1)
    bare += src[src.index("#print State"):src.index("#print axioms")] + "end PaperCheck\n"
    env["LEAN_PATH"] = os.pathsep.join(map(str, extern))
    expected = run(["lean", "--stdin"], env, bare)

    env["LEAN_PATH"] = paths
    actual = run(["lean", "records/PaperCheck.lean"], env)
    require(actual.split("'PaperCheck.validity'", 1)[0] == expected,
            "Different printed definitions with and without Bridge")
    verify_statement(actual)
    sys.stdout.write(actual)


if __name__ == "__main__":
    main()
