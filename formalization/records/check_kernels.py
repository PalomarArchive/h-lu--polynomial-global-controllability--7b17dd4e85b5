"""Check the exported proof terms with the six checkers bundled with Lean 4.36.

The default mode compiles both independent clients and runs leanexport on
the audited names. The optional --from-export mode verifies a previously
saved copy against the digest in kernels.txt. Only this second mode can
run without a local project build.
"""
import argparse
from collections import Counter
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from check_records import ALLOWED, ROOT, RECORDS, digest, require

sys.path.insert(0, str(ROOT))
import check as project


SCRATCH = ROOT / ".scratch"
KERNELS = {
    "nanoda_bin": (),
    "leanchecker": ("--from-export",),
    "leanchecker-paranoid": ("--from-export",),
    "con-ron": (),
    "con-leche": (),
    "lean4lean": ("--import",),
}
BUILTINS = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind",
            "propext", "Quot.sound", "Classical.choice"]


def report(*args):
    print(*args, flush=True)


def command(cmd, cwd, env):
    p = subprocess.run(cmd, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if p.returncode:
        sys.stderr.write(p.stdout)
        raise SystemExit(p.returncode)
    return p.stdout


def targets():
    names = []
    for path, prefix in [(ROOT / "Audit.lean", ""),
                         (RECORDS / "PaperCheck.lean", "PaperCheck."),
                         (RECORDS / "examples.lean.txt", "FrozenChecks.")]:
        names += [prefix + n for n in re.findall(r"^#print axioms (\S+)", path.read_text(), re.M)]
    require(len(names) == len(set(names)) == 413, "Missing or duplicate target")
    return names


def build_export(work, tools, env, names):
    project.verify_packages(False)
    paths = command(["lake", "--no-cache", "env", "printenv", "LEAN_PATH"], ROOT, env).strip()
    project.verify_search_path(paths)
    lean = tools / "lean"
    src = work / "FrozenChecks.lean"
    shutil.copyfile(RECORDS / "examples.lean.txt", src)
    e = dict(env, LEAN_PATH=paths)
    actual = command([lean, "-R", "records", "-o", work / "PaperCheck.olean",
                      "records/PaperCheck.lean"], ROOT, e)
    require(actual == (RECORDS / "paper-check.txt").read_text(), "Client output mismatch")
    actual = command([lean, "-R", work, "-o", work / "FrozenChecks.olean", src], ROOT, e)
    expected = (RECORDS / "examples.txt").read_text().split("PASS 4 frozen inputs", 1)[0]
    require(actual == expected, "Example output mismatch")
    e["LEAN_PATH"] = str(work) + os.pathsep + paths
    path = work / "proofs.ndjson"
    with path.open("xb") as f:
        subprocess.run([tools / "leanexport", "Bridge", "PaperCheck", "FrozenChecks", "--",
                        *BUILTINS, *names], stdout=f, cwd=ROOT, env=e, check=True)
    return path


def inspect_export(path, targets):
    """Read the declaration table. Expression and universe checking is done by the kernels."""
    prefixes = (b'{"meta"', b'{"in"', b'{"def"', b'{"thm"', b'{"quot"',
                b'{"inductive"', b'{"opaque"', b'{"axiom"')
    names = {0: ()}
    decls = {}
    ax = set()
    checksum = sha256()

    def record(kind, value):
        name = names[value["name"]]
        require(name not in decls and not value.get("isUnsafe"), f"Bad declaration {name}")
        if kind == "axiom":
            ax.add(name)
        decls[name] = kind

    with path.open("rb") as f:
        for i, row in enumerate(f, 1):
            checksum.update(row)
            if not row.startswith(prefixes):
                continue
            item = json.loads(row)
            if "meta" in item:
                require(i == 1 and item["meta"]["lean"]["githash"] == project.LEAN_COMMIT,
                        "Unexpected export metadata")
            elif "in" in item:
                name = item.get("str", item.get("num"))
                require(item["in"] not in names, "Repeated name index")
                names[item["in"]] = names[name["pre"]] + (name.get("str", name.get("i")),)
            elif "inductive" in item:
                for kind, entries in item["inductive"].items():
                    for entry in entries:
                        record(kind, entry)
            else:
                record(*next(iter(item.items())))
    require(ax == {tuple(n.split(".")) for n in ALLOWED}, "Unexpected set of axioms")
    for name in targets:
        require(decls.get(tuple(name.split("."))) == "thm", f"Missing theorem {name}")
    report("Export SHA-256", checksum.hexdigest())
    report("Declaration counts", json.dumps(Counter(decls.values()), sort_keys=True))
    report(f"PASS {len(targets)} targets with proof terms, {len(decls)} declarations, "
           f"axioms {', '.join(sorted(ALLOWED))}")
    return checksum.hexdigest()


def control_files(work, tools, env):
    # In a separate, small export replace one proof by the proposition
    # itself. It parses normally but has the wrong type.
    good, bad = work / "control.ndjson", work / "negative.ndjson"
    data = command([tools / "leanexport", "Init", "--", *BUILTINS,
                    "Nat.succ_ne_zero"], work, env)
    good.write_text(data)
    rows = data.splitlines(keepends=True)
    item = json.loads(rows[-1])
    item["thm"]["value"] = item["thm"]["type"]
    rows[-1] = json.dumps(item, separators=(",", ":")) + "\n"
    bad.write_text("".join(rows))
    return good, bad


def invoke(name, path, work, tools, env):
    arg = path
    if name == "nanoda_bin":
        arg = work / "nanoda.json"
        arg.write_text(json.dumps(dict(use_stdin=False, export_file_path=str(path),
                            permitted_axioms=sorted(ALLOWED), unpermitted_axiom_hard_error=True,
                            num_threads=2, nat_extension=True, string_extension=True)))
    return subprocess.run([tools / name, *KERNELS[name], arg], env=env, cwd=work,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)


def check_all(work, tools, env, path):
    good, bad = control_files(work, tools, env)
    control_env = env.copy()
    control_env.pop("LEAN_ABORT_ON_PANIC", None)
    for name in KERNELS:
        ok = invoke(name, good, work, tools, control_env)
        wrong = invoke(name, bad, work, tools, control_env)
        require(ok.returncode == 0, f"{name} failed the positive control\n{ok.stdout}")
        evidence = "def_eq" if name == "nanoda_bin" else "type mismatch"
        require(wrong.returncode != 0 and evidence in wrong.stdout.lower(),
                f"{name} did not report the expected failure\n{wrong.stdout}")
        report(f"Control {name} accepted original, rejected ill-typed copy "
               f"(exit {wrong.returncode})")
    for name in KERNELS:
        report("Checking", name)
        result = invoke(name, path, work, tools, env)
        if result.stdout:
            report(result.stdout.rstrip())
        require(result.returncode == 0, f"{name} exited with {result.returncode}")
        report("PASS", name, "exit 0")
    report("PASS all six checkers on the same export")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    opts = parser.add_mutually_exclusive_group()
    opts.add_argument("--from-export", type=Path, help="Use the recorded NDJSON or .ndjson.gz file.")
    opts.add_argument("--save-export", action="store_true", help="Also save the checked export in .scratch.")
    args = parser.parse_args()
    raw_export = args.from_export.resolve() if args.from_export else None
    os.chdir(ROOT)
    os.environ.pop("LEAN_PATH", None)
    os.environ.pop("LEAN_SRC_PATH", None)
    SCRATCH.mkdir(exist_ok=True)
    project.verify_paper()
    project.verify_sources()
    tools = Path(project.output("lean", "--print-prefix")) / "bin"
    require(project.LEAN_COMMIT in project.output("lean", "--version"), "Unexpected toolchain")
    for name in ["leanexport", *KERNELS]:
        report("Tool SHA-256", name, digest(tools / name))
    names = targets()
    with tempfile.TemporaryDirectory(prefix="kernels-", dir=SCRATCH) as tmp:
        work = Path(tmp)
        env = dict(os.environ, TMPDIR=tmp, LEAN_ABORT_ON_PANIC="1", LEAN_NUM_THREADS="2",
                   RAYON_NUM_THREADS="2", OMP_NUM_THREADS="2", GOMAXPROCS="2")
        if raw_export:
            path = work / "proofs.ndjson"
            reader = gzip.open if raw_export.suffix == ".gz" else open
            with reader(raw_export, "rb") as src, path.open("xb") as dst:
                shutil.copyfileobj(src, dst)
            record = (RECORDS / "kernels.txt").read_text()
            require(f"Export SHA-256 {digest(path)}\n" in record, "Export differs from the record")
        else:
            path = build_export(work, tools, env, names)
        sha = inspect_export(path, names)
        check_all(work, tools, env, path)
        require(digest(path) == sha, "Export changed during replay")
        if args.save_export:
            out = SCRATCH / f"theorem-1-3-{sha[:12]}.ndjson.gz"
            with (work / "archive").open("xb") as raw, path.open("rb") as src:
                with gzip.GzipFile("", "wb", 6, fileobj=raw, mtime=0) as dst:
                    shutil.copyfileobj(src, dst)
            if not out.exists():
                os.link(work / "archive", out)
            require(digest(out) == digest(work / "archive"), f"Conflicting file {out}")
            report("Compressed export SHA-256", digest(out), out.relative_to(ROOT))


if __name__ == "__main__":
    main()
