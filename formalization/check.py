"""Local, offline proof audit for frozen Theorem 1.3. Requires the locked packages."""
import argparse
import difflib
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
PAPER = ROOT.parent
PDF = PAPER / "output/pdf/global-controllability.pdf"
PDF_HASH = "b2c9f4891f267b538d0cf65ba5810a31dec57a29be96ee4f9912a7b16afc0a01"
FROZEN_HASH = "ee3b49e0ea9fb7d2b9bd1fbc04db968c0946383eda26fdcfc6fd00542203c52d"
LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
LOCK_HASH = "1eb8acd48ea5f348711de7e2bda937933632f30d52857dc744ad561cdc842378"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(
    r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by|extern|run_tac)\b"
)
MAINS = {"GC.theorem_1_3", "GC.Target.theorem_1_3_proved", "GC.Target.theorem_1_3_AC",
         "GC.Target.verifier_specs", "GC.Target.total_programs",
         "GC.Target.reduction_formula", "GC.Target.compilePair_prim",
         "GC.Target.search_spec", "GC.Target.compileSearch_pr", "GC.Arithmetic.pinned_prefix",
         "GC.Cert.clock_rank", "GC.Cert.general_box", "GC.Cert.scalar_box",
         "GC.Examples.escape_rejected", "GC.Examples.asymmetric_certificates",
         "GC.Cert.Direct.one_piece", "GC.Cert.Direct.test_pr", "GC.Cert.box_specs",
         "GC.Cert.general_boxTest", "GC.Cert.scalar_boxTest", "GC.Target.all_decision_programs",
         "GC.Examples.escape_transfers", "GC.Examples.integrator_timed_box",
         "GC.Examples.escape_boundary_rejected", "GC.Cert.free_endpoint_rank",
         "GC.Cert.joint_endpoint_rank", "GC.Frozen.theorem_1_3_partition",
         "GC.Frozen.steers_iff", "GC.Frozen.no_common_bound",
         "GC.Cert.checked_covers", "GC.Cert.supported_sound", "GC.Cert.supported_nonempty",
         "GC.Cert.ordinary_using", "GC.Cert.timed_using", "GC.Cert.pieces_pr",
         "GC.Cert.general_words", "GC.Cert.scalar_words", "GC.SignedExamples.compiled_examples",
         "GC.Frozen.one_compiler", "GC.Frozen.embed_obstruction"}
MAINS.update("GC.Target." + form + "_" + time + "_" + result
             for form in ["general", "scalar"] for time in ["free", "timed"]
             for result in ["pi2", "failure_sigma2"])


def report(*args):
    print(*args, flush=True)


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def output(*args):
    result = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if result.returncode:
        report(result.stdout)
        raise SystemExit(f"Failed ({result.returncode}) {' '.join(args)}")
    return result.stdout.strip()


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_hash(path, expected):
    require(digest(path) == expected, f"SHA-256 mismatch in {path}")


def verify_paper():
    sums = PAPER / "SHA256SUMS"
    check_hash(sums, FROZEN_HASH)
    lines = sums.read_text().splitlines()
    require(len(lines) == 60, "Wrong number of frozen files")
    for line in lines:
        sha, name = line.split(None, 1)
        require((PAPER / name).resolve().is_relative_to(PAPER), f"Nonlocal member {name}")
        check_hash(PAPER / name, sha)
    check_hash(PDF, PDF_HASH)
    info = output("pdfinfo", str(PDF))
    require(re.search(r"^Pages:\s+26\s*$", info, re.M), "Expected a 26-page paper")
    report("v1.1.0  DOI 10.5281/zenodo.25454345  pages 26  frozen files 60/60")
    report("PDF SHA-256", PDF_HASH)
    report("Frozen SHA256SUMS SHA-256", FROZEN_HASH)


def rebuild_paper():
    """Run the unmodified release scripts in a disposable local copy."""
    with tempfile.TemporaryDirectory(prefix="paper-", dir=ROOT / ".scratch") as tmp:
        dest = Path(tmp)
        sums = PAPER / "SHA256SUMS"
        shutil.copyfile(sums, dest / sums.name)
        for line in sums.read_text().splitlines():
            _, name = line.split(None, 1)
            (dest / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(PAPER / name, dest / name)
        report(output("pdflatex", "--version").splitlines()[0])
        for cmd in (["verify.py"], ["source/build.py"], ["verify.py", "--built"]):
            subprocess.run([sys.executable, "-B", *cmd], cwd=dest, check=True)
        rebuilt = dest / "build" / PDF.name
        require(rebuilt.read_bytes() == PDF.read_bytes(), "Comparison with frozen PDF failed")
        report("PASS rebuilt PDF matches the frozen worktree byte for byte")


def verify_packages(verbose):
    check_hash(Path("lake-manifest.json"), LOCK_HASH)
    manifest = json.loads(Path("lake-manifest.json").read_bytes())
    require(len(manifest["packages"]) == 9, "Expected nine pinned dependencies")
    for pkg in manifest["packages"]:
        path = Path(manifest["packagesDir"]) / pkg["name"]
        require(path.resolve() == ROOT / path, f"Nonlocal dependency {path}")
        require((path / ".git").is_dir(), f"Missing pinned local dependency {path}")
        git = ["git", "--no-optional-locks", "-C", str(path)]
        rev = output(*git, "rev-parse", "HEAD")
        require(rev == pkg["rev"], f"Revision mismatch in {path}")
        require(not output(*git, "status", "--porcelain=v1", "--untracked-files=all"), f"Dirty checkout {path}")
        if verbose:
            report(pkg["name"], rev)


def package_paths():
    manifest = json.loads(Path("lake-manifest.json").read_bytes())
    return [Path(manifest["packagesDir"]) / pkg["name"] for pkg in manifest["packages"]]


def preserve_builds(scratch, include_dependencies):
    paths = [Path(".lake/build")]
    if include_dependencies:
        paths.append(Path(".lake/config"))
        paths.extend(pkg / ".lake/build" for pkg in package_paths())
    for path in paths:
        require(path.resolve() == ROOT / path, f"Refusing to move nonlocal path {path}")
    backup = Path(tempfile.mkdtemp(prefix="before-clean-", dir=scratch))
    for path in paths:
        if path.exists():
            dest = backup / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            path.rename(dest)
            report("Preserved", path, "in", dest.relative_to(ROOT))
        require(not path.exists(), f"Build directory still present at {path}")
    if include_dependencies:
        require(not any(Path(".lake").rglob("*.olean")), "Unexpected cached Lean object")
        report("Clean build including locked dependency imports. No existing project or package oleans.")
    else:
        report("Clean build of project and vendor, using the pinned external packages.")


def verify_search_path(search_path):
    # Every import directory must belong to this workspace or the installed toolchain.
    local = [Path(".lake/build/lib/lean")] + [p / ".lake/build/lib/lean" for p in package_paths()]
    expected = {ROOT / p for p in local}
    expected.add((Path(output("lean", "--print-prefix")) / "lib/lean").resolve())
    entries = search_path.split(os.pathsep)
    require(all(entries) and {Path(p).resolve() for p in entries} == expected,
            "Unexpected Lean import directory")
    report("Import path confined to the project, locked packages and Lean toolchain.")


def source_files():
    return (sorted(Path(".").glob("*.lean")) + sorted(Path("Bridge").rglob("*.lean")) +
            sorted(p for p in Path("Vendor").rglob("*") if p.is_file()) +
            [Path(p) for p in ("lake-manifest.json", "lakefile.toml", "lean-toolchain",
                               "check.py", "records/legacy.sha256", "records/vendor.sha256",
                               "records/port.diff", "records/vendor-blobs.txt")] +
            sorted(Path("records/upstream").glob("*.lean.txt")))


def verify_sources():
    vendor = set()
    changed = set()
    delta = []
    blobs = []
    for line in Path("records/vendor.sha256").read_text().splitlines():
        upstream, local, name = line.split(None, 2)
        path = Path(name)
        require(path.resolve() == ROOT / path and path.is_relative_to("Vendor"),
                f"Nonlocal imported file {path}")
        check_hash(path, local)
        vendor.add(path)
        original = path
        if local != upstream:
            changed.add(name)
            original = Path("records/upstream") / (path.name + ".txt")
            delta.extend(difflib.unified_diff(original.read_text().splitlines(True),
                         path.read_text().splitlines(True), fromfile="a/"+name, tofile="b/"+name))
        check_hash(original, upstream)
        data = original.read_bytes()
        content = b"blob " + str(len(data)).encode() + b"\0" + data
        blob = hashlib.sha1(content, usedforsecurity=False).hexdigest()
        src = path.relative_to("Vendor")
        if path.name == "LICENSE":
            src = Path("LICENSE.txt" if path.parent.name == "SardMoreira" else "LICENSE")
        blobs.append(f"{blob}  {name}  {src}\n")
    require("".join(delta) == Path("records/port.diff").read_text(), "Port diff mismatch")
    require("".join(blobs) == Path("records/vendor-blobs.txt").read_text(), "Git blob mismatch")
    require(vendor == {p for p in Path("Vendor").rglob("*") if p.is_file()},
            "Unlisted or absent vendor source")
    require(changed == {"Vendor/Hilbert10/Internal/ForMathlib/PrimrecInt.lean",
                        "Vendor/Hilbert10/Internal/SelectorRegsDioph.lean"},
            "Unexpected port delta")
    old = Path("records/legacy.sha256").read_text().splitlines()
    for line in old:
        sha, name = line.split(None, 1)
        check_hash(Path(name) if "/" in name else Path("records/legacy") / name, sha)
    files = source_files()
    snapshot = "".join(f"{digest(p)}  {p}\n" for p in files)
    require(snapshot == Path("records/sources.sha256").read_text(), "Source snapshot mismatch")
    for path in files:
        if path.suffix == ".lean":
            hit = FORBIDDEN.search(path.read_text())
            require(hit is None, f"Disallowed token in {path} ({hit})")
    report("Sources SHA-256", digest(Path("records/sources.sha256")))
    report(f"Original Bridge components {len(old)-3}, ported files {len(changed)}, "
           f"vendor files including licenses {len(vendor)}. Source scan passed.")


def modules():
    result = {}
    for p in [Path("Bridge.lean"), *Path("Bridge").rglob("*.lean"), *Path("Vendor").rglob("*.lean")]:
        name = p.relative_to("Vendor") if p.parts[0] == "Vendor" else p
        key = ".".join(name.with_suffix("").parts)
        require(key not in result, f"Duplicate module {key}")
        result[key] = p
    seen = set()
    todo = ["Bridge"]
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        for dep in re.findall(r"^(?:public )?import (?:all )?(\S+)", result[name].read_text(), re.M):
            if dep in result:
                todo.append(dep)
    require(seen == set(result), f"Modules outside root imports {set(result)-seen}")
    return sorted(seen)


def audit():
    targets = re.findall(r"^#print axioms (\S+)", Path("Audit.lean").read_text(), re.M)
    require(MAINS <= set(targets) and len(targets) == len(set(targets)),
            "Missing or duplicate principal audit target")
    result = output("lean", "Audit.lean")
    report(result)
    found = {}
    for name, deps in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", result):
        found[name] = {dep.strip() for dep in deps.split(",") if dep.strip()}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", result):
        found[name] = set()
    require(set(targets) == set(found), f"Missing or extra results {set(targets) ^ set(found)}")
    for name, deps in found.items():
        require(deps <= ALLOWED, f"Unexpected axioms for {name} {deps - ALLOWED}")
    return len(found)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--clean", action="store_true",
                        help="Move the project's build tree aside before compiling.")
    parser.add_argument("--clean-deps", action="store_true",
                        help="Clean the project and all local package build trees, retaining backups.")
    parser.add_argument("--rebuild-paper", action="store_true",
                        help="Also run the frozen TeX builder and compare PDF bytes in a local copy.")
    parser.add_argument("--per-module", action="store_true",
                        help="Also run leanchecker in a separate process for each submodule.")
    args = parser.parse_args()
    os.chdir(ROOT)
    scratch = ROOT / ".scratch"
    scratch.mkdir(exist_ok=True)
    os.environ["TMPDIR"] = str(scratch)
    os.environ.setdefault("LEAN_NUM_THREADS", "3")
    os.environ["LC_ALL"] = "C.UTF-8"
    os.environ.pop("LEAN_PATH", None)
    os.environ.pop("LEAN_SRC_PATH", None)
    verify_paper()
    if args.rebuild_paper:
        rebuild_paper()
    version = output("lean", "--version")
    report(version)
    require("version 4.36.0," in version and f"commit {LEAN_COMMIT}," in version,
            "Wrong Lean version or commit")
    report(output("lake", "--version"))
    verify_packages(True)
    verify_sources()
    names = modules()
    if args.clean or args.clean_deps:
        preserve_builds(scratch, args.clean_deps)
    lake = ["lake", "--no-cache"]
    cmd = lake + (["--rehash", "--reconfigure"] if args.clean_deps else []) + ["build", "Bridge"]
    report("Running", " ".join(cmd))
    subprocess.run(cmd, check=True)
    verify_packages(False)
    if args.clean_deps:
        for pkg in package_paths():
            count = len(list((pkg / ".lake/build").rglob("*.olean")))
            report(f"Lean module products built for {pkg.name}: {count}")
    os.environ["LEAN_PATH"] = output(*lake, "env", "printenv", "LEAN_PATH")
    verify_search_path(os.environ["LEAN_PATH"])
    for name in names:
        obj = Path(".lake/build/lib/lean", *name.split(".")).with_suffix(".olean")
        require(obj.is_file(), f"Missing product {obj}")
    report(f"All {len(names)} modules built and reachable from Bridge")
    count = audit()
    smoke = output("lean", "Smoke.lean")
    require("Executable checks passed (44)." in smoke and
            sum(s.startswith("OK ") for s in smoke.splitlines()) == 44,
            "Executable checks did not finish")
    report(smoke)
    subprocess.run(["lean", "--run", "Replay.lean", *names], check=True)
    checked = 0
    if args.per_module:
        for name in names:
            if name == "Bridge":
                continue  # The root is replayed above. LeanChecker expands a prefix to all descendants.
            replay = output("leanchecker", "--verbose", name)
            report(replay)
            require(f"replaying {name}" in replay.splitlines(), f"No replay for {name}")
            checked += 1
    verify_sources()
    verify_paper()
    verify_packages(False)
    report(f"OK. {count} axiom reports, {len(names)} modules, {checked} separate LeanChecker runs.")


if __name__ == "__main__":
    main()
