"""Offline consistency check for the saved clean build and its verbatim extracts.

Run with Python 3.10 or newer. The actual Lean build and kernel replays
are run separately by ../check.py.
"""
from hashlib import sha256
import json
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[1]
RECORDS = ROOT / "records"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def verify_manifest(root, manifest):
    members = set()
    for row in manifest.read_text().splitlines():
        sha, name = row.split(None, 1)
        path = root / name
        require(path.resolve().is_relative_to(root) and path.is_file(), f"Bad path {path}")
        require(path not in members, f"Duplicate path {name}")
        require(digest(path) == sha, f"Hash mismatch {name}")
        members.add(path)
    return members


def excerpts(log):
    """Only contiguous blocks of the saved output. Keep every newline."""
    statements = log.index("def GC.Target.theorem_1_3 : Prop :=")
    axioms = log.index("'GC.reach_iff_trajectory' depends on axioms:", statements)
    smoke = log.index("OK pinned negative coefficient", axioms)
    replay = log.index("Compiler auxiliary excluded by Lean.Replay:", smoke)
    separate = log.index("replaying Bridge.AC\n", replay)
    end = log.index("Sources SHA-256 ", separate)
    return {"statement.txt": log[statements:axioms], "axioms.txt": log[axioms:smoke],
            "smoke.txt": log[smoke:replay], "replay.txt": log[replay:separate],
            "modules.txt": log[separate:end]}


def verify_log(log, sources):
    require("PASS rebuilt PDF matches the frozen worktree byte for byte" in log,
            "No byte comparison in the log")
    require("No existing project or package oleans." in log, "No empty build check")
    require("Running lake --no-cache --rehash --reconfigure build Bridge" in log,
            "Missing from-source build")
    require("Build completed successfully" in log and "error:" not in log, "Build errors")
    require("Import path confined to the project, locked packages and Lean toolchain." in log,
            "Import search path check missing")
    source_id = digest(RECORDS / "sources.sha256")
    require(log.count(f"Sources SHA-256 {source_id}\n") == 2, "Expected pre- and post-build hashes")
    require(source_id in (ROOT / "README.md").read_text(), "Wrong README source hash")
    blocks = excerpts(log)
    for file, block in blocks.items():
        require((RECORDS / file).read_bytes() == block.encode(), f"Extract mismatch {file}")

    targets = re.findall(r"^#print axioms (\S+)", (ROOT / "Audit.lean").read_text(), re.M)
    results = []
    for name, deps in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", blocks["axioms.txt"]):
        require({d.strip() for d in deps.split(",")} <= ALLOWED, f"Unexpected axiom for {name}")
        results.append(name)
    results += re.findall(r"'([^']+)' does not depend on any axioms", blocks["axioms.txt"])
    require(len(targets) == len(set(targets)) and sorted(results) == sorted(targets),
            "Axiom report does not match Audit.lean")
    require("GC.theorem_1_3" in targets and "GC.Frozen.one_compiler" in targets and
            "GC.Frozen.theorem_1_3_partition" in targets, "Principal statements missing")
    tests = len(re.findall(r"^OK ", blocks["smoke.txt"], re.M))
    require(tests > 0 and f"Executable checks passed ({tests})." in blocks["smoke.txt"],
            "Incomplete execution tests")

    names = set()
    for path in sources:
        src = path.relative_to(ROOT)
        if src.suffix != ".lean":
            continue
        if src.parts[0] == "Vendor":
            src = src.relative_to("Vendor")
        elif src.parts[0] not in {"Bridge", "Bridge.lean"}:
            continue
        names.add(".".join(src.with_suffix("").parts))
    built = set(re.findall(r"\] Built (\S+) ", log))
    require(names <= built, f"Missing build entries {names - built}")
    separately = set(re.findall(r"^replaying (\S+)$", blocks["modules.txt"], re.M))
    require(separately == names - {"Bridge"}, "Module replay coverage mismatch")
    replay = blocks["replay.txt"]
    require(f"in {len(names)} modules including Bridge." in replay, "Combined replay missing")
    dep = re.search(r"Axiom dependencies of all local declarations: \[([^\]]*)\]", replay)
    require(dep and {d.strip() for d in dep[1].split(",")} == ALLOWED,
            "Unexpected axiom set in replay")
    total = re.search(r"Replaying (\d+) logical declarations", replay)
    require(total and f"Fresh replay passed, all {total[1]} entries matched." in replay,
            "Missing fresh replay comparison")
    require(log.endswith(f"OK. {len(results)} axiom reports, {len(names)} modules, "
                         f"{len(separately)} separate LeanChecker runs.\n"), "No final success record")
    print(f"PASS {len(names)} modules, {len(separately)} separate checks, {total[1]} replay entries")
    print(f"PASS {len(results)} axiom queries, {tests} execution tests, {len(blocks)} verbatim extracts")


def verify_examples():
    src = (RECORDS / "examples.lean.txt").read_text()
    log = (RECORDS / "examples.txt").read_text()
    require("error:" not in log and "warning:" not in log, "Example check did not run cleanly")
    targets = re.findall(r"^#print axioms (\S+)", src, re.M)
    results = []
    for name, deps in re.findall(r"'FrozenChecks\.([^']+)' depends on axioms:\s*\[([^\]]*)\]", log):
        require({d.strip() for d in deps.split(",")} <= ALLOWED, f"Unexpected dependency in {name}")
        results.append(name)
    results += re.findall(r"'FrozenChecks\.([^']+)' does not depend on any axioms", log)
    require(sorted(results) == sorted(targets) and len(set(targets)) == 38,
            "Example axiom queries do not match the saved input")
    require("PASS 4 frozen inputs" in log and "PASS 128 affine rows" in log,
            "Missing example summaries")
    print("PASS 38 additional axiom reports for the frozen-example identities")


def verify_statement(log):
    src = (RECORDS / "PaperCheck.lean").read_text()
    names = re.findall(r"^#print (\w+)$", src, re.M)
    targets = re.findall(r"^#print axioms (\w+)$", src, re.M)
    require(len(names) == 17 and len(set(names)) == 17 and
            all(f"PaperCheck.{name} " in log for name in names), "Incomplete statement output")
    require("error:" not in log and "warning:" not in log, "Statement check did not run cleanly")
    queries = re.findall(r"'PaperCheck\.(\w+)' depends on axioms:\s*\[([^\]]*)\]", log)
    require([name for name, _ in queries] == targets == ["validity", "last_coordinate", "theorem_1_3"],
            "Wrong statement queries")
    for name, deps in queries:
        require({d.strip() for d in deps.split(",")} <= ALLOWED, f"Unexpected axiom for {name}")


def verify_kernels(log):
    names = ["nanoda_bin", "leanchecker", "leanchecker-paranoid", "con-ron", "con-leche", "lean4lean"]
    checks = re.findall(r"^PASS (\S+) exit 0$", log, re.M)
    hashes = re.findall(r"^Tool SHA-256 (\S+) [0-9a-f]{64}$", log, re.M)
    controls = re.findall(r"^Control (\S+) accepted original, rejected ill-typed copy "
                          r"\(exit [1-9][0-9]*\)$", log, re.M)
    require(checks == controls == names and hashes == ["leanexport", *names],
            "Incomplete checkers or control runs")
    require(f"Sources SHA-256 {digest(RECORDS / 'sources.sha256')}\n" in log,
            "Wrong source version in kernel report")
    require(re.search(r"^Export SHA-256 [a-f0-9]{64}$", log, re.M) and
            "PASS all six checkers on the same export\n" in log, "Incomplete kernel report")
    counts = json.loads(next(s.removeprefix("Declaration counts ") for s in log.splitlines()
                             if s.startswith("Declaration counts ")))
    require(counts["axiom"] == 3 and sum(counts.values()) == 67201 and
            "PASS 413 targets with proof terms, 67201 declarations, "
            "axioms Classical.choice, Quot.sound, propext\n" in log, "Export summary mismatch")
    print("PASS saved reports for 6 checkers, including positive and negative controls")


def main():
    sources = verify_manifest(ROOT, RECORDS / "sources.sha256")
    artifacts = verify_manifest(ROOT, RECORDS / "artifacts.sha256")
    for path in sources | artifacts:
        if path.name.endswith((".lean", ".lean.txt")):
            forbidden = r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by|extern|run_tac)\b"
            require(not re.search(forbidden, path.read_text()), f"Unexpected token in {path}")
    paper = ROOT.parent
    sums = paper / "SHA256SUMS"
    require(digest(sums) == "ee3b49e0ea9fb7d2b9bd1fbc04db968c0946383eda26fdcfc6fd00542203c52d",
            "Frozen manifest mismatch")
    frozen = verify_manifest(paper, sums)
    require(len(frozen) == 60 and digest(paper / "output/pdf/global-controllability.pdf")
            == "b2c9f4891f267b538d0cf65ba5810a31dec57a29be96ee4f9912a7b16afc0a01",
            "Wrong frozen publication")
    print(f"PASS {len(frozen)} frozen files, {len(sources)} source files, {len(artifacts)} record files")
    log = (ROOT / "verification.txt").read_text()
    verify_log(log, sources)
    verify_examples()
    verify_statement((RECORDS / "paper-check.txt").read_text())
    print("PASS 17 statement definitions and 3 separate client axiom reports")
    cli = (RECORDS / "queries.txt").read_text()
    require(re.findall(r"^exit (\d+)$", cli, re.M) == ["0"] * 5 + ["1", "1", "2", "2", "64", "64"]
            and cli.endswith("PASS 11 command-line checks\n"), "Unexpected command-line results")
    print("PASS saved results for 11 command-line checks")
    verify_kernels((RECORDS / "kernels.txt").read_text())


if __name__ == "__main__":
    main()
