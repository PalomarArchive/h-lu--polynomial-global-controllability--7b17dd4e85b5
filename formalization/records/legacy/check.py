"""Rebuild the local target, audit named declarations and replay its modules."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parent
PDF = ROOT.parent / "output/pdf/global-controllability.pdf"
SHA256 = "90a6955562640e9952888a45155c7fd3d4cea0225445e50931a60e6f1f8e15c8"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def output(*args):
    return subprocess.check_output(args, text=True).strip()


def audit():
    expected = re.findall(r"^#print axioms (\S+)", Path("Audit.lean").read_text(), re.M)
    if not expected or len(expected) != len(set(expected)):
        raise SystemExit("Empty or duplicate audit target")
    report = output("lake", "env", "lean", "Audit.lean")
    print(report, flush=True)
    found = {}
    for name, deps in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", report):
        found[name] = {dep.strip() for dep in deps.split(",") if dep.strip()}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", report):
        found[name] = set()
    if set(expected) != set(found):
        raise SystemExit(f"Missing or extra results: {set(expected) ^ set(found)}")
    for name, deps in found.items():
        if deps - ALLOWED:
            raise SystemExit(f"Unexpected axioms for {name}: {deps - ALLOWED}")
    return len(found)


def main():
    os.chdir(ROOT)
    scratch = ROOT / ".scratch"
    scratch.mkdir(exist_ok=True)
    os.environ["TMPDIR"] = str(scratch)
    os.environ.setdefault("LEAN_NUM_THREADS", "4")
    if hashlib.sha256(PDF.read_bytes()).hexdigest() != SHA256:
        raise SystemExit("Frozen PDF mismatch")
    print("PDF SHA-256", SHA256, flush=True)
    modules = sorted(Path("Bridge").rglob("*.lean"))
    for path in [Path("Bridge.lean"), *modules, Path("Audit.lean"), Path("Replay.lean")]:
        if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b",
                     path.read_text()):
            raise SystemExit(f"Forbidden token in {path}")
    print(output("lean", "--version"), flush=True)
    lock = Path("lake-manifest.json").read_bytes()
    subprocess.run(["lake", "build"], check=True)
    if Path("lake-manifest.json").read_bytes() != lock:
        raise SystemExit("Dependency lock changed")
    manifest = json.loads(lock)
    for pkg in manifest["packages"]:
        path = Path(manifest["packagesDir"]) / pkg["name"]
        rev = output("git", "--no-optional-locks", "-C", str(path), "rev-parse", "HEAD")
        if rev != pkg["rev"]:
            raise SystemExit(f"Revision mismatch in {path}")
        print(pkg["name"], rev, flush=True)
    count = audit()
    os.environ["LEAN_PATH"] = output("lake", "env", "printenv", "LEAN_PATH")
    names = [".".join(path.with_suffix("").parts) for path in modules]
    # Replay all local declarations over only the external dependencies.
    subprocess.run(["lean", "--run", "Replay.lean", "Bridge", *names], check=True)
    # Also check each module independently over its actual imports.
    for module in names:
        replay = output("leanchecker", "--verbose", module)
        print(replay, flush=True)
        if f"replaying {module}" not in replay.splitlines():
            raise SystemExit(f"Missing kernel replay for {module}")
    print(f"OK. Audited {count} declarations and replayed {len(modules)} modules.")


if __name__ == "__main__":
    main()
