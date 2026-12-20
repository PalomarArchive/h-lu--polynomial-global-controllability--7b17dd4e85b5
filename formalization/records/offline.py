"""Pack the checked sources and frozen paper, or restore the nine offline dependencies."""
import argparse
import gzip
from hashlib import sha256
import io
import json
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile

import check_records as audit


ROOT = audit.ROOT
PAPER = ROOT.parent
RECORDS = ROOT / "records"
SCRATCH = ROOT / ".scratch"
PACKS = SCRATCH / "locked-deps"
PACKAGES = ROOT / ".lake/packages"
LOCK = ROOT / "lake-manifest.json"
LOCK_HASH = "1eb8acd48ea5f348711de7e2bda937933632f30d52857dc744ad561cdc842378"
TOP = "theorem-1-3-v1.1.0"


def git(path, *args, data=None):
    # No repository-local path, credentials, templates or network protocol from the caller.
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    env.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull,
               GIT_TERMINAL_PROMPT="0", GIT_ALLOW_PROTOCOL="", GIT_NO_LAZY_FETCH="1",
               TMPDIR=str(SCRATCH), LC_ALL="C")
    return subprocess.run(["git", "--no-optional-locks", "-C", str(path), *args],
                          env=env, input=data, stdout=subprocess.PIPE, check=True).stdout


def check_checkout(path, rev):
    audit.require(path.resolve() == path and (path / ".git").is_dir(),
                  f"Expected a local checkout in {path}")
    audit.require(git(path, "rev-parse", "HEAD").decode().strip() == rev, f"Wrong HEAD in {path}")
    audit.require(not git(path, "status", "--porcelain=v1", "--untracked-files=all"),
                  f"Modified dependency in {path}")


def single_commit(pkg):
    """Select exactly the pinned commit, its tree, subtrees and blobs, without parent commits."""
    path, rev = PACKAGES / pkg["name"], pkg["rev"]
    check_checkout(path, rev)
    ids = {rev.encode(), git(path, "rev-parse", rev + "^{tree}").strip()}
    for row in git(path, "ls-tree", "-r", "-t", "-z", rev).split(b"\0"):
        if not row:
            continue
        mode, kind, oid = row.split(b"\t", 1)[0].split()
        audit.require(kind in {b"tree", b"blob"}, f"Unexpected Git object {mode} {oid}")
        ids.add(oid)
    data = git(path, "pack-objects", "--stdout", "--window=0", "--threads=1",
               "--no-reuse-object", "--compression=6", data=b"\n".join(sorted(ids)) + b"\n")
    audit.require(data[:4] == b"PACK" and int.from_bytes(data[8:12], "big") == len(ids),
                  f"Incomplete pack for {path}")
    print(f"{pkg['name']}   {len(ids)} objects   {sha256(data).hexdigest()}", flush=True)
    return data


def add(archive, name, data):
    info = tarfile.TarInfo(f"{TOP}/{name}")
    info.size = len(data)
    info.mode = 0o600
    archive.addfile(info, io.BytesIO(data))


def pack(deps):
    sources = audit.verify_manifest(ROOT, RECORDS / "sources.sha256")
    records = audit.verify_manifest(ROOT, RECORDS / "artifacts.sha256")
    frozen = audit.verify_manifest(PAPER, PAPER / "SHA256SUMS")
    files = sources | records | frozen | {PAPER / "SHA256SUMS", RECORDS / "artifacts.sha256"}
    dest = SCRATCH / "verified-174"
    audit.require(dest.resolve() == dest, f"Nonlocal archive directory {dest}")
    dest.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=dest) as tmp:
        out = Path(tmp) / "offline.tar.gz"
        with out.open("xb") as raw, gzip.GzipFile("", "wb", fileobj=raw, mtime=0) as zipped:
            with tarfile.open(mode="w|", fileobj=zipped) as archive:
                omitted = {".git", ".lake", ".scratch"}
                for path in sorted(files):
                    name = path.relative_to(PAPER)
                    audit.require(path == path.resolve() and omitted.isdisjoint(name.parts),
                                  f"Unexpected source path {path}")
                    add(archive, name, path.read_bytes())
                manifest = []
                for pkg in deps:
                    name = pkg["name"] + ".pack"
                    data = single_commit(pkg)
                    add(archive, (PACKS / name).relative_to(PAPER), data)
                    manifest.append(f"{sha256(data).hexdigest()}  {name}\n")
                add(archive, (PACKS / "SHA256SUMS").relative_to(PAPER), "".join(manifest).encode())
        digest = audit.digest(out)
        final = dest / f"{TOP}-{digest[:12]}.tar.gz"
        if final.exists():
            audit.require(audit.digest(final) == digest, f"Existing archive mismatch {final}")
        else:
            os.link(out, final)
        print(f"{digest}  {final.relative_to(ROOT)}")


def restore(deps):
    audit.require(PACKS.resolve() == PACKS and PACKAGES.resolve() == PACKAGES,
                  "Nonlocal package directory")
    expected = {PACKS / (p["name"] + ".pack") for p in deps}
    audit.require(audit.verify_manifest(PACKS, PACKS / "SHA256SUMS") == expected,
                  "The packaged dependency list differs from the Lake lockfile")
    PACKAGES.mkdir(parents=True, exist_ok=True)
    for pkg in deps:
        name, rev = pkg["name"], pkg["rev"]
        dst = PACKAGES / name
        audit.require(dst.resolve() == dst, f"Nonlocal target {dst}")
        if dst.exists():
            check_checkout(dst, rev)
            print(f"Verified existing checkout {name}")
            continue
        # Work only in a fresh, private directory. Never reset or replace a checkout.
        with tempfile.TemporaryDirectory(dir=SCRATCH) as tmp:
            p = Path(tmp) / name
            p.mkdir()
            git(p, "init", "--quiet", "--template=")
            git(p, "index-pack", "--stdin", data=(PACKS / (name + ".pack")).read_bytes())
            for marker in ["shallow", "HEAD"]:
                (p / ".git" / marker).write_text(rev + "\n")
            git(p, "fsck", "--full", "--strict", "--no-reflogs")
            git(p, "config", "--local", "remote.origin.url", pkg["url"])
            git(p, "read-tree", "HEAD")
            git(p, "checkout-index", "--all")
            check_checkout(p, rev)
            audit.require(not dst.exists(), f"Refusing to overwrite {dst}")
            p.rename(dst)
            print(f"Restored {name} {rev}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["pack", "restore"])
    args = parser.parse_args()
    audit.main()
    audit.require(audit.digest(LOCK) == LOCK_HASH, "Unexpected Lake manifest")
    audit.require(SCRATCH.resolve() == SCRATCH, "Nonlocal scratch directory")
    SCRATCH.mkdir(exist_ok=True)
    deps = json.loads(LOCK.read_bytes())["packages"]
    (pack if args.action == "pack" else restore)(deps)


if __name__ == "__main__":
    main()
