#!/usr/bin/env python3
"""Check the packaged files and optionally compare the rebuilt PDF."""
import argparse
import hashlib
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--built", action="store_true",
                        help="check the rebuilt PDF against its recorded digest and any enclosed reference")
    args = parser.parse_args()
    seen = set()
    for line in (ROOT/"SHA256SUMS").read_text(encoding="utf-8").splitlines():
        parsed = re.fullmatch(r"([a-f0-9]{64})  (.+)", line)
        if not parsed:
            raise SystemExit("invalid checksum line")
        sha, relative = parsed.groups()
        path = (ROOT / relative).resolve()
        if not path.is_relative_to(ROOT) or path in seen:
            raise SystemExit(f"duplicate or nonlocal member {relative}")
        if not path.is_file() or digest(path) != sha:
            raise SystemExit(f"missing or changed: {relative}")
        seen.add(path)
    if not seen:
        raise SystemExit("empty checksum list")
    print(f"PASS SHA-256 for {len(seen)} files")
    if args.built:
        src = ROOT/"output"/"pdf"/"global-controllability.pdf"
        dst = ROOT/"build"/src.name
        record = ROOT/"source"/"PDF.sha256"
        if record not in seen or not dst.is_file():
            raise SystemExit("check the archive and run python3 -B source/build.py first")
        if record.read_text(encoding="ascii").strip() != f"{digest(dst)}  build/{dst.name}":
            raise SystemExit("PDF digest differs. Compare the TeX versions and final logs.")
        print(f"PASS rebuilt PDF SHA-256 {digest(dst)}")
        if src in seen:
            if src.read_bytes() != dst.read_bytes():
                raise SystemExit("rebuilt and reference PDFs differ")
            print("PASS byte-identical to the enclosed reference PDF")


if __name__ == "__main__":
    main()
