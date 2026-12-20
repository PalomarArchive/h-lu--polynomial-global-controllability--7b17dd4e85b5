#!/usr/bin/env python3
"""Build the article using only the sibling .tex files and system TeX."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

SOURCE = Path(__file__).resolve().parent
NAME = "global-controllability"
TEX_FILES = [NAME, "direct", "classification", "certificates", "controls",
             "one-input", "endmatter"]


def main():
    latex = shutil.which("pdflatex")
    if not latex:
        raise SystemExit("pdflatex is required. See source/README.md")
    dest = SOURCE.parent / "build"
    dest.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="tex-", dir=dest) as sub:
        work = Path(sub)
        for name in TEX_FILES:
            shutil.copyfile(SOURCE / (name + ".tex"), work / (name + ".tex"))
        home = work / "home"
        home.mkdir()
        env = {k: v for k, v in os.environ.items()
               if not k.startswith(("TEX", "BIB", "LATEX", "MFINPUTS", "TFMFONTS"))}
        env.update(HOME=str(home), TMPDIR=str(work), TEXMFHOME=str(home / "texmf"),
                   SOURCE_DATE_EPOCH="1797724800", FORCE_SOURCE_DATE="1",
                   TZ="UTC", LC_ALL="C")
        command = [latex, "-no-shell-escape", "-recorder", "-interaction=nonstopmode",
                   "-file-line-error", "-halt-on-error", NAME + ".tex"]
        previous = None
        for count in range(1, 6):
            run = subprocess.run(command, cwd=work, env=env, stdin=subprocess.DEVNULL,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if run.returncode:
                sys.stderr.write(run.stdout.decode("utf-8", "replace"))
                raise SystemExit(run.returncode)
            state = [(work / (NAME + ext)).read_bytes() for ext in (".aux", ".out")]
            if previous == state and count >= 3:
                break
            previous = state
        else:
            raise SystemExit("References did not stabilize after five passes.")
        for ext in (".pdf", ".log", ".aux", ".out", ".fls"):
            shutil.copyfile(work / (NAME + ext), dest / (NAME + ext))
        log = (dest / (NAME + ".log")).read_text(encoding="utf-8", errors="replace")
        issues = [line for line in log.splitlines()
                  if re.search(r"Warning:|Overfull |Underfull |Missing character:|"
                               r"undefined references|undefined citations|^! ", line)]
        if issues:
            print("\n".join(issues))
        if any("Underfull " not in msg for msg in issues):
            raise SystemExit("Inspect the final build log for warnings.")
        pdf = dest / (NAME + ".pdf")
        print(f"Built build/{pdf.name} in {count} passes.")
        print(f"SHA-256  {hashlib.sha256(pdf.read_bytes()).hexdigest()}")


if __name__ == "__main__":
    main()
