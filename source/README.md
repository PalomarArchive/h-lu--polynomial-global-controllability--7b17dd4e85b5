# Building the article

The root file is [global-controllability.tex](global-controllability.tex). The six other TeX files supply Sections 2–5, Appendix A and the end matter, including the bibliography. All tables and formulas are typeset in LaTeX.

Use Python 3.10 or later with the standard library and a system installation of pdfLaTeX. The class is `amsart` with `amsmath` and `amsthm`. The other packages are `fontenc` (T1), `lmodern`, `amssymb`, `color` and `hyperref`. The fonts are Latin Modern and AMS. No bibliography processor, external graphics, shell escape or network access is needed.

Run the following from the directory **containing** `source/`.

```sh
python3 -B source/build.py
```

The script copies only the seven TeX files into a fresh subdirectory of `build/`. It uses an empty home directory, disables shell escape, fixes the reference date at 20 December 2026 00:00 UTC and repeats pdfLaTeX until the references and bookmarks stabilize. The output `build/global-controllability.pdf` is accompanied by the final `.log`, `.fls`, `.aux` and `.out` files. The script reports the number of passes and the SHA-256 digest.

On Linux x86-64 with TeX Live 2025/Debian, pdfTeX 1.40.28, LaTeX2e 2025-11-01 and `amsart` 2.20.6, the expected output is

```text
Built build/global-controllability.pdf in 3 passes.
SHA-256  90a6955562640e9952888a45155c7fd3d4cea0225445e50931a60e6f1f8e15c8
```

A different TeX installation may affect pagination or the digest. For a build without Python, run `pdflatex -no-shell-escape -halt-on-error global-controllability.tex` three times in a writable copy of this directory. That command uses the local clock unless you set the same date variables as the script.
