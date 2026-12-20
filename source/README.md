# Building the article

**Haibo Lu, Global controllability of polynomial systems in the arithmetical hierarchy**  
Shanghai Institute of Technology, 20 December 2026. Local final manuscript.

The main file is [global-controllability.tex](global-controllability.tex). Six companion files supply Sections 2–5, Appendix A and the end matter, including the bibliography. Keep all seven files together. There are no external figures or BibTeX runs.

## Requirements and commands

Use a writable extraction with Python 3.10 or later (standard library) and a system installation of pdfLaTeX. The document uses the 11 pt `amsart` class, AMS math and theorem support, `fontenc` with T1 encoding, `lmodern`, `amssymb`, `hyperref` with URL support, and the Latin Modern and AMS fonts. No shell escape, network access, user TeX tree or additional paper files are needed.

Run from the directory **containing** `source/`, in either archive.

```sh
python3 -B verify.py
python3 -B source/build.py
python3 -B verify.py --built
```

The first command checks the archive manifest. The second copies only the seven TeX files to a fresh directory under `build/`, uses an empty home directory, disables shell escape and repeats pdfLaTeX until references and bookmarks stabilize. It writes `build/global-controllability.pdf` and the final `.log`, `.fls`, `.aux` and `.out`. The last command checks the PDF against [the reference digest](PDF.sha256). In the full archive it also compares the reference and rebuilt PDFs byte for byte.

## Expected result

On Linux x86-64 with TeX Live 2025/Debian, pdfTeX 1.40.28, LaTeX2e 2025-11-01 and `amsart` 2.20.6 the build gives 26 pages on Letter paper and reports

```text
Built build/global-controllability.pdf in 3 passes.
SHA-256  b2c9f4891f267b538d0cf65ba5810a31dec57a29be96ee4f9912a7b16afc0a01
```

Other TeX versions can change line breaks or the digest. A good compilation on a different installation does not guarantee byte identity. This page count is for `amsart`.

For a direct TeX build without Python, copy the seven `.tex` files to an empty directory, enter it, and run the following in a POSIX shell.

```sh
mkdir home
export HOME="$PWD/home" TMPDIR="$PWD" TEXMFHOME="$PWD/home/texmf"
export TZ=UTC LC_ALL=C SOURCE_DATE_EPOCH=1797724800 FORCE_SOURCE_DATE=1
for pass in 1 2 3
do
  pdflatex -no-shell-escape -recorder -halt-on-error -file-line-error \
    -interaction=nonstopmode global-controllability.tex > "pass-$pass.log" || exit 1
done
sha256sum global-controllability.pdf
```

The date variables fix 20 December 2026 at 00:00 UTC. The final digest should match the line above on the reference installation. The source-only archive contains the article and build checks. The separate reproduction archive also includes the reference PDF and the computational supplement.
