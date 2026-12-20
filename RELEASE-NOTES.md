# Global controllability of polynomial systems in the arithmetical hierarchy

**Haibo Lu**  
Shanghai Institute of Technology  
20 December 2026

[Article](output/pdf/global-controllability.pdf) · [Main LaTeX file](source/global-controllability.tex) · [Build instructions](source/README.md) · [Computational supplement](reproduce/README.md)

Theorem 1.3 identifies the complexity of exact global steering and its failure. Theorem 1.4 gives a direct proof that no algorithm recognizes all and only the failures. Its five control segments introduce the construction used in Section 3 for the lower bound. Section 4 proves the upper bound by finite certificates. Section 5 treats control classes and Appendix A gives the fixed-dimensional system with one input.

## Build the article

Extract the ZIP to a writable directory. From the folder containing this file, use Python 3.10 or newer and a local installation of pdfLaTeX with the [listed packages](source/README.md).

```sh
python3 -B verify.py
python3 -B source/build.py
python3 -B verify.py --built
```

The first command verifies the packaged files against `SHA256SUMS`. The second writes `build/global-controllability.pdf` from the seven TeX sources. The last command compares the result byte for byte with the reference PDF. The recorded TeX installation produces a 23-page article in three passes. Other TeX or font versions can change the PDF digest.

## Optional computational checks

The article builds without Lean or any files from `reproduce/`. To run the full supplement, use Python and Lean **4.33.0** with the standard library. Put the matching `lean` on the search path or set `LEAN` to its absolute path. The checks run offline.

```sh
python3 -B reproduce/run.py
```

The full run prints [the expected transcript](reproduce/EXPECTED.txt) and ends with `PASS complete transcript matches EXPECTED.txt`. One intentionally inadequate cover must be rejected. To run only the rational computations and certificate tests, use `python3 -B reproduce/run.py --python-only` and expect `PASS Python`.

The [Lean files](reproduce/lean/SCOPE.md) check 43 selected algebraic statements under explicit hypotheses. Trajectory arguments and the computability classification are proved in the paper. The [supplement guide](reproduce/README.md) describes individual inputs, outputs and the scope of each check.
