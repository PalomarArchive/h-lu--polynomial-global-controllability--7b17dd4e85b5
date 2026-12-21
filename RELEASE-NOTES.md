# The Exact Complexity of Global Controllability for Polynomial Systems

Haibo Lu  
Shanghai Institute of Technology  
20 December 2026

## v1.1.2

The [26-page paper](output/pdf/global-controllability.pdf) has a new title, *The Exact Complexity of Global Controllability for Polynomial Systems*. Only the title, running head and PDF title metadata have changed. The abstract, main text, appendix, bibliography and pagination are unchanged, as are the computational supplement and Lean proofs.

The DOI for v1.1.2 is not yet known. All previous versions, Git tags and DOIs remain valid.

## v1.1.1

The [26-page v1.1.1 paper](https://github.com/h-lu/polynomial-global-controllability/blob/v1.1.1/output/pdf/global-controllability.pdf) retains the title *Global controllability of polynomial systems in the arithmetical hierarchy* and its [DOI 10.5281/zenodo.25466082](https://doi.org/10.5281/zenodo.25466082).

Only two statements on page 25 changed from v1.1.0. Reproducibility distinguishes the original algebraic checks from the separate Lean 4 proof of all eight claims of Theorem 1.3. The AI disclosure now includes Codex's role in that formalization.

## v1.1.0

The following notes and checksums refer to the [frozen v1.1.0 release](https://doi.org/10.5281/zenodo.25454345) used for the Lean audit.

[Article](https://github.com/h-lu/polynomial-global-controllability/blob/v1.1.0/output/pdf/global-controllability.pdf) · [LaTeX source](https://github.com/h-lu/polynomial-global-controllability/blob/v1.1.0/source/global-controllability.tex) · [Build instructions](https://github.com/h-lu/polynomial-global-controllability/blob/v1.1.0/source/README.md) · [Computational supplement](reproduce/README.md) · [Lean scope](reproduce/lean/SCOPE.md)

Theorem 1.3 classifies global controllability and its failure as respectively \(\Pi^0_2\)-complete and \(\Sigma^0_2\)-complete under computable many-one reductions. This holds both for free arrival time and for exact arrival at every positive time. One fixed state dimension, integer drift of degree at most two and one fixed additive input direction suffice. Theorem 1.4 gives a separate five-segment proof of nonrecognizability. Its segment count applies to that construction. Appendix A proves the single-input assertion without a bound on the number of segments.

### Rebuild and replay offline

Extract the full reproduction ZIP in a writable directory and enter `global-controllability-reproduction/`. All paths below start at that level. Install the dependencies in advance.

* Python 3.10 or later with the standard library runs the main programs.
* System pdfLaTeX with the packages in [source/README.md](https://github.com/h-lu/polynomial-global-controllability/blob/v1.1.0/source/README.md) builds the article.

```sh
python3 -B verify.py
python3 -B source/build.py
python3 -B verify.py --built
python3 -B reproduce/run.py --python-only
python3 -B checks/finite.py
```

The manifest covers 60 files. The reference installation produces a 26-page PDF in three passes with SHA-256 `b2c9f4891f267b538d0cf65ba5810a31dec57a29be96ee4f9912a7b16afc0a01`. The comparison reports `PASS byte-identical to the enclosed reference PDF`. The Python replay prints the first part of [EXPECTED.txt](reproduce/EXPECTED.txt) through `PASS Python`, including a deliberate rejection of an inadequate certificate. Its exit status should be zero. The last command adds a rational enclosure calculation and three clock tests. Its final line is `PASS finite checks`.

The archived [Lean material](reproduce/lean/SCOPE.md) and its expected output are unchanged. No Lean checks were run in finalizing this version. The [supplement guide](reproduce/README.md) also documents the separate Lean 4.33.0 replay and the combined transcript check.

A further optional check uses SymPy 1.14.0 with mpmath 1.3.0.

```sh
python3 -B checks/pullback.py
```

See [additional inputs and expected output](checks/README.md) for the 58-state example.

### What the computations cover

The [data guide](reproduce/README.md) specifies the integer polynomials, term encoding, exact coefficient files, verifier input format and positive and negative examples. The programs regenerate the sample systems, check selected polynomial identities, and exercise the rational tests of Section 4. The 55- and 58-state examples illustrate the signed construction. The [older nonnegative construction](reproduce/LEGACY.md) is retained for regression testing. No example dimension is claimed as the universal dimension of Theorem 1.3.

The two Lean files contain 35 and 8 theorem declarations, including conditional algebraic results and earlier lemmas. They do not formalize the full proofs. The trajectory arguments, exact attainment from joint closure, the certificate theorem, Diophantine representation and complexity reductions remain mathematical arguments in the article. A finite certificate proves a statement on its specified box. Acceptance on one box does not establish global controllability.

The [earlier manuscript](https://github.com/h-lu/polynomial-global-controllability/tree/b3770b2bb21a6429c335de3c776b41bae20221aa) is a separate 23-page version. This package is self-contained. The separate source-only archive supports the first three commands, with the last of those checking the recorded digest without an enclosed PDF.
