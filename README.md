# Global Controllability of Polynomial Systems in the Arithmetical Hierarchy

Haibo Lu · Shanghai Institute of Technology · December 20, 2026

[26-page preprint](output/pdf/global-controllability.pdf) · [LaTeX source](source/global-controllability.tex) · [Reproduction guide](reproduce/README.md)

[Zenodo v1.1.0 (DOI)](https://doi.org/10.5281/zenodo.25454345) · [GitHub release and downloads](https://github.com/h-lu/polynomial-global-controllability/releases/tag/v1.1.0)

## What is being decided?

Given a finite description of a rational-coefficient polynomial control system on Euclidean space, can a finite piecewise-constant control take **every initial state exactly to every target state**? A control can have arbitrary amplitude, and its pieces may have arbitrary positive real durations. The ordinary question leaves the arrival time free; the paper also asks about exact arrival at every prescribed positive time.

[Liu and Shevchenko](https://arxiv.org/abs/2610.26832) established undecidability and the failure of one-sided recognition for controllability. The question here is more precise: which level of the arithmetical hierarchy captures the decision problem?

## Main result

**Theorem 1.3:** Global controllability is **Π⁰₂-complete**, and its failure is **Σ⁰₂-complete**, under computable many-one reductions. In particular, deciding global controllability is equivalent, in this sense, to deciding whether a program halts on **every** natural-number input. The same classification holds for exact steering at every prescribed positive time.

The result already holds in a fixed dimension for integer polynomial drift of degree at most two, with one additive scalar input of fixed direction. The drift need not be homogeneous.

## Proof idea

- **Upper bound:** For a compact box of pairs of states, a finite witness certifies that all pairs can be joined exactly. The certificates use endpoint-map rank, local neighborhoods, and explicit checks that trajectories exist throughout the proposed transfers. Global controllability is equivalent to having a verifiable certificate for every box in an exhaustion of the state space.
- **Matching lower bound:** The construction translates unboundedness of one coordinate among integer solutions of a family of quadratic equations into controllability. A direct five-segment steering construction first gives the intuition for the multi-input proof; the count is not asserted for the single-input system. The paper then treats fixed dimension and degree and constructs the single-input system. The single-input proof separately explains how approximate tracking and local reachability yield exact endpoints.

## Reproduction and verification

The current 26-page preprint clarifies the two endpoint-map rank conditions, defines the relative tracking error, and specifies where the five-segment bound applies. The main theorem is unchanged. The [23-page preprint](https://doi.org/10.5281/zenodo.25447879) remains available. See the [version and reproduction notes](RELEASE-NOTES.md). The supplementary Lean files check selected algebraic facts; they are **not** a formalization of the main theorem.

With Python 3.10+ and [the listed TeX dependencies](source/README.md):

```sh
python3 -B verify.py
python3 -B source/build.py
python3 -B verify.py --built
python3 -B reproduce/run.py --python-only
```

The PDF comparison is byte-for-byte with the recorded TeX setup. Installing Lean 4.33.0 additionally enables the full supplement via `python3 -B reproduce/run.py`: see [Lean scope](reproduce/lean/SCOPE.md) and the [expected transcript](reproduce/EXPECTED.txt).
