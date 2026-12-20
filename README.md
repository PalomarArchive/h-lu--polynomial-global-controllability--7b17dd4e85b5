# Global Controllability of Polynomial Systems in the Arithmetical Hierarchy

Haibo Lu · Shanghai Institute of Technology · December 20, 2026

[![Lean](https://github.com/h-lu/polynomial-global-controllability/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/polynomial-global-controllability/actions/workflows/lean.yml)

[26-page preprint](output/pdf/global-controllability.pdf) · [LaTeX source](source/global-controllability.tex) · [Reproduction guide](reproduce/README.md)

[Zenodo v1.1.0 (DOI)](https://doi.org/10.5281/zenodo.25454345) · [GitHub release and downloads](https://github.com/h-lu/polynomial-global-controllability/releases/tag/v1.1.0)

## What is being decided?

Given a finite description of a rational-coefficient polynomial control system on Euclidean space, can a finite piecewise-constant control take **every initial state exactly to every target state**? A control can have arbitrary amplitude, and its pieces may have arbitrary positive real durations. The ordinary question leaves the arrival time free; the paper also asks about exact arrival at every prescribed positive time.

[Liu and Shevchenko](https://arxiv.org/abs/2610.26832) established undecidability and the failure of one-sided recognition for controllability. The question here is more precise: which level of the arithmetical hierarchy captures the decision problem?

## Main result

**Theorem 1.3:** Global controllability is **Π⁰₂-complete**, and its failure is **Σ⁰₂-complete**, under computable many-one reductions. In particular, deciding global controllability is equivalent, in this sense, to deciding whether a program halts on **every** natural-number input. The same classification holds for exact steering at every prescribed positive time.

The result already holds in one fixed positive dimension for integer polynomial drift of degree at most two, with a single scalar input added to the last coordinate. The drift need not be homogeneous.

## Lean proof of Theorem 1.3

[`GC.theorem_1_3`](formalization/Bridge.lean#L14) formally proves **all eight claims** of [Theorem 1.3 on page 2](output/pdf/global-controllability.pdf#page=2) of the 26-page [v1.1.0 preprint](https://doi.org/10.5281/zenodo.25454345). Each cell in the last two columns links to its Lean proof.

| System | Arrival time | Controllability | Failure |
|---|---|---|---|
| General rational polynomial | Free | [Π⁰₂-complete](formalization/Bridge/Classification.lean#L119) | [Σ⁰₂-complete](formalization/Bridge/Classification.lean#L121) |
| General rational polynomial | Every prescribed positive time | [Π⁰₂-complete](formalization/Bridge/Classification.lean#L123) | [Σ⁰₂-complete](formalization/Bridge/Classification.lean#L125) |
| Fixed dimension, quadratic drift, scalar input | Free | [Π⁰₂-complete](formalization/Bridge/Classification.lean#L127) | [Σ⁰₂-complete](formalization/Bridge/Classification.lean#L130) |
| Fixed dimension, quadratic drift, scalar input | Every prescribed positive time | [Π⁰₂-complete](formalization/Bridge/Classification.lean#L133) | [Σ⁰₂-complete](formalization/Bridge/Classification.lean#L136) |

Both columns require a **valid encoding**. Failure means that the stated controllability property is false. Invalid codes belong to neither set. The same dimension works for all four scalar-input claims. The [Lean sources](formalization/) and [coverage matrix](formalization/COVERAGE.md) trace Theorem 1.3 and its prerequisites to individual declarations. Other results such as Theorem 1.4 lie outside this scope.

### Verification

**Local verification.** The [recorded checks](formalization/records/README.md) cover a clean build from source and PDF reproduction, an independent statement of the theorem, the supplement examples, command-line tests, exported proofs and the consistency of the saved records. [Six proof checkers](formalization/records/kernels.txt) each accepted the same export of 413 named theorems and their dependencies.

**GitHub Actions.** The [Lean workflow](.github/workflows/lean.yml) checks the PDF and source hashes, builds `Bridge` with the [pinned Lean toolchain](formalization/lean-toolchain) and Mathlib cache, and verifies the nine locked dependencies. It checks the actual output of [372 axiom queries](formalization/Audit.lean) against the allowed set (`propext`, `Classical.choice`, `Quot.sound`), runs [44 regression tests](formalization/Smoke.lean) and [replays the proofs](formalization/Replay.lean) jointly and from an empty Lean environment. The six-checker export, per-module replay and TeX rebuild are local checks.

For a full local rerun, copy `formalization/` from `main` into a fresh unpacking of [v1.1.0](https://github.com/h-lu/polynomial-global-controllability/releases/tag/v1.1.0), then follow the [setup and verification instructions](formalization/README.md#本地复跑). The [full audit](formalization/check.py) requires the original 60-file manifest, which includes the release README. The README on `main` has changed, so CI checks the frozen PDF directly.

## Proof idea

- **Upper bound:** For a compact box of pairs of states, a finite witness certifies that all pairs can be joined exactly. The certificates use endpoint-map rank, local neighborhoods, and explicit checks that trajectories exist throughout the proposed transfers. Global controllability is equivalent to having a verifiable certificate for every box in an exhaustion of the state space.
- **Matching lower bound:** The construction translates unboundedness of one coordinate among integer solutions of a family of quadratic equations into controllability. A direct five-segment steering construction first gives the intuition for the multi-input proof; the count is not asserted for the single-input system. The paper then treats fixed dimension and degree and constructs the single-input system. The single-input proof separately explains how approximate tracking and local reachability yield exact endpoints.

## Reproducing the paper and the original supplement

The current 26-page preprint clarifies the two endpoint-map rank conditions, defines the relative tracking error, and specifies where the five-segment bound applies. The main theorem is unchanged. The [23-page preprint](https://doi.org/10.5281/zenodo.25447879) remains available. See the [version and reproduction notes](RELEASE-NOTES.md).

Run these commands in the **original v1.1.0 release directory** with Python 3.10+ and [the listed TeX dependencies](source/README.md).

```sh
python3 -B verify.py
python3 -B source/build.py
python3 -B verify.py --built
python3 -B reproduce/run.py --python-only
```

The PDF comparison is byte-for-byte with the recorded TeX setup. The [original Lean supplement](reproduce/lean/SCOPE.md) checks selected algebraic facts only. It is separate from the proof of Theorem 1.3. With Lean 4.33.0 installed, `python3 -B reproduce/run.py` runs the full original supplement and produces the [expected transcript](reproduce/EXPECTED.txt).
