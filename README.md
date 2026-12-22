# The Exact Complexity of Global Controllability for Polynomial Systems

This is the machine-checkable Palomar candidate for the complete Theorem 1.3
of Haibo Lu's [v1.1.2 paper](https://doi.org/10.5281/zenodo.25468168).
[Challenge.lean](Challenge.lean) spells out the definitions and all eight
claims, and imports only Mathlib. [Solution.lean](Solution.lean) uses the
identical proof tuple and theorem content from the
[pinned public development](https://github.com/h-lu/polynomial-global-controllability/tree/b11f5209a810b111258bb57a7ea1ac5a2f891b1e/formalization).
The package retains the complete proof dependency closure. Its only changes
to proof modules are the module header, visibility, and public imports in
Bridge/Classification.lean, Bridge/Lower.lean and Bridge/DPRM.lean.

The codes in the first four claims describe rational polynomial systems with
positive state and input dimensions. The other four claims use a single fixed
positive state dimension for integer polynomial drift of total degree at most
two and one additive scalar control in the last coordinate. All controls are
finite piecewise-constant words with arbitrary real amplitudes and positive
segment durations. A steering witness is one absolutely continuous trajectory
on the whole interval satisfying the equations almost everywhere. Free arrival
allows time zero, while the prescribed-time property quantifies over every
strictly positive time. See the upstream
[paper-to-Lean correspondence](https://github.com/h-lu/polynomial-global-controllability/blob/b11f5209a810b111258bb57a7ea1ac5a2f891b1e/formalization/COVERAGE.md)
and this package's reuse and vendor license files.

Local build: `lake build Challenge Solution`.
