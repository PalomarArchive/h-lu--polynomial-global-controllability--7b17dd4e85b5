# Additional finite checks

These two optional programs complement the full replay in [reproduce](../reproduce/README.md). Both run from the directory **containing** `checks/`. They write intermediate inputs only in temporary directories. Neither program proves a universal statement about controllability.

## Compact boxes and prescribed time

Use Python 3.10 or later and the standard library.

```sh
python3 -B checks/finite.py
```

The first part recomputes Example 4.1 using rational intervals without importing the package verifier. The data are two initial intervals, one target interval, 16 parameter intervals, 36 Euler steps and outward rounding to a multiple of 2⁻¹⁶. The script computes the coarse bounds from the article as well as a direct enclosure for every cell. In the second part it runs the supplied verifier on the [integrator](../reproduce/code/certificates/integrator.json) and the [timed certificate](../reproduce/code/certificates/timed.json) at radius 1. The required clock values are exactly 0 initially and 1 at arrival. Moving either value to the lower face of its interval destroys coverage by interiors. Each rejection concerns one proposed witness.

```text
Example 4.1  e_N=5/6  coarse bounds 180909/16384 and 337927/49152
2 x 16 cells, 36 steps  vertex 721679/65536  endpoint + e_N 1345837/196608
clock j=1, interior  ACCEPT all ordered pairs in [-1,1]^1 admit exact steering at every time in [1,1]
clock j=1, final boundary  REJECT interiors do not cover the requested box
clock j=1, initial boundary  REJECT interiors do not cover the requested box
PASS finite checks
```

## Quadratic realization with 23 intermediate inputs

This check additionally uses SymPy 1.14.0 and its dependency mpmath 1.3.0, tested with Python 3.14.4. No other command in either archive requires SymPy.

```sh
python3 -B checks/pullback.py
```

[The input](mixed.json) consists of \(2k_1k_2-3k_2+1=0\) and \(-k_1-k_2^2=0\). The generator emits the final integer system. The checker parses its monomials into SymPy expressions, recovers the time factor, checks the 12 planes and the projection onto 23 inputs, and differentiates the restored height \(H\) along the normalized field. It also checks the original spatial equations, the integrators, the first auxiliary block and the designated input in each equation of the second auxiliary block. The effects of the second block on \(H\) are checked together. This does not assert uniqueness of the polynomial splitting. The dimensions here depend on this particular input.

```text
SymPy 1.14.0  n=33  m=23  p=12  states=58  terms=192
K=600  L_*=25  time factor=72747675
PASS integer drift, input direction, integrators, rotations and height pullback
```
