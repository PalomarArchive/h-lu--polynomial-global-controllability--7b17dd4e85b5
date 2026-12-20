# Replaying the algebra, finite certificates and Lean checks

This directory is self-contained. Use a writable extraction. All commands on this page start **inside `reproduce/`**. The examples use the Python standard library, exact rational arithmetic, and Lean's standard library. They require no network, external datasets, Mathlib, Lake build, computer algebra package or earlier manuscript.

## Complete run

Use Python 3.10 or newer and a locally installed **Lean 4.33.0**. The complete suite was tested on Linux x86-64 with Python 3.12.5 and 3.14.4 and Lean 4.33.0 (release commit `d8b18978322de05a8f3dba51ef03cf5461676c17`). A compatible `lean` must be on the search path. If several versions are installed, set the environment variable `LEAN` to the absolute path of the desired binary. With an existing matching elan installation a POSIX shell can use `export LEAN="$(elan which lean)"` after checking `lean --version`.

```sh
python3 -B run.py
```

Expect exit 0, the lines in [EXPECTED.txt](EXPECTED.txt), then `PASS complete transcript matches EXPECTED.txt`. The runner regenerates the coefficient files in temporary directories and checks them against the packaged bytes. The original files are never rewritten. It also runs the verifier on a deliberately inadequate cover and checks its exit code and reason. There is no attempt to decide arbitrary input equations or global controllability.

For separate runs use `python3 -B run.py --python-only` or `python3 -B run.py --lean-only`. Each prints the corresponding part of the transcript and ends with `PASS Python` or `PASS Lean`. Only the complete run compares the entire transcript. A Lean version mismatch, an unexpected diagnostic or an extra axiom causes the Lean stage to fail.

## Data conventions

* The single-polynomial format has an integer variable count `d` and an array `polynomial`. A term `[a,i1,...,ir]` means \(a\prod_{s=1}^r k_{i_s}\). Coefficients are integers. Variable indices start at 1, repetitions give powers, `[a]` is constant and `[]` as the full array is the zero polynomial. For a constant input `d` can be zero. Products of degree greater than two are flattened in input order. Repeated pairs may reuse a product variable.
* The alternative format has `d >= 1` and a nonempty `equations` array of polynomial arrays of degree at most two. Each is set equal to zero. In this format the first coordinate is already specified. Mixed coefficients are accumulated after ordering the indices. The zeroth index is used internally for homogenization.
* The output lists `states` and `inputs` in their coordinate order. Each `rhs` entry is the array of nonzero terms for the derivative of the named state. A term `[a,b,"x","y",...]` is the rational coefficient \(a/b\) times the product of the named variables, with \(b>0\). The empty product is 1. Scalar coordinates of a planar variable are consecutive, starting at 0. All seven-state and signed-construction examples use **signed integer** witnesses. The older nonnegative construction is isolated below.
* In the commands producing a file, `--output` opens a new file exclusively. Pick a fresh path if repeating an individual command. Omitting that option prints the dimensions and summary without saving a file.

## Section 2. The direct construction

```sh
python3 -B code/check_short.py
python3 -B code/short.py code/integer-examples/integer-root.json --output seven.json
python3 -B code/short.py code/integer-examples/half-root.json
```

[Integer root](code/integer-examples/integer-root.json) is \(t-2\). [Half root](code/integer-examples/half-root.json) is \(2t-1\). Both have 7 states, 6 controls, \(K=300\) and 33 nonzero monomials. Compare [integer-root.json](output/short/integer-root.json) and [half-root.json](output/short/half-root.json). In the first system an integer root gives five segments. In the second the derivative of the height is at most \(-1/4\). The difference of the last equations is \(3x_0^2(x_1^2-x_0^2)\).

The eight checks include those two inputs, constants, a negative root, cancellation and large or repeated products. They verify elimination of the introduced products, the scale, the planar derivatives and the formal height identity. With \(U\) temporarily independent and \(\dot U_i=u_i J U_i\), twice the difference between the computed derivative and the formula in the article is exactly \(M(\|U\|^2-D)\). The unit norm condition removes this remainder.

## Section 3 and Appendix A. The signed construction

```sh
python3 -B code/check_current.py
python3 -B code/current.py code/examples/unbounded.json --stage base
python3 -B code/current.py code/examples/unbounded.json --stage affine
python3 -B code/current.py code/examples/unbounded.json --stage scalar
python3 -B code/current.py code/examples/unbounded.json --stage integer --output signed.json
python3 -B code/current.py code/h10-examples/root.json
```

The projection question is whether \(|k_1|\) is unbounded over integer solutions. For the single-polynomial input the program first reserves a free coordinate \(k_1\). Its projection is then either empty or all of \(\mathbb Z\). This extra coordinate is absent from `short.py`. With `equations` the program applies the projection construction directly.

| Input | Equation with two signed variables, after reserving a coordinate if necessary | Projection | Final coefficients |
|---|---|---|---|
| [bounded](code/examples/bounded.json) | \(k_1=3\) | singleton, infinitely many tuples | [bounded.json](output/current/bounded.json) |
| [empty](code/examples/empty.json) | \(k_1^2+k_2^2+1=0\) | empty | [empty.json](output/current/empty.json) |
| [unbounded](code/examples/unbounded.json) | \(k_1=k_2^2\) | unbounded above | [unbounded.json](output/current/unbounded.json) |
| [negative-projection](code/negative-projection.json) | \(k_1=-k_2^2\) | unbounded below only | [negative-projection.json](output/current/negative-projection.json) |
| [root](code/h10-examples/root.json) | \(k_2^2-1=0\) | all integers | [root.json](output/current/root.json) |
| [no-root](code/h10-examples/no-root.json) | \(k_2^2+1=0\) | empty | [no-root.json](output/current/no-root.json) |

For [unbounded](code/examples/unbounded.json) the four generated files have the following sizes.

| Stage | States | Inputs | Total degree | Nonzero monomials |
|---|---:|---:|---:|---:|
| [base](output/current/unbounded-base.json) | 10 | 13 | 4 | 74 |
| [affine](output/current/unbounded-affine.json) | 32 | 22 | 2 | 117 |
| [scalar](output/current/unbounded-scalar.json) | 55 | 1 | 2 | 172 |
| [integer](output/current/unbounded.json), default | 55 | 1 | 2 | 172 |

Here \(K=200\). The state `H` is \(h\) in Section 3. The affine stage uses `h2` and the auxiliary states `rho_` and `zeta_`. The first eligible variable in a lexicographically sorted cubic monomial is used for the linear factor, with all slots reserved. The scalar stage adds `plane_` and `alpha`. The integer stage places `height` first, representing \(2+h_2/L_*\), and leaves `alpha` last with `alpha' = input`. The drift is multiplied by the least common multiple of its rational denominators after this coordinate change.

The checker recomputes the unsplit loss from raw terms, substitutes \(Y=bx\), checks the formal remainder \(b^2(\|U\|^2-D)\) in **twice** the height formula, verifies the fourth segment, and differentiates both changes of height. It checks the scalar substitution coefficient by coefficient, the rotation and bracket identities, and the pullback of the normalized drift. It shares the sparse polynomial arithmetic with the generator. There are six files of input data and eight additional cases embedded in `check_current.py`. Nine outputs are compared byte for byte. The numbers 7 and 55 are example dimensions. No explicit universal polynomial for machine computations is supplied or needed for the fixed-dimension existence statement.

## Section 4. Certificate verifier

```sh
python3 -B code/check_certificates.py
python3 -B code/certificate.py code/certificates/cubic.json 1 code/certificates/unit.json
python3 -B code/certificate.py code/certificates/escape.json 1 code/certificates/overlap.json
python3 -B code/certificate.py code/certificates/integrator.json 2 code/certificates/timed.json --prescribed
```

The first command reports 26 tests. The other commands print `ACCEPT` and exit 0. They certify, in order, all transfers on \([-1,1]\) for \(\dot x=8u+u^3\), all transfers on the same interval for the finite-escape example \(\dot x=x^2/4096+8u+u^3\), and all transfers on \([-2,2]\) for \(\dot x=u\) at each time in \([1/2,2]\). See the [two overlapping boxes](code/certificates/overlap.json) for the hand calculation in Section 4.

The following intentional negative test is separate because it exits **1**.

```sh
python3 -B code/certificate.py code/certificates/cubic.json 2 code/certificates/unit.json
```

The output is `REJECT interiors do not cover the requested box`. The requested pairs include the boundary at 2. Rejection only concerns this finite witness. Acceptance at one radius also does not prove the universally quantified statement in Section 4.

The arguments are a system file, a positive integer radius \(j\) and a JSON array of local certificates. The verifier permits radius zero for untimed diagnostic tests. For `--prescribed` it appends a clock after the state coordinates, verifies neighborhoods in the enlarged space, and covers only the slice with initial clock zero and final clock in \([1/j,j]\).

* `start` and `end` are arrays of closed coordinate intervals, each specified by its two endpoints. The covering test uses interiors. Rational data are integers or pairs `[numerator,positive_denominator]`. The witness uses no floating-point numbers.
* `rho` is positive and `pieces` is nonempty. Each piece gives `time` and a list `controls`. Each affine row `[c,a1,...,an]` represents \(c+\sum a_i w_i\) on the unit cube in the ordinary or enlarged dimension. Durations must be strictly positive on the entire cube.
* `R` is the integer tube radius, `N` the number of Euler steps per segment, `bits` the precision for outward dyadic rounding of the vertices, and `grid_x` and `grid_v` the positive subdivision counts for each initial coordinate and each parameter. Targets enter only in the final subtraction.
* The code bounds the field and the absolute state-derivative row sums term by term. It requires \(e_N=B_0 3^{kL_0}/N<1\), strict vertex bounds and a strict final error margin. It cuts every axis at all box faces and checks lower-dimensional faces as well as interiors. Finite-precision rejection can arise from insufficient subdivisions even for a good real family.

## Lean and older checks

[Lean coverage](lean/SCOPE.md) identifies the hypotheses left to the paper and gives standalone commands. [Legacy checks](LEGACY.md) documents the nonnegative construction, the two 71-state examples and the synthetic 1,386-state check. These are included in the full replay. The current classification is checked separately.

The mathematical finite predicate is decidable with unbounded integer arithmetic and finite lists. These concrete programs exercise it on the supplied sizes. They inherit practical limits on memory, integer parsing and running time. No claim about feasible running time on arbitrary codes is made.
