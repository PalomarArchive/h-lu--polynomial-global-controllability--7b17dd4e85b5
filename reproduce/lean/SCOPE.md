# Lean coverage

Use Lean 4.33.0 with its standard library. From the directory `reproduce/` run

```sh
python3 -B run.py --lean-only
```

The runner copies the two sources to an empty temporary directory, compiles them in order, and imports the resulting modules into a new Lean process. It sends `#print axioms ReachabilityAudit.<name>` for every theorem declaration in both files and checks the name set, theorem counts and joint axiom set. The expected output is

```text
[Lean: standard library, partial algebra only]
Lean 4.33.0
OK  Algebra.lean (35 theorem declarations)
OK  Classification.lean (8 theorem declarations)
OK  #print axioms for 43 theorems: Classical.choice, Quot.sound, propext
PASS Lean
```

The reported names are the union of dependencies. They denote classical choice, soundness of quotienting and propositional extensionality. The checker rejects `sorryAx` and any dependency outside this list. To compile the files directly using an installed matching `lean` on a POSIX system, work in a fresh directory with the two `.lean` files and run

```sh
export LEAN_PATH="$PWD"
lean -o Algebra.olean Algebra.lean
lean -o Classification.olean Classification.lean
printf '%s\n' 'import Classification' '#print axioms ReachabilityAudit.direct_descent' \
    '#print axioms ReachabilityAudit.signed_recovery' | lean --stdin
```

## What the files prove

[Algebra.lean](Algebra.lean) is the original UTF-8 source, SHA-256 `4b2fb1739d9dde92dce4d56e1fb433f15a0b89636f5839b00c7ddc9fd9903a3e`. Its comments retain old source names. The declarations compile directly with `Std`. None loads those documents.

| Declarations or group | Mathematical content |
|---|---|
| `rotating_pair`, `chord_identity`, `control_cost` | One-plane pairing and the scalar cost bound from the chord and Cauchy–Schwarz hypotheses. |
| `boundedBy`, `Entry`, `rowSum` and the associated lemmas | Two-sided bounds and finite-list estimates for arbitrary row lengths. The row weights, coordinates and rounded values are input data. |
| `direct_window` through `direct_hit` | Conditional descent in Section 2, including selection of the zeroth period and vanishing of the rounded row values. The scalar positive times solve the final height equation. |
| `segment_equivalence` | Equivalence of total halting and unbounded initial segments given an abstract witness predicate for each segment. |
| `substitution`, `four_turns`, `separated_boxes`, `reset_interval` | Scalar identities for changes of height and rotations, the bounds on the two boxes, and the linear terminal equations for \(z\) and a positive decrement. Existence of real roots of that decrement is outside the lemma. |
| `gain_identity`, `affine_pair`, `residual_split`, `small_errors`, `projection_barrier` and other nonnegative-variable lemmas | Additional checks for the [legacy construction](../LEGACY.md). The legacy barrier uses a different loss from Section 3. |

[Classification.lean](Classification.lean) imports the preceding file. Its eight theorems address the signed construction in the article. The notation in the code uses `m` for \(R\), `eta` for \(1/(100LR)\), `E` for \(\mathcal E\), `Y` for \(\chi^2\), `X` for \(\|x\|^2\), `N` for \(\|v\|^2\), `I` for \(\langle v,U-E_{\rm vector}\rangle\), and `F` for \(\dot V+V\).

* `signed_window` derives the positive window, \(4F\le x_1^2\), \(4\mathcal E<R^2\) and \(2b^2\chi^2<R^2\). `signed_gain` and `signed_scale` derive the lower bound on \(b\) and normalized error estimates.
* `signed_recovery` combines these with the finite-row lemmas. It uses the normalized second factor \(Y_j/b\) directly, allowing a slightly different intermediate estimate from the paper. The rounded coordinates, chord bounds, residual bounds, discreteness of the row values and homogeneous evaluation when the first angle selects the period are hypotheses. The conclusion supplies zero row values and a bound on the rounded first signed coordinate's error.
* `signed_height` and `signed_barrier` convert that recovery implication and a bound on the candidate zeros into \(4F\le(7B+1)^2\). They also give \(F\le0\) if the candidate fails a row. The argument works for either sign of the first coordinate.
* `signed_overshoot` checks the weighted algebraic inequality for the first four pieces, assuming the variation-of-constants identity and the stated bounds on the exponential weights and travel contributions. `signed_turns` checks the exact scalar endpoints given the half- and full-turn relations.

## What remains on paper

The formal results use abstract commutative rings and ordered fields and have explicit hypotheses. They do not construct Euclidean trajectories or rounded integers. The trigonometric and analytic estimates, existence and continuation of solutions, integral formulas, terminal steering, passage from closure to exact reachability, analytic continuation, approximation of controls, the topological and differential theorems, the finite-cover algorithm and its completeness, the Diophantine representation theorem, and the complexity reductions are proved or invoked in the paper. The Python implementation and the example JSON files are not verified by Lean. The principal theorems have no end-to-end Lean formalization in this package.
