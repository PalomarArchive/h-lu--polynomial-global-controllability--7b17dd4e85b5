"""Exact coefficient tests for Section 3 and Appendix A. No ODE integration."""
from __future__ import annotations

from fractions import Fraction as F
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from certificate import decode_system
from check import check, derivative, direct_substitution
from current import STAGES, instance, signed_base
from h10 import normalize
from reduction import Poly, V, reduce_degree, single_input

HERE = Path(__file__).resolve().parent
FROZEN = HERE.parent / "output" / "current"


def equal(actual, expected, where):
    diff = (V(actual) - expected).terms
    if diff:
        raise AssertionError(f"{where}: a nonzero coefficient is {next(iter(diff.items()))}")


def coordinates(prefix, count):
    return [V(f"{prefix}_{i}") for i in range(count)]


def dot(a, b):
    return sum((x*y for x, y in zip(a, b, strict=True)), V(0))


def compose(p, values):
    """Straight term evaluation with polynomial arguments and default identities."""
    out = V(0)
    for mon, c in p.terms.items():
        product = V(c)
        for v in mon:
            product *= values.get(v, V(v))
        out += product
    return out


def inspect_section3(d, equations, base, system):
    D = d+1
    x, u, y = (coordinates(s, D) for s in ("x", "u", "Y"))
    z, v, U = (coordinates(s, 2*D) for s in ("z", "v", "U"))
    H, b = V("H"), V("b")
    # Assemble each matrix expression and its homogenization from the raw terms.
    rows, Q = [], []
    for equation in equations:
        bilinear, quadratic = V(0), V(0)
        for coefficient, *indices in equation:
            i, j = sorted(indices + [0]*(2-len(indices)))
            bilinear += coefficient*x[i]*y[j]
            quadratic += coefficient*x[i]*x[j]
        equal(compose(bilinear, {f"Y_{i}": b*x[i] for i in range(D)}),
              b*quadratic, "substitution Y=bx")
        rows.append(bilinear)
        Q.append(quadratic)
    L = max([1] + [sum(abs(a) for a in q.terms.values()) for q in Q])
    check(base.K == 100*L, "K from combined signed coefficients")
    A = 100*L+1
    X = dot(x, x)
    loss = (b-A*(1+X))**2 + sum((yi-b*xi)**2 for xi, yi in zip(x, y)) + dot(rows, rows)
    gain = x[1]**2*(x[0]-6)*(7-x[0])
    raw = -H+gain-loss-1-D*b**2-sum(v[::2])-4*X*dot(v, v)
    equal(system.fields["H"], raw, "height before both coordinate changes")
    check(base.low.degree() <= 3 and len(base.quartics) == len(rows)+2, "degree split")
    for p, q in base.quartics:
        check(all(len(m) == 2 for f in (p, q) for m in f.terms), "quartic factor")

    # Treat U as formal functions with angular derivatives. Leave the
    # unit-norm constraint visible in the exact polynomial remainder.
    fields = system.fields.copy()
    for i in range(D):
        j = 2*i
        equal(fields[f"x_{i}"], u[i], "dx")
        equal(fields[f"z_{j}"], -z[j] - u[i]*z[j+1] + b*b + v[j], "dz even")
        equal(fields[f"z_{j+1}"], -z[j+1] + u[i]*z[j] + v[j+1], "dz odd")
        fields[f"U_{j}"], fields[f"U_{j+1}"] = -u[i]*U[j+1], u[i]*U[j]
    diff = [t-int(j%2 == 0) for j, t in enumerate(U)]
    height = H + dot(z, U)
    cost = dot(v, diff) - 4*X*dot(v, v)
    target = 2*(gain-loss-1+cost)-b*b*dot(diff, diff)
    equal(2*(derivative(height, fields)+height)-target, b*b*(dot(U, U)-D),
          "twice the damped forcing identity")
    reset = {"b": V(0), "Y_0": V("a")}
    reset.update({f"x_{i}": V(0) for i in range(D)})
    reset.update({f"Y_{i}": V(0) for i in range(1, D)})
    reset.update({f"U_{j}": V(int(j%2 == 0)) for j in range(2*D)})
    equal(compose(target, reset), -2*(A**2 + 1 + V("a")**2), "fourth interval")
    return raw


def inspect_affine(base, raw, system, correction):
    fields = system.fields
    # The checker differentiates by counting multiplicities, not by
    # differentiating the listed factors in the compiler.
    for name, field in base.qdot.items():
        equal(fields[name], field, "old equations preserved")
    for i, control in enumerate(base.original_controls):
        equal(fields[control], V(f"nu_{i}"), "integrator extension")
    first = V(0)
    first_fields = base.qdot.copy()
    for i, (p, q) in enumerate(base.quartics):
        name = f"rho_{i}"
        equal(fields[name], p+V(f"mu_{i}"), "rho derivative")
        first_fields[name] = fields[name]
        first += V(name)*q
    cubic = raw + V("H") - first - derivative(first, first_fields)
    check(cubic.degree() <= 3, "degree after first change")
    check(all(set(m).intersection(base.linear_factors) for m in cubic.terms if len(m) == 3),
          "every cubic term contains x or u")
    second = sum(V(f"zeta_{i}")*V(a) for i, a in enumerate(base.linear_factors))
    equal(correction, first+second, "height correction")
    equal(fields["h2"]+V("h2")+second+derivative(second, fields), cubic,
          "second change of height")
    equal(derivative(V("h2")+correction, fields),
          raw+V("H")-V("h2")-correction, "pullback of the original derivative")
    check(all("h2" not in m for m in correction.terms), "invertible height coordinate")
    system.validate(2, affine=True)


def inspect_scalar(multi, scalar):
    p = (len(multi.inputs)+1)//2
    mapping = {v: i for i, v in enumerate(multi.inputs)}
    for name, poly in multi.fields.items():
        equal(scalar.fields[name], direct_substitution(poly, mapping), "input substitution")
    a = V("alpha")
    # Two derivatives of the drift in alpha, and one in alpha and y,
    # give the two bracket formulas used for the tangent patch.
    def partial(poly, variable):
        return derivative(poly, {v: V(int(v == variable)) for v in scalar.fields})
    for name, poly in multi.fields.items():
        f = scalar.fields[name]
        equal(partial(partial(f, "alpha"), "alpha"), 0, "second alpha derivative")
        check(all(not ("alpha" in m and any(v.startswith("plane_") for v in m))
                  for m in f.terms), "no mixed term in the old subsystem")
    for j in range(p):
        l, r = f"plane_{2*j}", f"plane_{2*j+1}"
        w = 2*j+1
        left, right = scalar.fields[l], scalar.fields[r]
        equal(left, -w*a*(V(r)-F(1,w)*a), "rotation left")
        equal(right, w*a*V(l), "rotation right")
        equal(partial(partial(left, "alpha"), "alpha"), 2, "translation bracket")
        equal(partial(partial(left, r), "alpha"), -w, "rotation bracket left")
        equal(partial(partial(right, l), "alpha"), w, "rotation bracket right")
    check(scalar.inputs == ["input"], "one control")
    equal(scalar.fields["alpha"], V("input"), "last derivative")
    scalar.validate(2, affine=True)


def inspect_integer(scalar, integer, correction, D, L, scale):
    check(L == 1 + 2*D + sum(abs(c) for c in correction.terms.values()), "box scale")
    check(scale > 0 and int(scale) == scale and L >= 1, "positive time change")
    check(list(integer.fields)[0] == "height" and list(integer.fields)[-1] == "alpha",
          "ordered coordinates for the two boxes and the input")
    check(integer.inputs == ["input"], "fixed input")
    equal(integer.fields["alpha"], V("input"), "fixed input direction")
    for name, poly in integer.fields.items():
        check(all(c.denominator == 1 for c in poly.terms.values()), "integrality")
        if name == "alpha":
            continue
        check(all("input" not in mon for mon in poly.terms), "drift only")
        # Invert the affine height change, then compare in the old coordinates.
        lifted = compose(poly, {"height": V(2)+F(1,L)*V("h2")})
        if name == "height":
            equal(L*lifted, scale*scalar.fields["h2"], "integer height pullback")
        else:
            equal(lifted, scale*scalar.fields[name], "integer drift pullback")
    integer.validate(2, affine=True)


def audit(data):
    d, equations = instance(data)
    D, ell = d+1, len(equations)
    base = signed_base(d, equations)
    system = base.base_system()
    system.validate(4, affine=False)
    raw = inspect_section3(d, equations, base, system)
    multi, correction = reduce_degree(base)
    inspect_affine(base, raw, multi, correction)
    scalar = single_input(multi)
    inspect_scalar(multi, scalar)
    integer, L, scale = normalize(scalar, correction)
    inspect_integer(scalar, integer, correction, D, L, scale)
    n, m = 9*D+ell+4, 6*D+ell+3
    N = n + 2*((m+1)//2) + 1
    systems = (system, multi, scalar, integer)
    dimensions = [(len(s.fields), len(s.inputs)) for s in systems]
    check(dimensions == [(3*D+1, 4*D+1), (n,m), (N,1), (N,1)], "dimension formulas")
    for s in systems:
        decode_system(s.encode())
    return systems


def check_snapshots():
    inputs = (sorted((HERE / "examples").glob("*.json")) + [HERE / "negative-projection.json"]
              + sorted((HERE / "h10-examples").glob("*.json")))
    expected_paths = set()
    with TemporaryDirectory(dir=HERE) as scratch:
        for path in inputs:
            data = json.loads(path.read_text(encoding="utf-8"))
            systems = audit(data)
            for stage, system in zip(STAGES, systems, strict=True):
                if stage != "integer" and path.name != "unbounded.json":
                    continue
                name = path.name if stage == "integer" else f"{path.stem}-{stage}.json"
                expected_paths.add(name)
                output = Path(scratch) / name
                subprocess.run([sys.executable, "-B", str(HERE / "current.py"), str(path),
                                "--stage", stage, "--output", str(output)],
                               check=True, stdout=subprocess.DEVNULL)
                check(output.read_bytes() == (FROZEN / name).read_bytes(), f"snapshot {name}")
                check(json.loads(output.read_bytes()) == system.encode(), "CLI/API agreement")
    check(expected_paths == {p.name for p in FROZEN.glob("*.json")}, "frozen file set")
    check((len(inputs), len(expected_paths)) == (6,9), "missing example")
    print("OK  signed construction: 6 examples, 9 coefficient files, dimensions 10/32/55")


def main():
    check_snapshots()
    cases = [
        {"d": 1, "equations": [[]]},
        {"d": 1, "equations": [[[-7]], [[1,1,1],[-1,1]]]},
        {"d": 2, "equations": [[[3,2,1],[-3,1,2],[1,2]],[]]},
        {"d": 3, "equations": [[[10**32,3,1],[-2,3],[1]], [[2,3,3]], [[-1,1]]]},
        {"d": 4, "equations": [[[5,4],[-1,3,3],[1,4,1]], [[-2,3,2],[7,4]]]},
        {"d": 0, "polynomial": []},
        {"d": 2, "polynomial": [[1,2,1,1,2],[-9,1,2],[1]]},
        {"d": 3, "polynomial": [[-1,2,3,1], [2,3,2,1,3], [6,1]]},
    ]
    for data in cases:
        audit(data)
    print(f"OK  {len(cases)} additional signed cases, forcing, two height changes, brackets and scaling")


if __name__ == "__main__":
    main()
