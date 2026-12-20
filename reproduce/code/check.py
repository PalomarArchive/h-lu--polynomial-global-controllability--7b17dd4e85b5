"""Deterministic algebra and regression checks for the reduction (Python 3.10+)."""
from __future__ import annotations

from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
from random import Random

from reduction import Poly, V, build_base, reduce_degree, single_input
from tempfile import TemporaryDirectory
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def derivative(p: Poly, fields: dict[str, Poly]):
    """Differentiate an arbitrary sparse polynomial by the vector field."""
    out = {}
    for mon, coeff in p.terms.items():
        for name in set(mon):
            rest = list(mon)
            rest.remove(name)
            for factor, f in fields[name].terms.items():
                key = tuple(sorted(rest + list(factor)))
                out[key] = out.get(key, 0) + mon.count(name) * coeff * f
    return Poly(out)


def original(d, eqs, K):
    """Define the legacy nonnegative construction directly, without the degree split or matrix constructor."""
    D = d + 1
    def vec(name, dim):
        return [V(f"{name}_{i}") for i in range(dim)]

    x, y, lam = (vec(name, D) for name in ("x", "Y", "lam"))
    z, u, v = vec("z", 2*D), vec("u", D), vec("v", 2*D)
    b, H = map(V, ("b", "H"))
    x2 = sum(t*t for t in x)
    residuals = [(x[0]-6)*(7*b-y[0]) - lam[0]**2]
    for eq in eqs:
        row = V(0)
        for aij, *indices in eq:
            i, j = sorted(indices + [0]*(2-len(indices)))
            row += aij*x[i]*y[j]
        residuals.append(row)
    E = (sum((yi-b*xi)**2 for xi, yi in zip(x, y))
         + sum(t*t for t in residuals)
         + sum((y[i]-lam[i]**2)**2 for i in range(1, D)))
    M = 1+x2
    gain = x[1] - (b-M)**2
    fields = {f"x_{i}": u[i] for i in range(D)}
    for i in range(D):
        fields[f"z_{2*i}"] = v[2*i] - u[i]*z[2*i+1] - z[2*i] + b*b
        fields[f"z_{2*i+1}"] = v[2*i+1] + u[i]*z[2*i] - z[2*i+1]
    fields["H"] = (-H + F(1, K**2)*gain - E
                   - sum(b*b+v[2*i] for i in range(D)) - 4*x2*sum(t*t for t in v) - 1)

    # Formal rotating vector U. The only relation used to turn its
    # inner product with E into a squared distance is |U|^2 = D.
    U = vec("U", 2*D)
    augmented = fields.copy()
    for i in range(D):
        augmented[f"U_{2*i}"] = -u[i]*U[2*i+1]
        augmented[f"U_{2*i+1}"] = u[i]*U[2*i]
    height = H + sum(zi*ui for zi, ui in zip(z, U, strict=True))
    offsets = [Ui-int(i % 2 == 0) for i, Ui in enumerate(U)]
    expected = (F(1, K**2)*gain - E - F(1, 2)*b*b*sum(t*t for t in offsets) - 1
                + sum(vi*di for vi, di in zip(v, offsets, strict=True))
                - 4*x2*sum(t*t for t in v))
    defect = 2*(derivative(height, augmented) + height - expected)
    check(not (defect - b*b*(sum(t*t for t in U)-D)).terms, "dV/dt + V identity")
    return fields, residuals


def exact_homogenization(base, d, eqs):
    """Specialize Y=b*x as a formal identity, including mixed products."""
    L = 1
    for q, eq in zip(base.residuals[1:], eqs, strict=True):
        substituted = V(0)
        for mon, c in q.terms.items():
            term = V(c)
            for v in mon:
                if v.startswith("Y_"):
                    term *= V("b")*V("x_"+v.split("_")[1])
                else:
                    term *= V(v)
            substituted += term
        expected = V(0)
        for c, *indices in eq:
            term = c*V("b")*V("x_0")**(2-len(indices))
            for i in indices:
                term *= V(f"x_{i}")
            expected += term
        check(not (substituted - expected).terms, "homogeneous identity")
        L = max(L, sum(abs(c) for c in expected.terms.values()))
    check(base.K == 100*L, "coefficient bound after collecting like terms")


def direct_substitution(polynomial, names):
    """Independent coefficient-wise pullback for affine inputs W."""
    out = {}
    for mon, a in polynomial.terms.items():
        old = [v for v in mon if v in names]
        check(len(old) <= 1, "input products in degree-reduced system")
        if not old:
            out[mon] = out.get(mon, 0) + a
            continue
        k = names[old[0]]
        rest = tuple(v for v in mon if v not in names)
        m = tuple(sorted((*rest, f"plane_{k}")))
        out[m] = out.get(m, 0) + a
        if k % 2:
            m = tuple(sorted((*rest, "alpha")))
            out[m] = out.get(m, 0) - a/k
    return Poly(out)


def verify_size(d, l, base, middle, final):
    check((len(base.fields), len(base.inputs)) == (3*d+4, 5*d+6), "base dimension")
    check((len(middle.fields), len(middle.inputs)) == (12*d+l+15, 9*d+l+11), "middle dimension")
    check((len(final.fields), len(final.inputs)) == (21*d+2*l+27+((d+l+1) % 2), 1), "scalar dimension")


def algebra(d, eqs):
    obj = build_base(d, eqs)
    original_system = obj.base_system()
    original_system.validate(4, affine=False)
    middle, shift = reduce_degree(obj)
    final = single_input(middle)
    verify_size(d, len(eqs), original_system, middle, final)
    check(list(final.fields)[-1] == "alpha", "last state is not alpha")
    check(final.fields["alpha"].terms == {("input",): F(1)}, "wrong scalar input")
    for name, p in final.fields.items():
        check(p.degree() <= 2, f"nonquadratic field {name}")
        for mon, c in p.terms.items():
            check(name == "alpha" or "input" not in mon, "input appears away from last state")
            check(mon == tuple(sorted(mon)) and isinstance(c, F), "noncanonical coefficient")
    # The formulas below hold in the full polynomial ring, so there is no
    # assumption that any added coordinate starts on a special locus.
    H = V("h2") + shift
    forcing = original_system.fields["H"] + V("H")
    for stage in (middle, final):
        check(not (derivative(H, stage.fields) + H - forcing).terms, "height identity")
        for name, poly in original_system.fields.items():
            if name != "H":
                check(stage.fields[name].terms == poly.terms, f"modified {name}")
    for j, name in enumerate(original_system.inputs):
        check(middle.fields[name].terms == {(f"nu_{j}",): F(1)}, "not a pure integrator")
    for name, poly in middle.fields.items():
        if name.startswith(("rho_", "zeta_")):
            control = name.replace("rho_", "mu_").replace("zeta_", "kappa_")
            check(poly.terms.get((control,)) == 1, "missing auxiliary control")
    old_names = {name: i for i, name in enumerate(middle.inputs)}
    for name, poly in middle.fields.items():
        check(final.fields[name].terms == direct_substitution(poly, old_names).terms,
              f"scalar pullback for {name}")
    for j in range((len(old_names)+1)//2):
        a, b = f"plane_{2*j}", f"plane_{2*j+1}"
        expected = (V("alpha")**2 - (2*j+1)*V("alpha")*V(b), (2*j+1)*V("alpha")*V(a))
        check(final.fields[a].terms == expected[0].terms and final.fields[b].terms == expected[1].terms,
              "oscillator coefficients")
    fields, residuals = original(d, eqs, obj.K)
    check(fields.keys() == original_system.fields.keys(), "original state names")
    for name in fields:
        check(fields[name].terms == original_system.fields[name].terms, f"original field {name}")
    for left, right in zip(obj.residuals, residuals, strict=True):
        check(left.terms == right.terms, "matrix coefficients")
    exact_homogenization(obj, d, eqs)
    return obj.K, [original_system, middle, final]


def continuum_identities():
    ux, uy, zx, zy, vx, vy, u = map(V, "ux uy zx zy vx vy u".split())
    pairing = zx*ux + zy*uy
    dot_pairing = derivative(pairing, {"zx": vx-u*zy, "zy": vy+u*zx,
                                        "ux": -u*uy, "uy": u*ux})
    check(not (dot_pairing-vx*ux-vy*uy).terms, "rotation pairing identity")
    r = V("r")
    check(not (1-16*(r-4*r*r)-(8*r-1)**2).terms, "uniform input cost")
    y0, c, scale = V("y0"), V("c"), V("scale")
    y1 = -y0 + 2*scale*c
    y2 = -y1 + 4*scale*c
    y3 = -y2 + 2*scale*c
    check(not (y3+y0).terms, "three half-turns")
    # Subtract the successive centres. The fourth full turn fixes y3.
    check(not (y1-2*scale*c+y0).terms, "second centred initial value")
    check(not (y2-scale*c-y0-scale*c).terms, "third centred initial value")
    check(not (y3+scale*c+y0-scale*c).terms, "fourth centred initial value")
    M, b, x = V("M"), V("b"), V("x")
    gap = b**2-M*(x-(b-M)**2)
    check(not (2*gap - (2*b-M)**2 - 2*(M-1)*(M-b)**2 - M*(M-2*x)).terms,
          "gain bound via sum of nonnegative terms")
    print("OK  rotation pairing, input cost, four interval centres and gain identity")


def round_trip(path, systems):
    with TemporaryDirectory(dir=HERE) as temp:
        for stage, system in zip(("base", "affine", "scalar"), systems, strict=True):
            dest = Path(temp) / (stage+".json")
            subprocess.run([sys.executable, "-B", str(HERE/"reduction.py"), str(path),
                            "--stage", stage, "--output", str(dest)], check=True, capture_output=True)
            data = json.loads(dest.read_text(encoding="utf-8"))
            check(list(system.fields) == data["states"] and system.inputs == data["inputs"],
                  "serialized order or inputs")
            check(data["rhs"].keys() == system.fields.keys(), "serialized field names")
            for name, terms in data["rhs"].items():
                computed = {tuple(mon): F(a, b) for a, b, *mon in terms}
                check(len(computed) == len(terms) and computed == system.fields[name].terms,
                      "rational coefficient round trip")


def examples():
    rng = Random(261026832)
    for path in sorted((HERE / "examples").glob("*.json")):
        instance = json.loads(path.read_text(encoding="utf-8"))
        K, systems = algebra(instance["d"], instance["equations"])
        round_trip(path, systems)
        sizes = [len(s.fields) for s in systems]
        print(f"OK  {path.name:<17} K={K:<5} states={sizes}, all three JSON stages")
    count = 0
    for d, case in product(range(1, 5), range(4)):
        eqs = [[], [[1, 1], [-1, 1]]]
        for j in range(case):
            eq = [[(-1)**j * 10**30 + j]]
            for i in range(1, d+1):
                eq.append([rng.randint(-20, 20), i])
                for k in range(1, d+1):
                    eq.append([rng.randint(-50, 50), i, k])
            eqs.append(eq)
        algebra(d, eqs)
        count += 1
    print(f"OK  {count} additional exact regression cases")
    # Large synthetic regression for the legacy dimensions. The equations
    # here are synthetic and sparse, not Jones's universal equations.
    d = 59
    eqs = [[[1, 1], [-1, 2, 2]]] + [[[1, j]] for j in range(3, d+1)] + [[], []]
    _, systems = algebra(d, eqs)
    check(len(eqs) == 60 and len(systems[-1].fields) == 1386, "synthetic regression dimension")
    print("OK  d=59, l=60 synthetic sparse instance, all identities, 1386 states, one additive input")
    for d, eqs in [(0, [[]]), (2, [[[1,0]]]), (2, [[[1,3]]]), (1, [[[1,1,1,1]]]),
                   (1, [[[1.2,1]]]), (1, []), (1, [[[True]]])]:
        try:
            build_base(d, eqs)
        except ValueError:
            continue
        raise AssertionError("malformed input accepted")
    print("OK  seven malformed inputs rejected")


def h10_cases():
    from h10 import compile_h10, flatten, normalize

    source_cases = []
    for path in sorted((HERE / "h10-examples").glob("*.json")):
        data = json.loads(path.read_text(encoding="utf-8"))
        source_cases.append((path.name, data["d"], data["polynomial"]))
    source_cases += [
        (None, 0, []),
        (None, 0, [[1]]),
        (None, 3, [[11, 1, 2, 3, 1, 1], [-11, 2, 1, 3, 1, 1], [7, 1], [-14]]),
        (None, 2, [[1, 1, 1, 1, 1, 1], [2, 2], [-37]]),
    ]
    for filename, d, poly in source_cases:
        qd, eqs = flatten(d, poly)
        check(all(1 not in mon[1:] for eq in eqs for mon in eq), "projection must be free")
        # Reconstruct and compare the input as a formal polynomial after
        # using each product equation in order.
        values = {j+2: V(f"orig_{j+1}") for j in range(d)}
        for equation in eqs[:-1]:
            (one, name), (minus, i, j) = equation
            check((one, minus, name) == (1, -1, len(values)+2), "product ordering")
            values[name] = values[i]*values[j]
        check(len(values)+1 == qd, "bad flattened dimension")
        def expression(terms, variables):
            result = V(0)
            for a, *indices in terms:
                term = V(a)
                for i in indices:
                    term *= variables[i]
                result += term
            return result
        expected = expression(poly, {i: V(f"orig_{i}") for i in range(1, d+1)})
        check(expression(eqs[-1], values).terms == expected.terms, "H10 polynomial identity")
        middle, shift = reduce_degree(build_base(qd, eqs))
        raw = single_input(middle)
        system, L, factor = normalize(raw, shift)
        check(type(factor) is int and factor > 0, "positive integral time factor")
        check(list(system.fields)[0] == "height" and list(system.fields)[-1] == "alpha",
              "box direction, scalar input location")
        check(not any("h2" in mon or "alpha" in mon or "input" in mon for mon in shift.terms),
              "height shift depends on a prohibited coordinate")
        check(L == 1 + 2*(qd+1) + sum(abs(a) for a in shift.terms.values()), "box margin constant")
        check(-L+(L-1) <= -1 and 5*L-(L-1) >= 5, "box separation")
        for name, p in system.fields.items():
            check(all(c.denominator == 1 for c in p.terms.values()), "noninteger drift")
            if name == "height":
                h2dot = raw.fields["h2"]
                check(h2dot.terms.get(("h2",)) == -1, "height coefficient")
                low = h2dot + V("h2")
                check(not any("h2" in mon for mon in low.terms), "nonlinear height")
                restored = L*p - factor*(low - L*(V("height")-2))
                check(not restored.terms, "affine height normalization")
            elif name == "alpha":
                check(p.terms == {("input",): F(1)}, "rescaled input")
            else:
                check(not any("h2" in mon for mon in raw.fields[name].terms), "unexpected coupling")
                check(p.terms == (factor*raw.fields[name]).terms, "rescaled drift")
        if filename:
            actual = (HERE.parent / "output" / "examples" / filename).read_text(encoding="utf-8")
            check(json.loads(actual) == compile_h10(d, poly).encode(), "frozen explicit example")
    print(f"OK  {len(source_cases)} H10 cases, integer drift, prescribed boxes and both example files")


if __name__ == "__main__":
    continuum_identities()
    examples()
    h10_cases()
