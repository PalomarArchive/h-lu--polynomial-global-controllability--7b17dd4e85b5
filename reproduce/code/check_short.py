"""Exact algebra checks for the five-piece construction (Section 2)."""
from __future__ import annotations

import json
from pathlib import Path

from check import check, derivative
from h10 import flatten
from reduction import V
from short import direct_system

HERE = Path(__file__).resolve().parent


def equation(polynomial, variables):
    result = V(0)
    for coefficient, *indices in polynomial:
        term = V(coefficient)
        for j in indices:
            term *= variables[j]
        result += term
    return result


def audit(d, polynomial):
    system, K = direct_system(d, polynomial)
    n, equations = flatten(d, polynomial, reserve_first=False)
    D = n+1
    check((len(system.fields), len(system.inputs)) == (3*D+1, 3*D), "dimensions")
    check(all(c.denominator == 1 for f in system.fields.values() for c in f.terms.values()),
          "integer coefficients")
    check(all("h" not in mon for f in system.fields.values() for mon in f.terms),
          "height translation")
    original = {i: V(f"orig_{i}") for i in range(1, max(d, 1)+1)}
    expanded = original.copy()
    for eq in equations[:-1]:
        (one, k), (minus, i, j) = eq
        check((one, minus, k) == (1, -1, len(expanded)+1), "product order")
        expanded[k] = expanded[i]*expanded[j]
    check(len(expanded) == n, "number of variables")
    check(equation(equations[-1], expanded).terms == equation(polynomial, original).terms,
          "polynomial recovered by eliminating the new variables")

    x = [V(f"x_{i}") for i in range(D)]
    z = [V(f"z_{i}") for i in range(2*D)]
    U = [V(f"U_{i}") for i in range(2*D)]
    v = [V(f"v_{i}") for i in range(2*D)]
    h = V("h")

    # Recompute the homogenizations directly from the input terms.
    Q = []
    for eq in equations:
        row = V(0)
        for coefficient, *indices in eq:
            term = coefficient*x[0]**(2-len(indices))
            for i in indices:
                term *= x[i]
            row += term
        Q.append(row)
    expected_K = 100*max(1, *(sum(abs(c) for c in q.terms.values()) for q in Q))
    check(K == expected_K, "scale for rounding")
    square = sum(xi**2 for xi in x)
    M = K*K*(1+square)
    W = -x[0]**2 + 13*x[0] - 42
    # U is a formal vector with derivative u_i J U_i. Its norm relation
    # is accounted for explicitly at the end of the calculation.
    fields = system.fields.copy()
    for i in range(D):
        u = V(f"u_{i}")
        check(not (fields[f"x_{i}"] - u).terms, "angular velocities")
        fields[f"U_{2*i}"] = -u*U[2*i+1]
        fields[f"U_{2*i+1}"] = u*U[2*i]
        check(fields[f"z_{2*i}"].terms == (v[2*i] + M - u*z[2*i+1]).terms,
              "first plane component")
        check(fields[f"z_{2*i+1}"].terms == (v[2*i+1] + u*z[2*i]).terms,
              "second plane component")
    pairing = sum(zi*ui for zi, ui in zip(z, U, strict=True))
    vi_ui = sum(vi*ui for vi, ui in zip(v, U, strict=True))
    check(not (derivative(pairing, fields)-M*sum(U[::2])-vi_ui).terms, "pairing derivative")
    chord2 = sum((t - int(i % 2 == 0))**2 for i, t in enumerate(U))
    cost = vi_ui - sum(v[::2]) - 4*square*sum(vi**2 for vi in v)
    lhs = 2*derivative(h+pairing, fields)
    rhs = 2*(W - sum(row**2 for row in Q) + cost) - M*chord2
    norm_error = sum(t**2 for t in U)-D
    check(not (lhs-rhs-M*norm_error).terms, "height rate up to norm identity")
    return system


def main():
    systems = {}
    for name in ["integer-root", "half-root"]:
        data = json.loads((HERE / "integer-examples" / (name+".json")).read_text())
        obj = audit(data["d"], data["polynomial"])
        path = HERE.parent / "output" / "short" / (name+".json")
        check(json.loads(path.read_text()) == obj.encode(), "frozen example")
        systems[name] = obj.fields
    first, second = (systems[n] for n in ["integer-root", "half-root"])
    check([k for k in first if first[k].terms != second[k].terms] == ["h"], "only h changes")
    x, y = V("x_0"), V("x_1")
    check(not (first["h"]-second["h"]-3*x*x*(y*y-x*x)).terms,
          "exact difference of the two examples")
    print("OK  seven-state integer and half-integer examples, exactly two coefficients differ")
    cases = [
        (0, []), (0, [[-17]]), (1, [[1, 1], [1]]),
        (2, [[-3, 2, 1], [3, 1, 2], [-2, 2, 2], [1]]),
        (2, [[10**30, 1, 2, 1], [-3, 1, 1, 1, 2], [11, 1, 2, 2]]),
        (3, [[1, 1, 1, 3, 2, 3], [2, 3, 3, 1, 2], [17, 2]]),
    ]
    for d, poly in cases:
        audit(d, poly)
    print(f"OK  all {len(cases)+2} cases, product elimination, scaling, pairing and d(V)/dt")


if __name__ == "__main__":
    main()
