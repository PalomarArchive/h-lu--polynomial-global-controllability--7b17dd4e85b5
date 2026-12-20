"""Construct the signed system of Section 3 and its realizations in Appendix A.

'd' plus 'equations' represents the unbounded-coordinate problem, with
k_1 distinguished. 'd' plus 'polynomial' instead reserves a new free
first coordinate, so unboundedness is equivalent to integer solvability.
For the undamped five-segment construction of Section 2 use short.py.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
from pathlib import Path

from h10 import flatten, normalize
from reduction import (Equation, Lifted, Poly, System, V, homogenize, norm2,
                       poly_sum, reduce_degree, single_input, vector)


def instance(data: dict) -> tuple[int, list[Equation]]:
    """Convert one polynomial or a quadratic list to the projection problem."""
    if not isinstance(data, dict):
        raise ValueError("expected a JSON object")
    if set(data) == {"d", "equations"}:
        return data["d"], data["equations"]
    if set(data) == {"d", "polynomial"}:
        return flatten(data["d"], data["polynomial"], reserve_first=True)
    raise ValueError("supply d and exactly one of equations and polynomial")


def signed_base(d: int, equations: list[Equation]) -> Lifted:
    """Split P in H' = -H + P after one integrator extension."""
    matrices = homogenize(d, equations)
    K = 100 * max(1, *(sum(abs(c) for c in row.values()) for row in matrices))
    A = K + 1
    D = d + 1
    xn, zn = vector("x", D), vector("z", 2*D)
    un, vn, yn = vector("u", D), vector("v", 2*D), vector("Y", D)
    controls = un + vn + ["b"] + yn
    nu = vector("nu", len(controls))
    x, z, u, v, y = (list(map(V, names)) for names in (xn, zn, un, vn, yn))
    b = V("b")
    dz = []
    for i in range(D):
        dz.extend([-z[2*i] - u[i]*z[2*i+1] + b**2 + v[2*i],
                   -z[2*i+1] + u[i]*z[2*i] + v[2*i+1]])
    qdot = dict(zip(xn + zn + controls, u + dz + list(map(V, nu)), strict=True))
    x2 = norm2(x)
    rows = [Poly({tuple(sorted((xn[i], yn[j]))): Fraction(coef)
                  for (i, j), coef in mat.items()}) for mat in matrices]

    # One pair for the norm terms, one for the window, then one per equation.
    quartics = [(-A**2*x2 - b**2 - 4*norm2(v), x2), (-x[1]**2, x[0]**2)]
    quartics.extend((-r, r) for r in rows)
    low = (x[1]**2*(13*x[0] - 42)
           - (b-A)**2 + 2*A*(b-A)*x2 - norm2(y)
           + 2*b*poly_sum(a*c for a, c in zip(x, y, strict=True))
           - 1 - D*b**2 - poly_sum(v[::2]))
    return Lifted(d, K, controls, qdot, nu, rows, low, quartics, xn+un)


STAGES = ("base", "affine", "scalar", "integer")


def compile_stage(data: dict, stage: str = "integer") -> tuple[System, int]:
    if stage not in STAGES:
        raise ValueError("unknown stage")
    base = signed_base(*instance(data))
    if stage == "base":
        result = base.base_system()
    else:
        result, correction = reduce_degree(base)
        if stage in ("scalar", "integer"):
            result = single_input(result)
        if stage == "integer":
            result, _, _ = normalize(result, correction)
    result.validate(4 if stage == "base" else 2, affine=(stage != "base"))
    return result, base.K


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path)
    parser.add_argument("--stage", choices=STAGES, default="integer")
    parser.add_argument("--output", type=Path, help="write a new coefficient JSON file")
    args = parser.parse_args()
    result, K = compile_stage(json.loads(args.data.read_text(encoding="utf-8")), args.stage)
    print(f"{args.stage}  states={len(result.fields)}  inputs={len(result.inputs)}  "
          f"degree={max(f.degree() for f in result.fields.values())}  K={K}  "
          f"terms={sum(len(f.terms) for f in result.fields.values())}")
    if args.output:
        with args.output.open("x", encoding="utf-8", newline="\n") as stream:
            json.dump(result.encode(), stream, separators=(",", ":"))
            stream.write("\n")


if __name__ == "__main__":
    main()
