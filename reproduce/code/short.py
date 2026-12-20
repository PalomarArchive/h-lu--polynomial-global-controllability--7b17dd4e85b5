"""Compile a polynomial over Z to the integer quartic system of Section 2.

The inputs k_i of the Diophantine equation may be negative. If a root
exists, every ordered pair is connected in at most five constant pieces.
If none exists, dV/dt <= -1/4 along every essentially bounded control.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path

from h10 import flatten
from reduction import V, System, homogenize, norm2, poly_sum, vector


def direct_system(d, polynomial):
    dimension, equations = flatten(d, polynomial, reserve_first=False)
    matrices = homogenize(dimension, equations)
    K = 100 * max(1, *(sum(abs(c) for c in row.values()) for row in matrices))
    D = dimension + 1
    xn, zn = vector("x", D), vector("z", 2*D)
    un, vn = vector("u", D), vector("v", 2*D)
    x, z, u, v = (list(map(V, names)) for names in (xn, zn, un, vn))
    M = K*K*(1 + norm2(x))
    fields = dict(zip(xn, u, strict=True))
    for i in range(D):
        fields[zn[2*i]] = -u[i]*z[2*i+1] + v[2*i] + M
        fields[zn[2*i+1]] = u[i]*z[2*i] + v[2*i+1]

    Q = [poly_sum(c*x[i]*x[j] for (i, j), c in row.items()) for row in matrices]
    W = (x[0]-6)*(7-x[0])
    fields["h"] = W - norm2(Q) - D*M - poly_sum(v[::2]) - 4*norm2(x)*norm2(v)
    result = System(fields, un + vn)
    result.validate(4, affine=False)
    return result, K


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("equation", type=Path, help="JSON object with d and polynomial")
    parser.add_argument("--output", type=Path, help="create a new system file")
    options = parser.parse_args()
    obj = json.loads(options.equation.read_text(encoding="utf-8"))
    system, K = direct_system(obj["d"], obj["polynomial"])
    terms = sum(len(p.terms) for p in system.fields.values())
    print(f"states={len(system.fields)}, controls={len(system.inputs)}, K={K}, terms={terms}")
    if options.output:
        with options.output.open("x", encoding="utf-8") as stream:
            json.dump(system.encode(), stream, separators=(",", ":"))
            stream.write("\n")


if __name__ == "__main__":
    main()
