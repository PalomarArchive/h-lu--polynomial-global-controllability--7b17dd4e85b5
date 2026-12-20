"""Direct reduction from a single polynomial equation on natural numbers.

A term [c,i1,...,ir] denotes c times a product of r variables numbered from 1.
The output is scalar-input, quadratic and has integer coefficients. If the
equation has a solution it is globally controllable. Otherwise even the
closure of the reachable set from the first unit box misses the second box
specified in LEGACY.md. For the article use current.py.
"""
from __future__ import annotations

from fractions import Fraction as F
from math import lcm
from pathlib import Path
import argparse
import json

from reduction import Poly, System, V, build_base, reduce_degree, single_input, substitute


def flatten(d, polynomial, *, reserve_first=True):
    """Flatten products over Z or N. The optional parameter reserves a free first coordinate."""
    if type(d) is not int or d < 0 or not isinstance(polynomial, list):
        raise ValueError("invalid variable count or polynomial")
    shift = int(reserve_first)
    highest = max(1, d + shift)  # Pad a constant input with one unused variable.
    equations = []
    products = {}
    last = []
    for term in polynomial:
        if not isinstance(term, list) or not term or any(type(n) is not int for n in term):
            raise ValueError("expected an integer coefficient and integer indices")
        c, *indices = term
        if any(j < 1 or j > d for j in indices):
            raise ValueError("unknown variable")
        variables = [j + shift for j in indices]
        while len(variables) > 2:
            pair = tuple(sorted(variables[:2]))
            if pair not in products:
                highest += 1
                products[pair] = highest
                equations.append([[1, highest], [-1, *pair]])
            variables = [products[pair], *variables[2:]]
        last.append([c, *variables])
    equations.append(last)
    return highest, equations


def normalize(system: System, correction: Poly):
    """First coordinate xi_1 = 2 + h_2/L. Rescale time to clear denominators."""
    # |<z,U(x)>| is bounded by the number of scalar z components on both boxes.
    nplanes = sum(name.startswith("z_") for name in system.fields) // 2
    L = 1 + 2*nplanes + sum(abs(a) for a in correction.terms.values())
    replacements = {"h2": L*(V("height")-2)}
    drift = {"height": F(1, L)*substitute(system.fields["h2"], replacements)}
    for name, field in system.fields.items():
        if name not in {"h2", "alpha"}:
            drift[name] = substitute(field, replacements)
    factor = 1
    for field in drift.values():
        for coeff in field.terms.values():
            factor = lcm(factor, coeff.denominator)
    fields = {name: factor*field for name, field in drift.items()}
    fields["alpha"] = V("input")
    result = System(fields, ["input"])
    result.validate(2, affine=True)
    return result, L, factor


def compile_h10(d, polynomial):
    dim, eqs = flatten(d, polynomial)
    middle, correction = reduce_degree(build_base(dim, eqs))
    final = single_input(middle)
    return normalize(final, correction)[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("equation", type=Path, help="input JSON with d and polynomial")
    parser.add_argument("--output", type=Path, help="create a new JSON system")
    options = parser.parse_args()
    obj = json.loads(options.equation.read_text(encoding="utf-8"))
    system = compile_h10(obj["d"], obj["polynomial"])
    terms = sum(len(field.terms) for field in system.fields.values())
    print(f"states={len(system.fields)}, scalar input, integral quadratic drift, terms={terms}")
    if options.output:
        with options.output.open("x", encoding="utf-8") as stream:
            json.dump(system.encode(), stream, separators=(",", ":"))
            stream.write("\n")


if __name__ == "__main__":
    main()
