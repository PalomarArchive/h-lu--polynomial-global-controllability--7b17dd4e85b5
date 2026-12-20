"""Compile a system of quadratic equations on natural numbers to one quadratic control system.

Python 3.10+ standard library. Coordinates in the Diophantine input are numbered
from 1. Their allowed values are 0, 1, 2, ... . A term [c], [c,i], or [c,i,j] stands for c, c*k_i, or c*k_i*k_j.
All constructed coefficients are fractions. No trigonometric constant enters
the output. For the signed construction of the article use current.py.
"""
from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
from fractions import Fraction as F
from pathlib import Path
from typing import Iterable

Monomial = tuple[str, ...]
Equation = list[list[int]]


class Poly:
    """Sparse Q-polynomial with sorted tuples of variable names as keys."""

    def __init__(self, terms: dict[Monomial, F]):
        self.terms = {m: F(a) for m, a in terms.items() if a}

    @staticmethod
    def coerce(p):
        if isinstance(p, Poly):
            return p
        if isinstance(p, str):
            return Poly({(p,): F(1)})
        return Poly({(): F(p)})

    def __add__(self, other):
        out = self.terms.copy()
        for m, a in self.coerce(other).terms.items():
            out[m] = out.get(m, 0) + a
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({m: -a for m, a in self.terms.items()})

    def __sub__(self, other):
        return self + (-self.coerce(other))

    def __rsub__(self, other):
        return self.coerce(other) + (-self)

    def __mul__(self, other):
        right = self.coerce(other).terms
        out = {}
        for m, a in self.terms.items():
            for n, b in right.items():
                key = tuple(sorted(m + n))
                out[key] = out.get(key, 0) + a * b
        return Poly(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        if type(n) is not int or n < 0:
            raise ValueError("only nonnegative integer powers are supported")
        result = self.coerce(1)
        for _ in range(n):
            result = result * self
        return result

    def degree(self):
        return max(map(len, self.terms), default=-1)

    def eval(self, values):
        total = F(0)
        for m, coefficient in self.terms.items():
            term = coefficient
            for name in m:
                term *= values[name]
            total += term
        return total

    def encode(self):
        return [[a.numerator, a.denominator, *m] for m, a in sorted(self.terms.items())]


V = Poly.coerce


def vector(prefix: str, count: int):
    return [f"{prefix}_{i}" for i in range(count)]


def norm2(parts: Iterable[Poly]):
    return sum((p * p for p in parts), V(0))


def homogenize(d: int, eqs: list[Equation]):
    if type(d) is not int or d < 1 or not isinstance(eqs, list) or not eqs:
        raise ValueError("need a positive number of unknowns and at least one equation")
    result = []
    for eq in eqs:
        if not isinstance(eq, list):
            raise ValueError("expected a list of terms")
        entries = {}
        for term in eq:
            if (not isinstance(term, list) or len(term) not in (1, 2, 3)
                    or not all(type(t) is int for t in term)):
                raise ValueError("each term must contain one, two, or three integers")
            a, *idx = term
            if any(i < 1 or i > d for i in idx):
                raise ValueError("index outside 1 .. d")
            key = tuple(sorted([0] * (2 - len(idx)) + idx))
            entries[key] = entries.get(key, 0) + a
        result.append({key: a for key, a in entries.items() if a})
    return result


def poly_sum(polys: Iterable[Poly]):
    """Sum without repeatedly copying the growing polynomial."""
    acc = {}
    for poly in polys:
        for m, a in poly.terms.items():
            acc[m] = acc.get(m, 0) + a
    return Poly(acc)


@dataclass
class System:
    fields: dict[str, Poly]
    inputs: list[str]

    def validate(self, max_degree: int, *, affine: bool):
        controls = set(self.inputs)
        names = set(self.fields) | controls
        if controls.intersection(self.fields) or len(controls) != len(self.inputs):
            raise ValueError("invalid input names")
        for component, field in self.fields.items():
            for mon, coeff in field.terms.items():
                if len(mon) > max_degree or not isinstance(coeff, F) or not set(mon) <= names:
                    raise ValueError(f"invalid term of {component}: {mon}")
                if affine and sum(v in controls for v in mon) > 1:
                    raise ValueError(f"nonaffine input in {component}: {mon}")

    def encode(self):
        return {"states": list(self.fields), "inputs": self.inputs,
                "rhs": {name: p.encode() for name, p in self.fields.items()}}


@dataclass
class Lifted:
    """First integrator extension. The large quartic part is kept factored."""
    d: int
    K: int
    original_controls: list[str]
    qdot: dict[str, Poly]
    nu: list[str]
    residuals: list[Poly]
    low: Poly
    quartics: list[tuple[Poly, Poly]]
    linear_factors: list[str]

    def base_system(self):
        """Expand the original quartic field only if explicitly requested."""
        controls = set(self.original_controls)
        fields = {name: p for name, p in self.qdot.items() if name not in controls}
        fields["H"] = -V("H") + self.low + poly_sum(P*Q for P, Q in self.quartics)
        return System(fields, self.original_controls)


def build_base(d: int, eqs: list[Equation]) -> Lifted:
    matrices = homogenize(d, eqs)
    K = 100 * max(1, *(sum(map(abs, a.values())) for a in matrices))
    eps = F(1, K*K)
    D = d + 1
    xn, zn = vector("x", D), vector("z", 2*D)
    un, vn = vector("u", D), vector("v", 2*D)
    yn, ln = vector("Y", D), vector("lam", D)
    orig = un + vn + ["b"] + yn + ln
    nu = vector("nu", len(orig))
    x, z, u, v, y, lam = (list(map(V, names)) for names in (xn, zn, un, vn, yn, ln))
    b = V("b")
    dz = []
    for i in range(D):
        dz.extend([-z[2*i] - u[i]*z[2*i+1] + b**2 + v[2*i],
                   -z[2*i+1] + u[i]*z[2*i] + v[2*i+1]])
    qdot = dict(zip(xn + zn + orig, u + dz + list(map(V, nu)), strict=True))

    # R_0 = S_0 + r0low. The remaining R_j are homogeneous.
    S0 = x[0]*(7*b-y[0]) - lam[0]**2
    r0low = -6*(7*b-y[0])
    leading = [S0]
    for mat in matrices:
        leading.append(Poly({tuple(sorted((xn[i], yn[j]))): F(coef)
                             for (i, j), coef in mat.items()}))
    residuals = [S0+r0low, *leading[1:]]

    x2 = norm2(x)
    quartics = [(-eps*x2 - b**2 - 4*norm2(v), x2)]
    quartics.extend((-p, p) for p in leading)
    quartics.extend((-(t**2), t**2) for t in lam[1:])

    # P_{<=3} obtained by expanding the residual squares of the nonnegative construction.
    low = (eps*(x[1] - (b-1)**2 + 2*(b-1)*x2)
           - norm2(y) + 2*b*poly_sum(xi*yi for xi, yi in zip(x, y))
           - 2*S0*r0low - r0low**2
           - norm2(y[1:]) + 2*poly_sum(y[i]*lam[i]**2 for i in range(1, D))
           - D*b**2 - poly_sum(v[::2]) - 1)
    return Lifted(d, K, orig, qdot, nu, residuals, low, quartics, xn+un+ln)


def directional_derivative(Q: Poly, qdot: dict[str, Poly]):
    acc = {}
    for mon, a in Q.terms.items():
        for i, name in enumerate(mon):
            other = mon[:i] + mon[i+1:]
            for f, b in qdot[name].terms.items():
                key = tuple(sorted(other + f))
                acc[key] = acc.get(key, 0) + a*b
    return Poly(acc)


def reduce_degree(base: Lifted) -> tuple[System, Poly]:
    """Return the quadratic control-affine system and H - h2 as a polynomial."""
    fields = base.qdot.copy()
    inputs = base.nu.copy()
    shifts = []

    def correction(P, Q, state_name, input_name):
        fields[state_name] = P + V(input_name)
        inputs.append(input_name)
        state = V(state_name)
        shifts.append(state * Q)
        return (state + V(input_name))*Q + state*directional_derivative(Q, base.qdot)

    cubic = base.low - poly_sum(correction(P, Q, f"rho_{i}", f"mu_{i}")
                                for i, (P, Q) in enumerate(base.quartics))
    low = {}
    slots = {name: {} for name in base.linear_factors}
    for mon, a in cubic.terms.items():
        if len(mon) <= 2:
            low[mon] = a
            continue
        name = next((name for name in mon if name in slots), None)
        if len(mon) != 3 or name is None:
            raise ValueError(f"no allowed linear factor in {mon}")
        rest = list(mon)
        rest.remove(name)
        slots[name][tuple(rest)] = a
    fields["h2"] = -V("h2") + Poly(low) - poly_sum(
        correction(Poly(terms), V(name), f"zeta_{i}", f"kappa_{i}")
        for i, (name, terms) in enumerate(slots.items()))
    system = System(fields, inputs)
    system.validate(2, affine=True)
    return system, poly_sum(shifts)


def substitute(p: Poly, replacements: dict[str, Poly]) -> Poly:
    """Simultaneous substitution, leaving unlisted indeterminates untouched."""
    def terms():
        for mon, coeff in p.terms.items():
            if all(v not in replacements for v in mon):
                yield Poly({mon: coeff})
            else:
                term = V(coeff)
                for name in mon:
                    term *= replacements[name] if name in replacements else V(name)
                yield term
    return poly_sum(terms())


def single_input(reduced: System) -> System:
    """Use consecutive components of y - alpha*c for the old inputs."""
    alpha = V("alpha")
    p = (len(reduced.inputs) + 1) // 2
    yn = vector("plane", 2*p)
    W = []
    planes = {}
    for j in range(p):
        freq = 2*j + 1
        i, k = yn[2*j:2*j+2]
        W.extend([V(i), V(k)-F(1, freq)*alpha])
        planes[i] = -freq*alpha*V(k) + alpha**2
        planes[k] = freq*alpha*V(i)
    replacements = dict(zip(reduced.inputs, W[:len(reduced.inputs)], strict=True))
    fields = {name: substitute(poly, replacements) for name, poly in reduced.fields.items()}
    fields.update(planes)
    fields["alpha"] = V("input")
    system = System(fields, ["input"])
    system.validate(2, affine=True)
    return system


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("equations", type=Path, help="JSON with keys d and equations")
    parser.add_argument("--stage", choices=["base", "affine", "scalar"], default="scalar")
    parser.add_argument("--output", type=Path, help="create a new rational coefficient JSON")
    options = parser.parse_args()
    instance = json.loads(options.equations.read_text(encoding="utf-8"))
    base = build_base(instance["d"], instance["equations"])
    if options.stage == "base":
        result = base.base_system()
        result.validate(4, affine=False)
    else:
        result, _ = reduce_degree(base)
        if options.stage == "scalar":
            result = single_input(result)
    degree = max(p.degree() for p in result.fields.values())
    print(f"states={len(result.fields)}, inputs={len(result.inputs)}, "
          f"total_degree={degree}, K={base.K}")
    if options.output:
        with options.output.open("x", encoding="utf-8") as stream:
            json.dump(result.encode(), stream, ensure_ascii=False, separators=(",", ":"))
            stream.write("\n")


if __name__ == "__main__":
    main()
