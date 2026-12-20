"""Exact verifier for the finite predicate in Section 4.

Usage: python3 -B code/certificate.py SYSTEM.json J FAMILY.json [--prescribed]
A pass proves exact transfer for all ordered pairs in [-J,J]^n.
With --prescribed the proof includes every terminal time in [1/J,J].
A rejection says only that the proposed data failed. All computations are
rational. Vertices are rounded outwards on an explicitly specified grid.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
import argparse
import json
from math import ceil, floor, prod
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def integer(x, lower=None):
    require(type(x) is int and (lower is None or x >= lower), "invalid integer")
    return x


def vector(x, size=None):
    require(isinstance(x, list) and (size is None or len(x) == size), "wrong list or dimension")
    return x


def rational(x):
    if type(x) is int:
        return F(x)
    a, b = vector(x, 2)
    return F(integer(a), integer(b, 1))


@dataclass(frozen=True)
class Interval:
    left: F
    right: F

    def __post_init__(self):
        require(self.left <= self.right, "reversed interval")

    @staticmethod
    def point(x):
        return Interval(x, x)

    @property
    def magnitude(self):
        return max(abs(self.left), abs(self.right))

    def __add__(self, other):
        return Interval(self.left + other.left, self.right + other.right)

    def __sub__(self, other):
        return Interval(self.left - other.right, self.right - other.left)

    def __mul__(self, other):
        products = [a*b for a in (self.left, self.right) for b in (other.left, other.right)]
        return Interval(min(products), max(products))

    def split(self, count):
        step = (self.right-self.left)/count
        return [Interval(self.left + i*step, self.left + (i+1)*step) for i in range(count)]

    def outward(self, scale):
        return Interval(F(floor(scale*self.left), scale), F(ceil(scale*self.right), scale))


def decode_system(obj):
    require(isinstance(obj, dict), "expected a system object")
    x, u = vector(obj["states"]), vector(obj["inputs"])
    require(x and u and all(type(s) is str and s for s in x+u), "unknown variable name")
    names = {name: i for i, name in enumerate(x + u)}
    require(len(names) == len(x) + len(u), "duplicate variables")
    rhs = obj["rhs"]
    require(isinstance(rhs, dict) and set(rhs) == set(x), "components missing or duplicated")
    fields = []
    for name in x:
        p = []
        for term in vector(rhs[name]):
            require(len(vector(term)) >= 2, "missing coefficient")
            a, b, *mon = term
            require(all(type(s) is str and s in names for s in mon), "unknown variable")
            p.append((F(integer(a), integer(b, 1)), tuple(names[s] for s in mon)))
        fields.append(p)
    return fields, len(u)


def box(data, n):
    result = [Interval(*map(rational, vector(pair, 2))) for pair in vector(data, n)]
    require(all(x.left < x.right for x in result), "box without interior")
    return result


def affine(data, v):
    c = [rational(a) for a in vector(data, len(v)+1)]
    return sum((Interval.point(a)*b for a, b in zip(c[1:], v)), Interval.point(c[0]))


def scaled_pieces(pieces, v, m):
    result = []
    for piece in pieces:
        time = affine(piece["time"], v)
        require(time.left > 0, "time must be positive on the entire cube")
        controls = [affine(c, v) for c in vector(piece["controls"], m)]
        result.append((time, controls))
    return result


def bounds(fields, R, scaled):
    """Bounds for the rescaled field and the row sums of its state derivative."""
    B, L = 1, 1
    n = len(fields)
    for time, controls in scaled:
        sizes = [F(R)]*n + [c.magnitude for c in controls]
        for p in fields:
            row, derivative = F(0), F(0)
            for a, mon in p:
                cap = time.magnitude*abs(a)*prod(sizes[i] for i in mon)
                row += cap
                derivative += cap * sum(i < n for i in mon)/R
            B, L = max(B, ceil(row)), max(L, ceil(derivative))
    return B, L


def evaluate(poly, values):
    result = Interval.point(F(0))
    for c, mon in poly:
        term = Interval.point(c)
        for i in mon:
            term = term*values[i]
        result = result + term
    return result


def verify_chart(fields, m, data):
    n = len(fields)
    start, end = box(data["start"], n), box(data["end"], n)
    rho = rational(data["rho"])
    require(rho > 0, "nonpositive rho")
    R = integer(data["R"], 2)
    N = integer(data["N"], 1)
    scale = 1 << integer(data["bits"], 0)
    pieces = vector(data["pieces"])
    require(pieces, "empty list of controls")
    cube = [Interval(F(-1), F(1))]*n
    B, L = bounds(fields, R, scaled_pieces(pieces, cube, m))
    exponent = len(pieces)*L
    require(exponent < N.bit_length(), "Euler error bound is at least one")
    err = F(B * 3**exponent, N)
    require(err < 1, "Euler error bound is at least one")
    grids_x = [integer(x, 1) for x in vector(data["grid_x"], n)]
    grids_v = [integer(x, 1) for x in vector(data["grid_v"], n)]
    partitions = [I.split(g) for I, g in zip(start + cube, grids_x + grids_v)]
    h = Interval.point(F(1, N))
    for cell in product(*partitions):
        z, v = list(cell[:n]), cell[n:]
        require(all(q.magnitude < R-1 for q in z), "initial vertex outside margin")
        for time, controls in scaled_pieces(pieces, v, m):
            step = h*time
            for _ in range(N):
                values = z + controls
                z = [(zi + step*evaluate(p, values)).outward(scale)
                     for zi, p in zip(z, fields)]
                require(all(q.magnitude < R-1 for q in z), "Euler vertex outside margin")
        # The target y occurs only once, in the final subtraction. No
        # subdivision of the target box is needed.
        error = max((zi - yi - Interval.point(rho)*vi).magnitude
                    for zi, yi, vi in zip(z, end, v))
        require(error + err < rho, "insufficient strict endpoint margin")
    return start+end


def add_clock(fields):
    """Insert θ immediately after the ordinary states and before all controls."""
    n = len(fields)
    shifted = [[(c, tuple(i if i < n else i+1 for i in mon)) for c, mon in row]
               for row in fields]
    return shifted + [[(F(1), ())]]


def covers(products, j, *, prescribed=False):
    """Check all faces as well as the intervals cut out by the endpoints."""
    if not products:
        return False
    dimension = len(products[0])
    target = [(F(-j), F(j))]*dimension
    if prescribed:
        require(j >= 1 and dimension >= 4 and dimension % 2 == 0, "invalid clock box")
        # Each chart certifies an open neighborhood also in the initial
        # clock. Only the slice θ_start = 0 must be covered.
        target[dimension//2 - 1] = (F(0), F(0))
        target[-1] = (F(1, j), F(j))
    samples = []
    for (lo, hi), axis in zip(target, zip(*products, strict=True), strict=True):
        cuts = {lo, hi}
        for b in axis:
            cuts.update(q for q in (b.left, b.right) if lo <= q <= hi)
        ordered = sorted(cuts)
        samples.append(ordered + [(a+b)/2 for a, b in zip(ordered, ordered[1:])])
    for sample in product(*samples):
        if not any(all(b.left < t < b.right for t, b in zip(sample, cell))
                   for cell in products):
            return False
    return True


def verify(obj, j, family, *, prescribed=False):
    """Return (accepted, explanation). Input data are finite JSON objects."""
    try:
        integer(j, 1 if prescribed else 0)
        fields, m = decode_system(obj)
        n = len(fields)
        if prescribed:
            fields = add_clock(fields)
        require(vector(family), "no certificates")
        products = [verify_chart(fields, m, chart) for chart in family]
        require(covers(products, j, prescribed=prescribed),
                "interiors do not cover the requested box")
    except (ValueError, KeyError, TypeError, IndexError) as exc:
        return False, str(exc)
    message = f"all ordered pairs in [-{j},{j}]^{n} admit exact steering"
    if prescribed:
        message += f" at every time in [{F(1, j)},{j}]"
    return True, message


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("system", type=Path)
    parser.add_argument("j", type=int)
    parser.add_argument("family", type=Path)
    parser.add_argument("--prescribed", action="store_true",
                        help="augment by a clock and certify every time in [1/j,j], j>=1")
    args = parser.parse_args()
    system = json.loads(args.system.read_text(encoding="utf-8"))
    family = json.loads(args.family.read_text(encoding="utf-8"))
    ok, reason = verify(system, args.j, family, prescribed=args.prescribed)
    print("ACCEPT" if ok else "REJECT", reason)
    raise SystemExit(0 if ok else 1)
