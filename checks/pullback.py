"""One exact SymPy check of the quadratic realization with an odd input count."""
from pathlib import Path
import json
import subprocess
import sys
from tempfile import TemporaryDirectory

import sympy as sp

HERE = Path(__file__).resolve().parent
GENERATOR = HERE.parent / "reproduce" / "code" / "current.py"


def require(condition, note):
    if not condition:
        raise ValueError(note)


def equal(lhs, rhs, note):
    difference = sp.expand(lhs - rhs)
    if difference != 0:
        raise ValueError(f"{note}: nonzero residual {difference}")


def norm2(vector):
    return sum(t**2 for t in vector)


def block(prefix, length):
    return tuple(sp.Symbol(f"{prefix}_{j}") for j in range(length))


def generate():
    with TemporaryDirectory() as temp:
        path = Path(temp) / "integer.json"
        cmd = [sys.executable, "-B", str(GENERATOR), str(HERE / "mixed.json"),
               "--stage", "integer", "--output", str(path)]
        result = subprocess.run(cmd, text=True, capture_output=True, check=True)
        require(result.stdout.strip() ==
                "integer  states=58  inputs=1  degree=2  K=600  terms=192",
                result.stdout)
        return json.loads(path.read_text(encoding="utf-8"))


def check():
    # Treat the generator as a separate program. All expressions below
    # are built from the exported integer coefficients or the two equations.
    system = generate()
    names, rows = system["states"], system["rhs"]
    require(len(names) == len(set(names)) == 58 and set(names) == set(rows),
            "state list")
    require(names[0] == "height" and names[-1] == "alpha", "state order")
    require(system["inputs"] == ["input"] and rows["alpha"] == [[1, 1, "input"]],
            "input direction")
    require(sum(map(len, rows.values())) == 192, "term count")
    drift = {}
    for name, terms in rows.items():
        if name == "alpha":
            continue
        total = sp.Integer(0)
        for num, den, *monomial in terms:
            require(type(num) is int and num != 0 and den == 1, "integer drift")
            require(len(monomial) <= 2 and set(monomial) <= set(names), "drift variables")
            total += num * sp.prod(sp.Symbol(v) for v in monomial)
        drift[sp.Symbol(name)] = total

    x, z, u, v, Y = (block("x", 3), block("z", 6), block("u", 3),
                      block("v", 6), block("Y", 3))
    r, t, y = block("rho", 4), block("zeta", 6), block("plane", 24)
    alpha, b, eta = sp.symbols("alpha b height")
    require(set(drift) == set(x+z+u+v+Y+r+t+y+(b, eta)), "state variables")
    scale = drift[x[0]].coeff(u[0])
    require(scale == 72747675, "positive time factor")
    field = {k: value/scale for k, value in drift.items()}

    # Twelve rotating planes define 24 coordinates. Only the first 23
    # enter the preceding 33-state system. The last plane still rotates.
    control = []
    for j in range(12):
        odd = 2*j+1
        a, c = y[2*j:2*j+2]
        equal(field[a], alpha**2 - odd*alpha*c, a)
        equal(field[c], odd*alpha*a, c)
        control.extend([a, c-alpha/odd])
    control = control[:23]
    for var, value in zip(u+v+(b,)+Y, control[:13], strict=True):
        equal(field[var], value, var)
    for j in range(3):
        equal(field[x[j]], u[j], x[j])
        a, c = z[2*j:2*j+2]
        equal(field[a], -a-u[j]*c+b**2+v[2*j], a)
        equal(field[c], -c+u[j]*a+v[2*j+1], c)

    # Mixed terms of the homogenized equations use the upper triangle.
    A = 1 + 100 * max(2+3+1, 1+1)
    Q = (2*x[1]*Y[2]-3*x[0]*Y[2]+x[0]*Y[0], -x[0]*Y[1]-x[2]*Y[2])
    first = (-A**2*norm2(x)-b**2-4*norm2(v), -x[1]**2, -Q[0], -Q[1])
    second = (norm2(x), x[0]**2, *Q)
    for j, name in enumerate(r):
        equal(field[name], first[j]+control[13+j], name)
    for j, name in enumerate(t):
        equal(field[name].diff(y[17+j]), 1, name)

    # Restore the original height H and differentiate it along the
    # exported field. This tests both triangular height substitutions
    # together, including the effects of all six zeta equations.
    correction = sum(var*factor for var, factor in zip(r+t, second+x+u, strict=True))
    bound = 1 + 6 + sum(abs(c) for c in sp.Poly(correction).coeffs())
    require(bound == 25, "height normalization")
    height = bound*(eta-2) + correction
    derivative = sum(height.diff(var)*field[var] for var in height.free_symbols)
    loss = (b-A*(1+norm2(x)))**2 + norm2(a-b*c for a, c in zip(Y, x, strict=True)) + norm2(Q)
    forcing = (x[1]**2*(x[0]-6)*(7-x[0])-loss-1-3*b**2-sum(v[::2])
               - 4*norm2(x)*norm2(v))
    equal(derivative+height, forcing, "original height equation")
    print(f"SymPy {sp.__version__}  n=33  m=23  p=12  states={len(names)}  terms=192")
    print(f"K={A-1}  L_*={bound}  time factor={scale}")
    print("PASS integer drift, input direction, integrators, rotations and height pullback")


if __name__ == "__main__":
    check()
