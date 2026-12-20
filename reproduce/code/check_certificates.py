"""Exercise strict margins, interval rounding, and open-cover boundaries."""
from copy import deepcopy
from fractions import Fraction as F
from pathlib import Path
import json

from certificate import Interval, add_clock, bounds, covers, decode_system, scaled_pieces, verify

ROOT = Path(__file__).resolve().parent / "certificates"
SYSTEM = json.loads((ROOT / "cubic.json").read_text(encoding="utf-8"))
FAMILY = json.loads((ROOT / "unit.json").read_text(encoding="utf-8"))
count = 0


def expect(obj, family, accepted, reason="", j=1, *, prescribed=False):
    global count
    actual, detail = verify(obj, j, family, prescribed=prescribed)
    if actual != accepted or reason not in detail:
        raise AssertionError(f"expected {accepted} / {reason}, got {actual} / {detail}")
    count += 1


def changed(**values):
    family = deepcopy(FAMILY)
    family[0].update(values)
    return family


def test():
    expect(SYSTEM, FAMILY, True)
    expect(SYSTEM, FAMILY, False, "cover", j=2)
    expect(SYSTEM, FAMILY, True, j=0)
    expect(SYSTEM, changed(N=27), False, "Euler error")
    expect(SYSTEM, changed(R=10), False, "vertex")
    expect(SYSTEM, changed(grid_v=[1]), False, "endpoint")
    expect(SYSTEM, changed(bits=0), False, "vertex")
    expect(SYSTEM, changed(rho=[1, 2]), False, "endpoint")
    expect(SYSTEM, changed(pieces=[{"time": [1, 1], "controls": [[0, 1]]}]),
           False, "time must be positive")
    expect(SYSTEM, changed(pieces=[{"time": [1, -2], "controls": [[0, 1]]}]),
           False, "time must be positive")
    expect(SYSTEM, [], False, "no certificates")
    expect(SYSTEM, changed(rho=[1, 0]), False, "integer")
    expect(SYSTEM, changed(rho=8.0), False)
    expect(SYSTEM, changed(bits=True), False, "integer")
    expect(SYSTEM, changed(grid_x=[2, 1]), False, "dimension")
    expect(dict(SYSTEM, rhs={"x": [[1, 1, "z"]]}), FAMILY, False, "unknown")
    expect(dict(SYSTEM, rhs={"x": []}), FAMILY, False, "endpoint")
    expect(dict(SYSTEM, rhs={"x": [[1, 1, "x", "x"]]}), FAMILY, False, "Euler error")
    # Removing exactly the face x=0 destroys coverage by the interiors.
    separated = changed(start=[[-2, 0]]) + changed(start=[[0, 2]])
    overlapping = changed(start=[[-2, [1, 8]]]) + changed(start=[[[-1, 8], 2]])
    expect(SYSTEM, separated, False, "cover")
    expect(SYSTEM, overlapping, True)
    # A two-piece word with time varying affinely in the free parameter.
    controls = [{"time": [1, [1, 2]], "controls": [[8, 0]]},
                {"time": [1, [-1, 2]], "controls": [[-8, 0]]}]
    integrator = dict(SYSTEM, rhs={"x": [[1, 1, "u"]]})
    expect(integrator, changed(pieces=controls, grid_v=[8], N=120, R=17), True)

    # Nonlinear state dependence and rational coefficients in two dimensions.
    nonlinear = {"states": ["x", "y"], "inputs": ["u", "v"],
                 "rhs": {"x": [[8, 1, "u"]], "y": [[8, 1, "v"], [1, 100, "x", "x"]]}}
    box = [[[-11, 10], [11, 10]]]*2
    pieces = [{"time": [1, 0, 0], "controls": [[0, 1, 0], [0, 0, 1]]}]
    family = changed(pieces=pieces, start=box, end=box, grid_x=[1, 1],
                     grid_v=[8, 8], N=60, R=14)
    expect(nonlinear, family, True)
    fields, m = decode_system(nonlinear)
    units = [Interval(F(-1), F(1))]*2
    if bounds(fields, 14, scaled_pieces(pieces, units, m)) != (10, 1):
        raise AssertionError("invalid bounds for a quadratic component")
    if covers([[Interval(F(-1), F(1))]], 1):
        raise AssertionError("boundary points omitted")
    if Interval(F(-2, 3), F(2, 3)).outward(8) != Interval(F(-3, 4), F(3, 4)):
        raise AssertionError("inward rounding")

    # Timed certificates use one extra state and one extra parameter.
    integrator = json.loads((ROOT / "integrator.json").read_text(encoding="utf-8"))
    timed = json.loads((ROOT / "timed.json").read_text(encoding="utf-8"))
    expect(integrator, timed, True, "[1/2,2]", j=2, prescribed=True)
    expect(integrator, timed, False, "integer", j=0, prescribed=True)
    expect(integrator, timed, False, "dimension", j=2)
    fixed = deepcopy(timed)
    fixed[0]["pieces"][1]["time"][-1] = 0
    expect(integrator, fixed, False, "endpoint", j=2, prescribed=True)
    # A state keeps its index, every control index moves up by one.
    if add_clock([[(F(3), (0, 1, 2, 2))]]) != [[(F(3), (0, 2, 3, 3))], [(F(1), ())]]:
        raise AssertionError("clock insertion changed the wrong variables")
    space = Interval(F(-3), F(3))
    zero = Interval(F(-1), F(1))
    time = Interval(F(1, 4), F(3))
    def slice_covered(start, end):
        return covers([[space, start, space, end]], 2, prescribed=True)
    if (not slice_covered(zero, time)
            or slice_covered(Interval(F(0), F(1)), time)
            or slice_covered(zero, Interval(F(1, 2), F(3)))
            or slice_covered(zero, Interval(F(1, 4), F(2)))):
        raise AssertionError("incorrect clock slice or missing time boundary")
    print(f"OK  {count} certificate tests, derivative bounds, faces, clock and outward rounding")


if __name__ == "__main__":
    test()
