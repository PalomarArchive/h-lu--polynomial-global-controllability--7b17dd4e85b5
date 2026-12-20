"""Extra exact checks for Example 4.1 and the singleton time slice in Section 4."""
from fractions import Fraction as Q
from itertools import product
import json
from math import ceil, floor
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

CODE = Path(__file__).resolve().parents[1] / "reproduce" / "code"
DATA = CODE / "certificates"


def require(condition, hint):
    if not condition:
        raise ValueError(hint)


def escape():
    """Recompute both estimates without importing the certificate verifier."""
    R, N, grid, scale = 13, 36, 16, 2**16
    B, L = 10, 1
    require(9 + Q(R*R, 4096) < B and Q(2*R, 4096) < L, "field bounds")
    error = Q(B * 3**L, N)
    acc = Q(R*R, 4096) + Q(N, scale)
    coarse = 2 + 9 + acc, 4 + 1 + 1 + acc + error
    require(coarse == (Q(180909, 16384), Q(337927, 49152)), "coarse estimates")
    require(coarse[0] < R-1 and coarse[1] < 8 and error < 1, "strict margins")
    print(f"Example 4.1  e_N={error}  coarse bounds {coarse[0]} and {coarse[1]}")

    # Compute a separate enclosure for each pair of start and parameter boxes.
    # For x*x use the interval product, even across zero. The input term
    # 8w + w^3 is increasing. At the endpoint subtract 8w by interval arithmetic.
    starts = [(Q(-2), Q(1, 8)), (Q(-1, 8), Q(2))]
    max_abs = Q(2)
    max_error = Q(0)
    for (lo, hi), cell in product(starts, range(grid)):
        a = -1 + Q(2*cell, grid)
        b = a + Q(2, grid)
        for _ in range(N):
            products = [x*y for x, y in product((lo, hi), repeat=2)]
            lo += (min(products)/4096 + 8*a + a**3)/N
            hi += (max(products)/4096 + 8*b + b**3)/N
            lo, hi = Q(floor(lo*scale), scale), Q(ceil(hi*scale), scale)
            max_abs = max(max_abs, -lo, hi)
        max_error = max(max_error, hi+2-8*a, 2+8*b-lo)
    require(max_abs == Q(721679, 65536), "vertex enclosure")
    require(max_error + error == Q(1345837, 196608), "endpoint enclosure")
    require(max_abs < R-1 and max_error + error < 8, "interval margins")
    print(f"2 x {grid} cells, {N} steps  vertex {max_abs}  endpoint + e_N {max_error + error}")


def single_time():
    """The slice for j=1 includes its unique time. A boundary face is insufficient."""
    original = (DATA / "timed.json").read_bytes()
    cases = [("interior", None), ("final boundary", ("end", 1)),
             ("initial boundary", ("start", 0))]
    with TemporaryDirectory() as tmp:
        witness = Path(tmp) / "cover.json"
        for name, edit in cases:
            family = json.loads(original)
            if edit is not None:
                which, value = edit
                family[0][which][-1][0] = value
            witness.write_text(json.dumps(family), encoding="utf-8")
            cmd = [sys.executable, "-B", str(CODE / "certificate.py"),
                   str(DATA / "integrator.json"), "1", str(witness), "--prescribed"]
            run = subprocess.run(cmd, capture_output=True, text=True)
            expected = ((0, "ACCEPT all ordered pairs in [-1,1]^1 admit exact steering "
                            "at every time in [1,1]") if edit is None else
                        (1, "REJECT interiors do not cover the requested box"))
            require((run.returncode, run.stdout.strip()) == expected and not run.stderr,
                    f"{name}: {run.stdout} {run.stderr}")
            print(f"clock j=1, {name}  {run.stdout.strip()}")


if __name__ == "__main__":
    escape()
    single_time()
    print("PASS finite checks")
