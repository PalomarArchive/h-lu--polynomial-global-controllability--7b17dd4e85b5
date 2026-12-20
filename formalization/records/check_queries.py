"""Exercise the standalone box verifier, including all four exit codes."""
import os
import subprocess

from check_records import ROOT, require


CASES = [
    ("scalar 1 timed 1 1 163686436", 0),
    ("scalar 1 timed 1 1 short 25 10 1 1", 0),
    ("scalar 1 free 1 1 163686436", 0),
    ("general timed 100907449936048901 1 short 25 10 1 1", 0),
    ("general free 100907449936048901 1 163686436", 0),
    ("scalar 1 timed 1 2 163686436", 1),
    ("scalar 1 timed 1 0 cover 0", 1),
    ("general free 0 0 0", 2),
    ("scalar 2 free 1 1 163686436", 2),
    ("scalar 0 timed 1 1 163686436", 64),
    ("scalar 1 timed 1 -1 163686436", 64),
]
EXPECTED = {0: "ACCEPTED", 1: "REJECTED", 2: "INVALID", 64: "Usage"}


def main():
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SRC_PATH", None)
    env.setdefault("LEAN_NUM_THREADS", "3")
    outputs = []
    for args, rc in CASES:
        cmd = ["lake", "--no-cache", "env", "lean", "--run", "records/Query.lean", *args.split()]
        print("$", " ".join(cmd), flush=True)
        p = subprocess.run(cmd, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, text=True)
        print(p.stdout, end="")
        print("exit", p.returncode, flush=True)
        require(p.returncode == rc and EXPECTED[rc] in p.stdout, f"Wrong result for {args}")
        require("error:" not in p.stdout and "warning:" not in p.stdout, "Lean reported diagnostics")
        outputs.append(p.stdout)
    require(outputs[0] == outputs[1] and "J=2  time=[1/2,2]  a=163686436" in outputs[0],
            "Short certificate encoding mismatch")
    require("J=3  time=[1/3,3]" in outputs[5] and "a=2\n" in outputs[6],
            "Radius or cover tag mismatch")
    print("PASS", len(CASES), "command-line checks")


if __name__ == "__main__":
    main()
