"""Cross-check the frozen signed examples against the Lean definitions.

Generate real polynomial identities, then ask Lean to prove them for
arbitrary real states and controls. Python only reads the frozen examples,
calls the frozen compiler and prints the resulting formulas. No samples
of a flow or real-number approximations are used.
"""
from hashlib import sha256
from pathlib import Path
import json
import os
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT.parent
CODE = PAPER / "reproduce/code"
EXAMPLES = (
    ("negative-projection.json", "parabola 1"),
    ("examples/unbounded.json", "parabola (-1)"),
    ("examples/bounded.json", "line"),
    ("examples/empty.json", "noPoint"),
)
HEADER = """import Bridge.SignedExamples

open GC.Test GC.SignedExamples
open GC.Test.Height
namespace FrozenChecks

set_option maxHeartbeats 5000000

theorem K_known (A : Family 2 1) (r : ℝ) (hl : 1 ≤ r) (hm : mass A 0 = r) :
    K A = 100*r := by
  unfold K
  congr 1
  apply le_antisymm
  · apply Finset.max'_le
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hl
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
    rw [Subsingleton.elim j 0,hm]
  · exact hm.ge.trans (mass_le A 0)

/-- Difference between two choices of factors in (A.5).
This is the Python field minus the Lean field on the six zeta rows. -/
noncomputable def grouping (x : Point 2) (w : Input 2) (ρ : Rho 1) : Zeta 2 :=
  (![13*x 1^2 + 2*(ρ.1 + ρ.2.1)*w.1.1 0,
      -13*x 1*x 0 + 2*ρ.1*w.1.1 1, 2*ρ.1*w.1.1 2],
   ![-2*(ρ.1 + ρ.2.1)*x 0, -2*ρ.1*x 1, -2*ρ.1*x 2])

theorem grouping_zero (x : Point 2) (w : Input 2) (ρ : Rho 1) :
    zetaDot (grouping x w ρ) (x,w.1.1) = 0 := by
  simp [zetaDot,dot,grouping,Fin.sum_univ_succ]
  ring

#print axioms grouping_zero

section
open GC.Rotations
variable {p : ℕ} (y : Planes p) (α : ℝ) (j : Fin p)
theorem re_shift :
    ((y - α • center p) j).re = (y j).re := by
  simp [center]
theorem im_shift :
    ((y - α • center p) j).im = (y j).im - α/freq j := by
  simp [center,div_eq_mul_inv]
  exact .inl (mul_inv_cancel_left₀ (freq_pos j).ne' _)
theorem re_rot :
    (α • omega p (y - α • center p) j).re = -α*freq j*((y j).im - α/freq j) := by
  simp only [omega_apply,Complex.smul_re,smul_eq_mul,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,re_shift,im_shift]
  ring
theorem im_rot :
    (α • omega p (y - α • center p) j).im = α*freq j*(y j).re := by
  simp only [omega_apply,Complex.smul_im,smul_eq_mul,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,re_shift,im_shift]
  ring
end

#print axioms re_shift
#print axioms im_shift
#print axioms re_rot
#print axioms im_rot
"""


def check_frozen():
    sums = PAPER / "SHA256SUMS"
    if sha256(sums.read_bytes()).hexdigest() != "ee3b49e0ea9fb7d2b9bd1fbc04db968c0946383eda26fdcfc6fd00542203c52d":
        raise SystemExit("Wrong frozen manifest")
    for line in sums.read_text().splitlines():
        digest, name = line.split(None, 1)
        if sha256((PAPER / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Wrong frozen file {name}")


def vector(entries):
    return "![" + ", ".join(map(str, entries)) + "]"


def polynomial(terms, names):
    expanded = []
    for num, den, *indices in terms:
        if type(num) is not int or type(den) is not int or den <= 0:
            raise ValueError("Unexpected coefficient")
        coefficient = f"({num})" if den == 1 else f"({num}/{den} : ℝ)"
        expanded.append(" * ".join([coefficient, *(names[i] for i in indices)]))
    return " +\n      ".join(expanded) or "0"


def control(v):
    return ([f"({v}.1.1 {i})" for i in range(3)] +
            [f"({v}.1.2 ({i//2},{'false' if i%2 else 'true'}))" for i in range(6)] +
            [f"{v}.2.1"] + [f"({v}.2.2 {i})" for i in range(3)])


def rho(v):
    return [f"{v}.1", f"{v}.2.1", f"({v}.2.2 0)"]


def zeta(v):
    return [f"({v}.{b} {i})" for b in (1, 2) for i in range(3)]


def affine_equations(affine, old):
    """Compare all 32 rows with the six documented regrouping terms."""
    names = {i: v for i, v in old.items() if i != "H"}
    names["h2"] = "h"
    for name, block in [("rho", rho("ρ")), ("zeta", zeta("ζ")),
                        ("nu", control("ν")), ("mu", rho("μ")), ("kappa", zeta("κ"))]:
        names.update({f"{name}_{i}": v for i, v in enumerate(block)})
    if set(names) != set(affine["states"] + affine["inputs"]):
        raise ValueError("Unexpected affine names")
    state = [f"(F.1.1.1.1.1 {i})" for i in range(3)]
    state += [f"(F.1.1.1.1.2 ({i//2},{'false' if i%2 else 'true'}))" for i in range(6)]
    state += control("F.1.1.2") + rho("F.1.2")
    state += [f"{a} + {b}" for a, b in zip(zeta("F.2"), zeta("(grouping x w ρ)"), strict=True)]
    state += ["F.1.1.1.2"]
    original = ["x_0", "x_1", "x_2"] + [f"z_{i}" for i in range(6)]
    outputs = original
    outputs += [f"u_{i}" for i in range(3)] + [f"v_{i}" for i in range(6)]
    outputs += ["b"] + [f"Y_{i}" for i in range(3)]
    outputs += [f"rho_{i}" for i in range(3)] + [f"zeta_{i}" for i in range(6)] + ["h2"]
    if affine["states"] != outputs or len(outputs) != 32 or len(affine["inputs"]) != 22:
        raise ValueError("Unexpected affine dimension or order")
    return " ∧\n    ".join(f"{v} = {polynomial(affine['rhs'][name], names)}"
                         for name, v in zip(outputs, state, strict=True))


def identity(n, tag, matrix, system, affine, K):
    rhs = system["rhs"]
    if len(system["states"]) != 10 or len(system["inputs"]) != 13 or len(rhs) != 10:
        raise ValueError("Unexpected dimensions")
    constants = [[matrix.get((i, j), 0) for j in range(3)] for i in range(3)]
    dense = vector(vector(row) for row in constants)
    r = max(1, sum(map(abs, matrix.values())))
    names = {"H": "h", "b": "w.2.1"}
    for i in range(3):
        for name, expr in [("x", "x"), ("u", "w.1.1"), ("Y", "w.2.2")]:
            names[f"{name}_{i}"] = f"({expr} {i})"
    for j in range(6):
        for name, expr in [("z", "z"), ("v", "w.1.2")]:
            names[f"{name}_{j}"] = f"({expr} ({j//2},{'false' if j%2 else 'true'}))"
    if set(names) != set(system["states"] + system["inputs"]):
        raise ValueError("Unexpected state or input names")
    height = polynomial(rhs["H"], names)
    other = []
    field = f"(damped ({tag}) 1 w ((x,z),h))"
    for i in range(3):
        value = polynomial(rhs[f"x_{i}"], names)
        other.append(f"{field}.1.1 {i} = {value}")
    for j in range(6):
        value = polynomial(rhs[f"z_{j}"], names)
        other.append(f"{field}.1.2 ({j//2},{'false' if j%2 else 'true'}) = {value}")
    joined = " ∧\n    ".join(other)
    return f"""
theorem matrix_{n} : ∀ i j : Fin 3, ({tag}) 0 i j = {dense} i j := by
  decide

theorem constant_{n} : K ({tag}) = {K} := by
  rw [K_known ({tag}) {r} (by norm_num) (by norm_num [mass,{tag.split()[0]},Fin.sum_univ_succ])]
  norm_num

theorem base_{n} (x : Point 2) (z : Planar 2) (h : ℝ) (w : Input 2) :
    {joined} := by
  simp only [damped,planarField,ite_true,Bool.false_eq_true,ite_false]
  repeat' first | constructor | ring

theorem height_{n} (x : Point 2) (h : ℝ) (w : Input 2) :
    heightField ({tag}) 1 x h w.1.2 w.2.1 w.2.2 =
      {height} := by
  simp only [heightField,W,loss,constant_{n},R_sq]
  norm_num [size,form,{tag.split()[0]},Fin.sum_univ_succ,Fintype.sum_prod_type,Fintype.sum_bool]
  ring

theorem pullback_{n} (x : Point 2) (h₂ : ℝ) (w : Input 2) (ρ : Rho 1) (ζ : Zeta 2)
    (ν : Input 2) (μ : Rho 1) (κ : Zeta 2) :
    let h := h₂ + rhoDot ρ (right ({tag}) x w.2.2) + zetaDot ζ (x,w.1.1)
    newHeight ({tag}) 1 x h₂ w ζ ν κ +
      (rhoDot (left ({tag}) 1 x w + μ) (right ({tag}) x w.2.2) +
       rhoDot ρ (dRight ({tag}) x w.2.2 w.1.1 ν.2.2)) +
      (zetaDot (cubic ({tag}) 1 x w ρ ν μ + κ) (x,w.1.1) +
       zetaDot ζ (w.1.1,ν.1.1)) =
      {height} := by
  intro h
  rw [GC.Test.Height.identity]
  exact height_{n} x h w

theorem affine_{n} (x : Point 2) (z : Planar 2) (h : ℝ) (w : Input 2)
    (ρ : Rho 1) (ζ : Zeta 2) (ν : Input 2) (μ : Rho 1) (κ : Zeta 2) :
    let F := GC.Test.Height.system ({tag}) 1 ((ν,μ),κ) (((((x,z),h),w),ρ),ζ)
    {affine_equations(affine, names)} := by
  dsimp only [GC.Test.Height.system]
  refine ⟨{", ".join("?_" for _ in range(32))}⟩
  all_goals
    norm_num [planarField,newHeight,low,zetaDot,dot,left,cubic,row,form,
      grouping,constant_{n},{tag.split()[0]},size,Fin.sum_univ_succ,Fintype.sum_prod_type,
      Fintype.sum_bool]
  all_goals ring
"""


def conjunction(rows):
    return " ∧\n    ".join(rows)


def placeholders(rows):
    return "⟨" + ", ".join("?_" for _ in rows) + "⟩"


def component(block, i):
    return f"(({block} {i//2}).{'im' if i%2 else 're'})"


def check_cut():
    rows = [f"GC.cut (show 22 ≤ 11*2 by decide) v {i} = {component('v', i)}"
            for i in range(22)]
    return f"""
theorem cut_order (v : GC.Rotations.Planes 11) :
    {conjunction(rows)} := by
  refine {placeholders(rows)}
  all_goals rfl

#print axioms cut_order
"""


def rotation(n, affine, scalar):
    """Check (A.8) in the named order of the frozen intermediate inputs."""
    planes = [f"plane_{i}" for i in range(22)]
    if scalar["states"] != affine["states"] + planes + ["alpha"] or scalar["inputs"] != ["input"]:
        raise ValueError("Unexpected scalar stage coordinates")
    names = {k: f"(X {i})" for i, k in enumerate(affine["states"])}
    shifted = names.copy()
    for i, name in enumerate(affine["inputs"]):
        shifted[name] = component("V", i)
    for i, name in enumerate(planes):
        names[name] = component("y", i)
    names["alpha"], names["input"] = "α", "a"
    right = {k: polynomial(affine["rhs"][k], shifted) for k in affine["states"]}
    for i, name in enumerate(planes):
        right[name] = component("W", i)
    right["alpha"] = "a"
    rows = [f"{polynomial(scalar['rhs'][k], names)} = {v}" for k, v in right.items()]
    return f"""
theorem scalar_{n} (X : GC.Vec 32) (y : GC.Rotations.Planes 11) (α a : ℝ) :
    let V := y - α • GC.Rotations.center 11
    let W := fun j => α • GC.Rotations.omega 11 V j
    {conjunction(rows)} := by
  dsimp only
  refine {placeholders(rows)}
  all_goals try simp only [re_rot,im_rot,re_shift,im_shift]
  all_goals norm_num [GC.Rotations.freq]
  all_goals ring_nf
  all_goals simp
"""


def normalization(n, scalar, integer, scale, factor):
    """Check h₂ ↦ 2+h₂/L, time dilation and preservation of the input coefficient."""
    if (set(integer["states"]) != set(scalar["states"]) - {"h2"} | {"height"} or
            integer["states"][-1] != "alpha" or integer["inputs"] != ["input"] or
            len(integer["states"]) != 55 or scale <= 0 or factor <= 0):
        raise ValueError("Unexpected normalization")
    for k, terms in integer["rhs"].items():
        for num, den, *mon in terms:
            if den != 1 or len(mon) > 2 or ("input" in mon and k != "alpha"):
                raise ValueError("Not an integer quadratic drift with last-coordinate input")
    if integer["rhs"]["alpha"] != [[1, 1, "input"]]:
        raise ValueError("Last direction changed")
    old = {k: f"(X {i})" for i, k in enumerate(scalar["states"])}
    new = old.copy()
    old["input"] = f"(a/{factor})"
    new["input"] = "a"
    new["height"] = f"(2 + {new.pop('h2')}/{scale})"
    rows = []
    for k in integer["states"]:
        dst = polynomial(integer["rhs"][k], new)
        src = polynomial(scalar["rhs"]["h2" if k == "height" else k], old)
        mult = f"({factor}/{scale} : ℝ)" if k == "height" else str(factor)
        rows.append(f"{dst} = {mult} * ({src})")
    return f"""
theorem integer_{n} (X : GC.Vec 55) (a : ℝ) :
    {conjunction(rows)} := by
  refine {placeholders(rows)}
  all_goals ring
"""


def proof_text():
    check_frozen()
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(CODE))
    from current import compile_stage, signed_base
    from reduction import homogenize, reduce_degree, single_input
    from h10 import normalize

    source = [HEADER, check_cut()]
    for n, (path, tag) in enumerate(EXAMPLES):
        data = json.loads((CODE / path).read_bytes())
        matrix, = homogenize(data["d"], data["equations"])
        system, K = compile_stage(data, "base")
        encoded = system.encode()
        affine, K2 = compile_stage(data, "affine")
        if K != K2:
            raise ValueError("K changed after adjoining variables")
        middle = affine.encode()
        reduced, correction = reduce_degree(signed_base(data["d"], data["equations"]))
        folded = single_input(reduced)
        normalized, scale, factor = normalize(folded, correction)
        scalar, integer = folded.encode(), normalized.encode()
        stored = PAPER / "reproduce/output/current" / Path(path).name
        if integer != json.loads(stored.read_bytes()):
            raise SystemExit(f"Final system differs from {stored}")
        if path == "examples/unbounded.json":
            expected = PAPER / "reproduce/output/current/unbounded-base.json"
            if encoded != json.loads(expected.read_bytes()):
                raise SystemExit("Base system differs from frozen output")
            expected = PAPER / "reproduce/output/current/unbounded-affine.json"
            if middle != json.loads(expected.read_bytes()):
                raise SystemExit("Affine system differs from frozen output")
            expected = PAPER / "reproduce/output/current/unbounded-scalar.json"
            if scalar != json.loads(expected.read_bytes()):
                raise SystemExit("Scalar system differs from frozen output")
        source.append(f"-- {path}, L = {scale}, time factor = {factor}")
        source.append(identity(n, tag, matrix, encoded, middle, K))
        source.append(rotation(n, middle, scalar))
        source.append(normalization(n, scalar, integer, scale, factor))
    for n in range(len(EXAMPLES)):
        for name in ("matrix", "constant", "base", "height", "pullback", "affine", "scalar", "integer"):
            source.append(f"#print axioms {name}_{n}")
    source.append("end FrozenChecks\n")
    return "\n".join(source)


def check_axioms(src, output):
    targets = re.findall(r"^#print axioms (\S+)", src, re.M)
    deps = re.findall(r"'FrozenChecks\.([^']+)' depends on axioms:\s*\[([^\]]*)\]", output)
    found = [name for name, _ in deps]
    found += re.findall(r"'FrozenChecks\.([^']+)' does not depend on any axioms", output)
    if sorted(targets) != sorted(found) or len(set(found)) != 38:
        raise SystemExit("Incomplete cross-check axiom reports")
    for name, axioms in deps:
        if set(axioms.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
            raise SystemExit(f"Unexpected axiom in {name}")


def main():
    src = proof_text()
    if sys.argv[1:] == ["--emit"]:
        print(src, end="")
        return
    if sys.argv[1:]:
        raise SystemExit("Expected no option or --emit")
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SRC_PATH", None)
    env["TMPDIR"] = str(ROOT / ".scratch")
    env.setdefault("LEAN_NUM_THREADS", "3")
    result = subprocess.run(["lake", "--no-cache", "env", "lean", "--stdin"],
                            cwd=ROOT, env=env, text=True, input=src, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    print(result.stdout, end="")
    result.check_returncode()
    check_axioms(src, result.stdout)
    print("PASS 4 frozen inputs, 36 matrix entries, 4 K values, 40 base rows, 4 height pullbacks")
    print("PASS 128 affine rows with regrouping, 220 scalar rows, 220 normalized rows")


if __name__ == "__main__":
    main()
