module

public import Mathlib.Computability.Halting
public import Mathlib.Computability.Reduce
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Exact published Theorem 1.3, doi:10.5281/zenodo.25468168.
The eight claims classify exact steering and its failure for both free
and prescribed time, first for general valid rational polynomial codes,
and then for one common fixed state dimension with integer quadratic
drift and a scalar additive input in the final coordinate. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Denumerable
namespace GC.Arithmetic

def Pi2 (P : ℕ → Prop) : Prop :=
  ∃ R : ℕ × ℕ × ℕ → Prop, ComputablePred R ∧ ∀ e, P e ↔ ∀ i, ∃ j, R (e,i,j)
def Sigma2 (P : ℕ → Prop) : Prop := Pi2 (fun e => ¬P e)
def Complete (C : (ℕ → Prop) → Prop) (P : ℕ → Prop) : Prop :=
  C P ∧ ∀ Q, C Q → Q ≤₀ P

end GC.Arithmetic

namespace GC

abbrev Vec (n : ℕ) := Fin n → ℝ

def lastSystem {k : ℕ} (g : Vec (k+1) → Vec (k+1)) (u : ℝ) (x : Vec (k+1)) :=
  g x + u • Pi.single (Fin.last k) (1:ℝ)

-- Use the public source's original universe parameter names, since Comparator
-- compares exported constant metadata along with the expressions.
section
universe u_3 u_2
abbrev Word (U : Type u_3) := List (U × ℝ)

def duration {U : Type u_2} : Word U → ℝ
  | [] => 0
  | (_,d) :: w => d + duration w
end

universe u_1 u_2
variable {U : Type u_1} {E : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Compile this matcher separately from duration's identical pattern shape.
-- The registered proof defines these in separate modules, so it uses distinct
-- matcher names. This option changes code generation, not the declaration.
set_option bootstrap.genMatcherCode false in
/-- Values at the finitely many switches do not affect the a.e. equation. -/
def Plays (u : ℝ → U) (a : ℝ) : Word U → Prop
  | [] => True
  | (v,d) :: w => 0 < d ∧ (∀ t ∈ Ioo a (a+d), u t = v) ∧ Plays u (a+d) w

def AEFlow (F : U → E → E) (u : ℝ → U) (γ : ℝ → E) (a b : ℝ) :=
  ∀ᵐ t : ℝ, t ∈ Icc a b → HasDerivAt γ (F (u t) (γ t)) t

def Trajectory (F : U → E → E) (p : E) (T : ℝ) (q : E) :=
  ∃ (w : Word U) (u : ℝ → U) (γ : ℝ → E), duration w = T ∧ Plays u 0 w ∧
    γ 0 = p ∧ γ T = q ∧ AbsolutelyContinuousOnInterval γ 0 T ∧ AEFlow F u γ 0 T

end GC

namespace GC.Target

abbrev Term := ℤ × ℕ × List ℕ × List ℕ
abbrev System := ℕ × ℕ × List (List Term)
abbrev ZTerm := ℤ × List ℕ
abbrev Drift := List (List ZTerm)

def valid (s : System) :=
  0 < s.1 ∧ 0 < s.2.1 ∧ s.2.2.length = s.1 ∧
    ∀ row ∈ s.2.2, ∀ t ∈ row, 0 < t.2.1 ∧
      (∀ i ∈ t.2.2.1, i < s.1) ∧ ∀ i ∈ t.2.2.2, i < s.2.1

def validDrift (n : ℕ) (s : Drift) :=
  s.length = n ∧ ∀ row ∈ s, ∀ t ∈ row, t.2.length ≤ 2 ∧ ∀ i ∈ t.2, i < n

def inputOK (e : ℕ) := valid (ofNat System e)
def driftOK (n e : ℕ) := validDrift n (ofNat Drift e)

def factors {n : ℕ} (x : Vec n) (l : List ℕ) :=
  (l.map fun i => if hi : i < n then x ⟨i,hi⟩ else 0).prod

def field (s : System) (u : Vec s.2.1) (x : Vec s.1) : Vec s.1 :=
  fun i => ((s.2.2.getD i.val []).map fun t =>
    (t.1 : ℝ) / t.2.1 * factors x t.2.2.1 * factors u t.2.2.2).sum

def value {n : ℕ} (x : Vec n) (t : ZTerm) : ℝ := (t.1:ℝ) * factors x t.2

def drift (n : ℕ) (s : Drift) (x : Vec n) : Vec n :=
  fun i => ((s.getD i.val []).map (value x)).sum

def restricted (k e : ℕ) := lastSystem (drift (k+1) (ofNat Drift e))

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def FreeAC (F : U → E → E) := ∀ p q, ∃ T ≥ 0, Trajectory F p T q
def TimedAC (F : U → E → E) := ∀ p q, ∀ T > 0, Trajectory F p T q
end GC.Target

namespace GC
open Arithmetic Target
theorem Palomar.theorem_1_3 :
    Complete Pi2 (fun e => inputOK e ∧ FreeAC (field (ofNat System e))) ∧
    Complete Sigma2 (fun e => inputOK e ∧ ¬FreeAC (field (ofNat System e))) ∧
    Complete Pi2 (fun e => inputOK e ∧ TimedAC (field (ofNat System e))) ∧
    Complete Sigma2 (fun e => inputOK e ∧ ¬TimedAC (field (ofNat System e))) ∧
    ∃ k : ℕ, 0 < k+1 ∧
      Complete Pi2 (fun e => driftOK (k+1) e ∧ FreeAC (restricted k e)) ∧
      Complete Sigma2 (fun e => driftOK (k+1) e ∧ ¬FreeAC (restricted k e)) ∧
      Complete Pi2 (fun e => driftOK (k+1) e ∧ TimedAC (restricted k e)) ∧
      Complete Sigma2 (fun e => driftOK (k+1) e ∧ ¬TimedAC (restricted k e)) := by
  sorry
end GC
