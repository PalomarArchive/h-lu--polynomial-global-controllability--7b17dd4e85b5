import Bridge

/-!
A separate client of the proof. Everything in the statement, including the
two parsers, is expressed using Lean and Mathlib. Only the proofs after
the statement refer to the project's definitions. Coordinate indices
are zero based. Each occurrence in a list represents one factor.
-/
noncomputable section
open Set MeasureTheory Denumerable
namespace PaperCheck

abbrev State (n : ℕ) := Fin n → ℝ
abbrev General := ℕ × ℕ × List (List (ℤ × ℕ × List ℕ × List ℕ))
abbrev Drift := List (List (ℤ × List ℕ))

def valid (e : ℕ) :=
  let s := ofNat General e
  0 < s.1 ∧ 0 < s.2.1 ∧ s.2.2.length = s.1 ∧
    ∀ row ∈ s.2.2, ∀ t ∈ row, 0 < t.2.1 ∧
      (∀ i ∈ t.2.2.1, i < s.1) ∧ ∀ i ∈ t.2.2.2, i < s.2.1

def validDrift (n e : ℕ) :=
  let g := ofNat Drift e
  g.length = n ∧ ∀ row ∈ g, ∀ t ∈ row, t.2.length ≤ 2 ∧ ∀ i ∈ t.2, i < n

def monomial {n : ℕ} (x : State n) (indices : List ℕ) : ℝ :=
  (indices.map fun i => if h : i < n then x ⟨i,h⟩ else 0).prod

def general (e : ℕ) (u : State (ofNat General e).2.1) (x : State (ofNat General e).1) :
    State (ofNat General e).1 :=
  fun i => (((ofNat General e).2.2.getD i.val []).map fun t =>
    (t.1 : ℝ) / t.2.1 * monomial x t.2.2.1 * monomial u t.2.2.2).sum

def scalar (n e : ℕ) (u : ℝ) (x : State n) : State n :=
  fun i => (((ofNat Drift e).getD i.val []).map fun t =>
    (t.1 : ℝ) * monomial x t.2).sum + if i.val + 1 = n then u else 0

variable {n : ℕ} {U : Type}

/-- Empty at time zero. Every nonempty interval has strictly positive length. -/
def control (u : ℝ → U) (T : ℝ) :=
  ∃ (k : ℕ) (τ : Fin (k+1) → ℝ) (v : Fin k → U),
    τ 0 = 0 ∧ τ (Fin.last k) = T ∧ StrictMono τ ∧
    ∀ (i : Fin k) (t : ℝ),
      (t ∈ Ico (τ i.castSucc) (τ i.succ) ∨ (t = T ∧ i.succ = Fin.last k)) → u t = v i

def reaches (F : U → State n → State n) (p : State n) (T : ℝ) (q : State n) :=
  ∃ (u : ℝ → U) (γ : ℝ → State n), control u T ∧ γ 0 = p ∧ γ T = q ∧
    AbsolutelyContinuousOnInterval γ 0 T ∧
    ∀ᵐ t : ℝ ∂volume.restrict (Icc 0 T), HasDerivAt γ (F (u t) (γ t)) t

def free (F : U → State n → State n) := ∀ p q, ∃ T ≥ 0, reaches F p T q
def timed (F : U → State n → State n) := ∀ p q, ∀ T > 0, reaches F p T q

def piTwo (A : ℕ → Prop) :=
  ∃ R : ℕ × ℕ × ℕ → Prop, ComputablePred R ∧ ∀ e, A e ↔ ∀ i, ∃ a, R (e,i,a)
def sigmaTwo (A : ℕ → Prop) := piTwo (fun e => ¬A e)

def complete (C : (ℕ → Prop) → Prop) (A : ℕ → Prop) :=
  C A ∧ ∀ B, C B → ∃ r : ℕ → ℕ, Computable r ∧ ∀ e, B e ↔ A (r e)

def classified (ok P : ℕ → Prop) :=
  complete piTwo (fun e => ok e ∧ P e) ∧ complete sigmaTwo (fun e => ok e ∧ ¬P e)

/-- The four pairs in Theorem 1.3, with a single positive dimension. -/
def statement :=
  classified valid (fun e => free (general e)) ∧
  classified valid (fun e => timed (general e)) ∧
  ∃ n : ℕ, 0 < n ∧
    classified (validDrift n) (fun e => free (scalar n e)) ∧
    classified (validDrift n) (fun e => timed (scalar n e))

theorem validity : ComputablePred valid ∧ ∀ n, ComputablePred (validDrift n) :=
  ⟨GC.Target.valid_codes,GC.Target.valid_drifts⟩

theorem last_coordinate (k : ℕ) : scalar (k+1) = GC.Target.restricted k := by
  funext e u x i
  change GC.Target.drift (k+1) (ofNat Drift e) x i + (if i.val + 1 = k+1 then u else 0) =
    GC.Target.drift (k+1) (ofNat Drift e) x i + u * (Pi.single (Fin.last k) (1 : ℝ) : State (k+1)) i
  by_cases h : i = Fin.last k
  · subst i
    simp
  · have hi : i.val + 1 ≠ k + 1 := fun he => h (Fin.ext (Nat.succ.inj he))
    rw [ite_eq_right hi,Pi.single_eq_of_ne h,mul_zero]

theorem theorem_1_3 : statement := by
  obtain ⟨a,b,k,hk,c,d⟩ := GC.Frozen.theorem_1_3_partition
  refine ⟨⟨a.1,a.2.1⟩,⟨b.1,b.2.1⟩,k+1,hk,?_⟩
  rw [last_coordinate]
  exact ⟨⟨c.1,c.2.1⟩,⟨d.1,d.2.1⟩⟩

#print State
#print General
#print Drift
#print valid
#print validDrift
#print monomial
#print general
#print scalar
#print control
#print reaches
#print free
#print timed
#print piTwo
#print sigmaTwo
#print complete
#print classified
#print statement
#print axioms validity
#print axioms last_coordinate
#print axioms theorem_1_3

end PaperCheck
