module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Transform
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp

/-! Finite control words, in chronological order. Fields take the input first.
Every piece carries a solution up to and including both endpoints. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace GC

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Solves (f : E → E) (T : ℝ) (x : ℝ → E) : Prop :=
  ∀ s ∈ Icc 0 T, HasDerivWithinAt x (f (x s)) (Icc 0 T) s

def Segment (f : E → E) (p : E) (T : ℝ) (q : E) : Prop :=
  0 ≤ T ∧ ∃ x, x 0 = p ∧ x T = q ∧ Solves f T x

variable {f g : E → E} {p q r : E} {T S : ℝ}

theorem Segment.zero (f : E → E) (p : E) : Segment f p 0 p := by
  refine ⟨le_rfl, fun _ => p, rfl, rfl, ?_⟩
  intro s hs
  simp only [Icc_self, mem_singleton_iff] at hs
  subst s
  rw [Icc_self, hasDerivWithinAt_iff_hasFDerivWithinAt]
  exact .singleton

theorem Segment.reverse (h : Segment f p T q) : Segment (fun x => -f x) q T p := by
  obtain ⟨hT, x, hp, hq, hx⟩ := h
  let ρ := fun s : ℝ => T - s
  have hm : MapsTo ρ (Icc 0 T) (Icc 0 T) := by
    rintro s ⟨h0,h1⟩
    exact ⟨sub_nonneg.mpr h1, sub_le_self _ h0⟩
  refine ⟨hT, x ∘ ρ, by simpa [ρ], by simpa [ρ], ?_⟩
  intro s hs
  simpa [Function.comp_def, ρ] using (hx _ (hm hs)).scomp s
    ((hasDerivAt_id' s).const_sub T).hasDerivWithinAt hm

/-- Read a rescaled curve in physical time. -/
theorem Segment.unscale {a : ℝ} (ha : 0 < a)
    (h : Segment (fun x => a • f x) p T q) : Segment f p (T * a) q := by
  obtain ⟨hT, x, hp, hq, hx⟩ := h
  let ρ := fun s : ℝ => s / a
  have hm : MapsTo ρ (Icc 0 (T * a)) (Icc 0 T) := by
    rintro s ⟨h0,h1⟩
    exact ⟨div_nonneg h0 ha.le, (div_le_iff₀ ha).mpr h1⟩
  refine ⟨mul_nonneg hT ha.le, x ∘ ρ, by simpa [ρ], by simpa [ρ, ha.ne'], ?_⟩
  intro s hs
  simpa [Function.comp_def, ρ, smul_smul, ha.ne'] using (hx _ (hm hs)).scomp s
    ((hasDerivAt_id' s).div_const a).hasDerivWithinAt hm

abbrev Word (U : Type*) := List (U × ℝ)

def duration : Word U → ℝ
  | [] => 0
  | (_,d) :: w => d + duration w

@[simp] theorem duration_append (v w : Word U) :
    duration (v ++ w) = duration v + duration w := by
  induction v with
  | nil => simp [duration]
  | cons a v ih => simp [duration, ih, add_assoc]

@[simp] theorem duration_reverse (w : Word U) : duration w.reverse = duration w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [duration, ih, add_comm]

inductive Run (F : U → E → E) : E → Word U → E → Prop
  | nil (p : E) : Run F p [] p
  | cons {p q r : E} {u : U} {d : ℝ} {w : Word U} :
      0 < d → Segment (F u) p d q → Run F q w r → Run F p ((u,d) :: w) r

def Reach (F : U → E → E) (p : E) (T : ℝ) (q : E) : Prop :=
  ∃ w, duration w = T ∧ Run F p w q

def Global (F : U → E → E) : Prop := ∀ p q, ∃ T ≥ 0, Reach F p T q
def Prescribed (F : U → E → E) : Prop := ∀ p q, ∀ T > 0, Reach F p T q

def back (F : U → E → E) (u : U) (x : E) := -F u x
def forward (F : U → E → E) (p : E) : Set (E × ℝ) := {z | Reach F p z.2 z.1}
def Joint (F : U → E → E) (p : E) := closure (forward F p)

variable {F : U → E → E} {v w : Word U}

theorem Run.append (hv : Run F p v q) (hw : Run F q w r) : Run F p (v ++ w) r := by
  induction hv with
  | nil => exact hw
  | cons hd hs _ ih => exact .cons hd hs (ih hw)

theorem Run.reverse (hv : Run F p v q) : Run (back F) q v.reverse p := by
  induction hv with
  | nil => exact .nil _
  | cons hd hs _ ih =>
    rw [List.reverse_cons]
    exact ih.append (.cons hd hs.reverse (.nil _))

theorem Reach.refl (F : U → E → E) (p : E) : Reach F p 0 p := ⟨[], rfl, .nil p⟩

theorem Reach.single {u : U} (h : Segment (F u) p T q) : Reach F p T q := by
  rcases h.1.eq_or_lt with he | ht
  · subst T
    obtain ⟨_, _, h₁, h₂, _⟩ := h
    rw [← h₁, ← h₂]
    exact .refl _ _
  · exact ⟨[(u,T)], by simp [duration], .cons ht h (.nil _)⟩

theorem Reach.trans (hv : Reach F p T q) (hw : Reach F q S r) : Reach F p (T+S) r := by
  obtain ⟨v, rfl, hv⟩ := hv
  obtain ⟨w, rfl, hw⟩ := hw
  exact ⟨_, duration_append v w, hv.append hw⟩

theorem Reach.backwards (hv : Reach (back F) p T q) : Reach F q T p := by
  obtain ⟨v, rfl, hv⟩ := hv
  have h : back (back F) = F := by funext u x; simp [back]
  exact ⟨_, duration_reverse v, h ▸ hv.reverse⟩

theorem Prescribed.global (h : Prescribed F) : Global F :=
  fun p q => ⟨1, zero_le_one, h p q 1 zero_lt_one⟩

end GC
