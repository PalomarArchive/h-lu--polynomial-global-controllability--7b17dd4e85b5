module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import SardMoreira.MainTheorem

/-! A countable family of smooth maps covering a neighborhood has a regular
point. The order 2(d+1) in domain dimension d makes the Hausdorff dimension
gap uniform in the number of pieces. -/
public section
open Set Filter Function MeasureTheory
open scoped ContDiff Topology ENNReal NNReal
namespace GC
local notation "dim" => Module.finrank ℝ

private theorem rank_bound {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set D} {f : D → E} {p : ℕ} (hf : ∀ x ∈ s, ContDiffAt ℝ ω f x)
    (h : ∀ x ∈ s, dim (fderiv ℝ f x).range ≤ p) :
    dimH (f '' s) ≤ ((p + 1 / 2 : ℝ≥0) : ℝ≥0∞) := by
  rcases lt_or_ge p (dim D) with hlt|hle
  · let k := 2 * (dim D + 1)
    have hk : k ≠ 0 := by unfold k; omega
    have hH := dimH_image_le_sardMoreiraBound_of_finrank_le hlt hk
      (fun x hx => (hf x hx).contDiffPointwiseHolderAt (WithTop.coe_lt_top _) 0) h
    refine hH.trans (ENNReal.coe_le_coe.mpr ?_)
    apply NNReal.coe_le_coe.mp
    have hm := mul_sardMoreiraBound hk hlt.le 0
    push_cast at hm ⊢
    simp only [add_zero] at hm
    have hk' : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    apply le_of_mul_le_mul_left _ hk'
    rw [hm]
    unfold k
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) p]
  · have df : DifferentiableOn ℝ f s := fun x hx =>
      ((hf x hx).differentiableAt (by decide)).differentiableWithinAt
    refine df.dimH_image_le.trans ((dimH_mono (subset_univ _)).trans ?_)
    rw [Real.dimH_univ_eq_finrank, ← ENNReal.coe_natCast]
    apply ENNReal.coe_le_coe.mpr
    exact (Nat.cast_le.mpr hle).trans (le_add_of_nonneg_right (by positivity))

theorem regular_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {D : ℕ → Type*} [∀ i, NormedAddCommGroup (D i)]
    [∀ i, NormedSpace ℝ (D i)] [∀ i, FiniteDimensional ℝ (D i)]
    (s : ∀ i, Set (D i)) (f : ∀ i, D i → E)
    (hf : ∀ i, ∀ x ∈ s i, ContDiffAt ℝ ω (f i) x)
    {z : E} (hc : (⋃ i, f i '' s i) ∈ 𝓝 z) :
    ∃ i, ∃ x ∈ s i, Surjective (fderiv ℝ (f i) x) := by
  by_contra! hn
  have hr (i) (x) (hx : x ∈ s i) : dim (fderiv ℝ (f i) x).range < dim E :=
    Submodule.finrank_lt (fun he => hn i x hx (LinearMap.range_eq_top.mp he))
  obtain ⟨i, x, hx, _⟩ := mem_iUnion.mp (mem_of_mem_nhds hc)
  have hp := hr i x hx
  let p := dim E - 1
  have hdim : dim E = p + 1 := by unfold p; omega
  have b : dimH (⋃ i, f i '' s i) ≤ ((p + 1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [dimH_iUnion]
    exact iSup_le fun j => rank_bound (hf j) (fun y hy => by
      have := hr j y hy
      omega)
  rw [Real.dimH_of_mem_nhds hc, hdim, ← ENNReal.coe_natCast, ENNReal.coe_le_coe] at b
  have hb := NNReal.coe_le_coe.mpr b
  push_cast at hb
  linarith
end GC
