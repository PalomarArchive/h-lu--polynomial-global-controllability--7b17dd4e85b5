module

public import Bridge.Reflection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Complex.RealDeriv

/-! The p real planes are represented by p complex numbers. All subspaces,
derivatives, and control coefficients are over ℝ. Indexing starts at 0. -/

@[expose] public section
noncomputable section
open Set Real Complex
namespace GC.Rotations
abbrev Planes (p : ℕ) := Fin p → ℂ
variable {p : ℕ}

def freq (j : Fin p) : ℝ := 2 * (j.val : ℝ) + 1

theorem freq_pos (j : Fin p) : 0 < freq j := by unfold freq; positivity

theorem distinct {i j : Fin p} (h : j ≠ i) : freq j ^ 2 - freq i ^ 2 ≠ 0 := by
  have hh : freq j ≠ freq i := by
    intro e
    apply h
    apply Fin.ext
    have eq : (j.val : ℝ) = i.val := by unfold freq at e; linarith
    exact_mod_cast eq
  rw [sq_sub_sq]
  exact mul_ne_zero (add_pos (freq_pos j) (freq_pos i)).ne' (sub_ne_zero.mpr hh)

def center (p : ℕ) : Planes p := fun j => I / (freq j : ℂ)

def omega (p : ℕ) : Planes p →L[ℝ] Planes p :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y j => (freq j : ℂ) * I * y j
      map_add' := by intros; ext1; simp [mul_add]
      map_smul' := by intros; ext1; simp [real_smul]; ring }

@[simp] theorem omega_apply (y : Planes p) (j : Fin p) :
    omega p y j = (freq j : ℂ) * I * y j := rfl

theorem minus_omega_center : -omega p (center p) = fun _ => 1 := by
  ext1 j
  have h : (freq j : ℂ) ≠ 0 := ofReal_ne_zero.mpr (freq_pos j).ne'
  simp only [Pi.neg_apply,omega_apply,center]
  field_simp
  simp

theorem at_pi (j : Fin p) : Complex.exp ((π:ℂ) * ((freq j : ℂ) * I)) = -1 := by
  have he : (π:ℂ) * ((freq j : ℂ) * I) = π * I + (j.val : ℂ) * (2 * π * I) := by
    simp [freq]
    ring
  simp [he, Complex.exp_add,Complex.exp_nat_mul, exp_two_pi_mul_I,exp_pi_mul_I]

theorem half (y : Planes p) : Segment (omega p) y π (-y) := by
  let w : ℝ → Planes p := fun t j => Complex.exp ((t:ℂ) * ((freq j : ℂ) * I)) * y j
  refine ⟨pi_pos.le,w,?_,?_,?_⟩
  · ext1 j
    simp [w]
  · ext1 j
    simp [w,at_pi]
  intro t _
  apply HasDerivAt.hasDerivWithinAt
  apply hasDerivAt_pi.mpr
  intro j
  have ht : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 t := by
    simpa using! (ofRealCLM.hasFDerivAt (x := t)).hasDerivAt
  convert ((ht.mul_const ((freq j : ℂ) * I)).cexp.mul_const (y j)) using 1
  simp [w]
  ring

/-- Lagrange elimination at the distinct eigenvalues of Ω². The recursion
kills one other plane at each step and keeps the chosen component equal to 1. -/
theorem total (M : Submodule ℝ (Planes p)) (h1 : (fun _ => 1) ∈ M)
    (hΩ : ∀ ⦃u⦄, u ∈ M → omega p u ∈ M) (y : Planes p) : y ∈ M := by
  have isolate (i : Fin p) (s : Finset (Fin p)) (hi : i ∉ s) :
      ∃ v ∈ M, v i = 1 ∧ ∀ j ∈ s, v j = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_,h1,rfl,by simp⟩
    | @insert j s _ ih =>
      obtain ⟨v,hv,he,hz⟩ := ih (by simp_all)
      have hji : j ≠ i := by simp_all [ne_comm]
      let d := freq j ^ 2 - freq i ^ 2
      let w := d⁻¹ • (omega p (omega p v) + freq j ^ 2 • v)
      have sym (l : Fin p) : w l = ((freq j ^ 2 - freq l ^ 2) / d : ℝ) • v l := by
        simp only [w,Pi.smul_apply,Pi.add_apply,omega_apply,real_smul,ofReal_pow,
          ofReal_inv,ofReal_sub,ofReal_div]
        rw [show (freq l : ℂ) * I * ((freq l : ℂ) * I * v l) = -(freq l : ℂ) ^ 2 * v l from
          by linear_combination (freq l : ℂ)^2 * v l * I_sq]
        ring
      refine ⟨w,M.smul_mem _ (M.add_mem (hΩ (hΩ hv)) (M.smul_mem _ hv)),?_,?_⟩
      · rw [sym,div_self (distinct hji),one_smul,he]
      · intro l hl
        rw [sym]
        rcases Finset.mem_insert.mp hl with rfl|hl
        · simp
        · simp [hz l hl]
  have component (i : Fin p) : Pi.single i (y i) ∈ M := by
    obtain ⟨v,hv,he,hz⟩ := isolate i (Finset.univ.erase i) (by simp)
    have eq : Pi.single i (y i) =
        (y i).re • v + ((y i).im / freq i) • omega p v := by
      ext1 j
      by_cases h : j = i
      · subst j
        have hn : (freq i : ℂ) ≠ 0 := ofReal_ne_zero.mpr (freq_pos i).ne'
        simp only [Pi.single_eq_same,Pi.add_apply,Pi.smul_apply,omega_apply,he,real_smul,
          mul_one,ofReal_div]
        refine (re_add_im (y i)).symm.trans ?_
        field_simp
      · simp [h,hz j (by simp [h])]
    rw [eq]
    exact M.add_mem (M.smul_mem _ hv) (M.smul_mem _ (hΩ hv))
  have eq : y = ∑ i, Pi.single i (y i) := by
    ext1 j
    rw [Finset.sum_apply,Finset.sum_pi_single]
    simp
  rw [eq]
  exact M.sum_mem fun i _ => component i

end GC.Rotations
