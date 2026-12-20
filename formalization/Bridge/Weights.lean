module

public import Bridge.Flatten
public import Bridge.HeightSystem

/-! The coefficient bound K in the rounding lemma is computed from
the input matrices. The maximum always includes 1, even for no rows. -/
@[expose] public section
noncomputable section
open Finset
namespace GC.Test

namespace Codes
variable {d ℓ : ℕ}

def weight (A : Family d ℓ) (j : Fin ℓ) : ℕ := ∑ i, ∑ l, (A j i l).natAbs
def bound (A : Family d ℓ) : ℕ := max 1 (univ.sup (weight A))

theorem weight_eq (A : Family d ℓ) (j : Fin ℓ) : (weight A j : ℝ) = mass A j := by
  have cast (i : ℤ) : (i.natAbs:ℝ) = |(i:ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  simp [mass,weight,cast]

theorem bound_eq (A : Family d ℓ) : (bound A : ℝ) = L A := by
  unfold bound
  rw [Nat.cast_max,Nat.cast_one]
  apply le_antisymm
  · apply max_le (one_le_L A)
    generalize (univ : Finset (Fin ℓ)) = s
    induction s using Finset.induction_on with
    | empty =>
      simp only [sup_empty,Nat.bot_eq_zero,Nat.cast_zero]
      exact zero_le_one.trans (one_le_L A)
    | @insert j s hj ih =>
      rw [sup_insert]
      change (↑(max (weight A j) (s.sup (weight A))) : ℝ) ≤ L A
      rw [Nat.cast_max,weight_eq]
      exact max_le (mass_le A j) ih
  · apply max'_le
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact le_max_left _ _
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rw [← weight_eq]
    exact le_max_of_le_right (Nat.cast_le.mpr (le_sup hj))

open Target

theorem coeff_basic (j : Fin ℓ) (i l : Fin (d+1)) :
    Basic (fun e => matrices d ℓ e j i l) := Basic.entry (j,i,l)

theorem weight_basic (d ℓ : ℕ) (j : Fin ℓ) :
    Basic fun e => (weight (matrices d ℓ e) j : ℤ) := by
  unfold weight
  simp only [Nat.cast_sum]
  refine Basic.sum (u := fun i e => ∑ l, ((matrices d ℓ e j i l).natAbs:ℤ)) ?_
  intro i
  exact Basic.sum (u := fun l e => ((matrices d ℓ e j i l).natAbs:ℤ))
    (fun l => (coeff_basic j i l).abs)

theorem bound_basic (d ℓ : ℕ) :
    Basic fun e => (bound (matrices d ℓ e) : ℤ) := by
  unfold bound
  refine Basic.maximum (Basic.const _) ?_
  generalize (univ : Finset (Fin ℓ)) = s
  induction s using Finset.induction_on with
  | empty => simpa only [sup_empty] using Basic.const ((⊥ : ℕ) : ℤ)
  | @insert j s hj ih =>
    simp only [sup_insert]
    exact Basic.maximum (weight_basic d ℓ j) ih

theorem K_param (d ℓ n k : ℕ) :
    Param n k (fun e _ => K (matrices d ℓ e)) := by
  have h := (Basic.const 100).mul (bound_basic d ℓ)
  simpa [K,bound_eq] using Param.int (n := n) (d := k) h

end Codes
end GC.Test
