module

public import Bridge.Bounds
public import Bridge.AffineWord
public import Bridge.Euler

/-! Explicit simultaneous field and Lipschitz bounds computable from a
system code and an integer radius. All estimates hold on the entire
closed ball, including all out-of-range indices in a malformed code. -/
@[expose] public section
namespace GC.Cert
open Target Metric
open scoped NNReal
variable {n R : ℕ}

def termCap (R : ℕ) (t : Term) :=
  2 * (2*t.1.natAbs*(2*R)^t.2.2.1.length) * (2*R)^t.2.2.2.length
def rowCap (R : ℕ) (l : List Term) := (l.map (termCap R)).sum
def cap (s : System) (R : ℕ) := 2*R*(s.2.2.map (rowCap R)).sum + 1
theorem cap_pos (s : System) (R : ℕ) : 0 < cap s R := Nat.succ_pos _

section
variable {X : Type} [Primcodable X] {r : X → ℕ}
@[fun_prop] theorem termCap_pr {t : X → Term} (hr : Primrec r) (ht : Primrec t) :
    Primrec (fun x => termCap (r x) (t x)) := by unfold termCap; fun_prop
@[fun_prop] theorem rowCap_pr {l : X → List Term} (hr : Primrec r) (hl : Primrec l) :
    Primrec (fun x => rowCap (r x) (l x)) := by unfold rowCap; fun_prop
@[fun_prop] theorem cap_pr {s : X → System} (hs : Primrec s) (hr : Primrec r) :
    Primrec (fun x => cap (s x) (r x)) := by unfold cap; fun_prop
end

theorem factors_bound {x y : Vec n} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (l : List ℕ) :
    Bound (dist x y) (factors x l) (factors y l) ((2*R)^l.length) := by
  apply Bound.prod dist_nonneg
  intro i _
  by_cases hi : i < n
  · simp only [dite_eq_left hi]
    have ha := (norm_le_pi_norm x ⟨i,hi⟩).trans hx
    have hb := (norm_le_pi_norm y ⟨i,hi⟩).trans hy
    rw [Real.norm_eq_abs] at ha hb
    refine ⟨ha,hb,?_⟩
    by_cases hR : R = 0
    · simp [hR] at ha hb
      simp [ha,hb,hR]
    · rw [← Real.dist_eq]
      exact (dist_le_pi_dist x y _).trans
        (le_mul_of_one_le_left dist_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hR))
  · simp only [dite_eq_right hi]
    exact Bound.const dist_nonneg (by simp)

private theorem row_le (R : ℕ) (l : List (List Term)) (i : ℕ) :
    rowCap R (l.getD i []) ≤ (l.map (rowCap R)).sum := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i < l.length
  · rw [List.getElem?_eq_getElem hi]
    exact List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hi))
  · simp [List.getElem?_eq_none (Nat.le_of_not_gt hi),rowCap]

theorem field_bound {s : System} {u : Vec s.2.1} {x y : Vec s.1} {d : ℝ}
    (hu : ‖u‖ ≤ R) (hd : |d| ≤ R) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (i : Fin s.1) :
    Bound (dist x y) ((d • field s u x) i) ((d • field s u y) i) (cap s R) := by
  have hr : Bound (dist x y) (field s u x i) (field s u y i)
      (rowCap R (s.2.2.getD i.val [])) := by
    apply Bound.sum
    intro t _
    have hc : |(t.1:ℝ) / (t.2.1 : ℝ)| ≤ t.1.natAbs := by
      have he := Fr.abs_val (Fr.frac t.1 t.2.1)
      rw [Fr.val_frac] at he
      by_cases h : t.2.1 = 0
      · simp [h]
      · simpa [Fr.frac,h] using he
    exact ((Bound.const dist_nonneg hc).mul (factors_bound hx hy _)).mul
      (Bound.const dist_nonneg (factors_bound hu hu _).1)
  exact ((Bound.const dist_nonneg hd).mul hr).mono dist_nonneg
    (le_trans (Nat.mul_le_mul_left _ (row_le _ _ _)) (Nat.le_succ _))

theorem scaled_bounds {s : System} {u : Vec s.2.1} {d : ℝ}
    (hu : ‖u‖ ≤ R) (hd : |d| ≤ R) :
    LipschitzOnWith (cap s R : ℝ≥0) (fun z => d • field s u z) (closedBall 0 (R:ℝ)) ∧
      ∀ z ∈ closedBall (0 : Vec s.1) (R:ℝ), ‖d • field s u z‖ ≤ cap s R := by
  constructor
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [NNReal.coe_natCast,dist_pi_le_iff (by positivity)]
    intro i
    rw [Real.dist_eq]
    exact (field_bound hu hd (mem_closedBall_zero_iff.mp hx)
      (mem_closedBall_zero_iff.mp hy) i).2.2
  · intro z hz
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Real.norm_eq_abs]
    exact (field_bound hu hd (mem_closedBall_zero_iff.mp hz)
      (mem_closedBall_zero_iff.mp hz) i).1

end GC.Cert
