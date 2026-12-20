module

public import Bridge.Rounding

/-! The pointwise estimates in (2.8), Lemma 3.3 and (3.7).
The two components of each planar vector are indexed by true and false. -/
@[expose] public section
noncomputable section
open Real Finset
namespace GC.Test
variable {d ℓ : ℕ}
abbrev Planar (d : ℕ) := Fin (d+1) × Bool → ℝ

def dev (x : Point d) (i : Fin (d+1) × Bool) :=
  if i.2 then cos (x i.1) - 1 else sin (x i.1)

def cost (x : Point d) (v : Planar d) :=
  (∑ i, v i * dev x i) - 4 * size x * ∑ i, v i ^ 2

theorem chord_bound (t : ℝ) : chord t ≤ t^2 := by
  rw [chord_eq]
  have hh := sq_le_sq.mpr (abs_sin_le_abs (x := |t|/2))
  nlinarith [sq_abs t]

theorem cost_bound (x : Point d) (v : Planar d) : cost x v ≤ 1/16 := by
  have e : (∑ i, dev x i ^ 2) = errorSq x := by
    rw [Fintype.sum_prod_type]
    simp [dev,errorSq,chord]
  have h : errorSq x ≤ size x := sum_le_sum fun i _ => chord_bound (x i)
  have hc := sum_mul_sq_le_sq_mul_sq univ v (dev x)
  rw [e] at hc
  have hh := hc.trans (mul_le_mul_of_nonneg_left h (show 0 ≤ ∑ i, v i ^ 2 by positivity))
  unfold cost
  nlinarith [sq_nonneg ((∑ i, v i * dev x i) - 1/8)]

def W (t : ℝ) := (t-6)*(7-t)

def loss (A : Family d ℓ) (x : Point d) (b : ℝ) (Y : Point d) :=
  (b - (K A + 1) * R x ^ 2)^2 + size (fun i => Y i - b * x i) +
    ∑ j, form A j x Y ^ 2

def forcing (A : Family d ℓ) (r : Fin (d+1)) (x : Point d) (b : ℝ)
    (Y : Point d) (v : Planar d) :=
  x r ^ 2 * W (x 0) - loss A x b Y - 1 - b ^ 2 * errorSq x / 2 + cost x v

variable {A : Family d ℓ} {x Y : Point d} {b : ℝ} {r : Fin (d+1)} {v : Planar d}

theorem loss_nn (A : Family d ℓ) (x : Point d) (b : ℝ) (Y : Point d) :
    0 ≤ loss A x b Y := by unfold loss size; positivity

theorem errors (hf : 0 < forcing A r x b Y v) :
    (6 < x 0 ∧ x 0 < 7) ∧ forcing A r x b Y v ≤ x r ^ 2 / 4 ∧
    loss A x b Y + b^2 * errorSq x / 2 < R x ^ 2 / 4 := by
  have hu : W (x 0) ≤ 1/4 := by unfold W; nlinarith [sq_nonneg (x 0 - 13/2)]
  have h₁ : 0 ≤ b^2 * errorSq x / 2 := by rw [← χ_sq]; positivity
  have h₂ := loss_nn A x b Y
  have h₃ := cost_bound x v
  have h₄ := mul_le_mul_of_nonneg_left hu (sq_nonneg (x r))
  have hs := sq_le_sq.mpr ((component x r).trans (le_abs_self _))
  unfold forcing at *
  have hw : 0 < W (x 0) := by
    by_contra! he
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (x r)) he]
  unfold W at hw
  refine ⟨⟨?_,?_⟩,by linarith,by linarith⟩
  · by_contra! he
    exact (not_le.mpr hw) (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  · by_contra! he
    exact (not_le.mpr hw) (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))

theorem large_b (he : loss A x b Y < R x ^ 2 / 4) : K A * R x ^ 2 ≤ b := by
  have hr := R_lower x
  have hg : (b - (K A + 1) * R x ^ 2)^2 < (R x / 2)^2 := by
    unfold loss at he
    have h₁ : 0 ≤ size (fun i => Y i - b * x i) := by unfold size; positivity
    have h₂ : 0 ≤ ∑ j, form A j x Y ^ 2 := by positivity
    linarith
  have h := abs_lt_of_sq_lt_sq' hg (by linarith)
  nlinarith

theorem small_angle (hb : K A * R x ^ 2 ≤ b)
    (he : b^2 * errorSq x / 2 < R x ^ 2 / 4) : χ x ≤ 2 / (K A * R x) := by
  have hr : 0 < R x := by linarith [R_lower x]
  have hk : 0 < K A := by linarith [k_lower A]
  have hc : 0 ≤ χ x := sqrt_nonneg _
  rw [← χ_sq] at he
  have h : b * χ x ≤ R x :=
    le_trans (le_abs_self _) (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (R x)]) hr.le)
  rw [le_div_iff₀ (by positivity : 0 < K A * R x)]
  apply le_of_mul_le_mul_right _ hr
  nlinarith [mul_le_mul_of_nonneg_right hb hc]

/-- Bound b times the form first, avoiding any division by a small control. -/
theorem small_form (hb : K A * R x ^ 2 ≤ b)
    (he : loss A x b Y < R x ^ 2 / 4) (j : Fin ℓ) : |form A j x x| ≤ 3/4 := by
  have hr := R_lower x
  have hk := k_lower A
  have h₀ : 0 < b := lt_of_lt_of_le (by positivity) hb
  have h₁ : 0 ≤ size (fun i => Y i - b * x i) := by unfold size; positivity
  have h₂ : 0 ≤ ∑ j, form A j x Y ^ 2 := by positivity
  have h₃ := sq_nonneg (b - (K A + 1) * R x ^ 2)
  unfold loss at he
  have hy (i) : |b * x i - Y i| ≤ R x / 2 := by
    rw [abs_sub_comm]
    have hh : (Y i - b * x i)^2 ≤ size (fun i => Y i - b * x i) :=
      single_le_sum (f := fun l => (Y l - b * x l)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    exact abs_le_of_sq_le_sq (by linarith) (by linarith)
  have hj : |form A j x Y| ≤ R x / 2 := by
    have hh := single_le_sum (f := fun l => form A l x Y ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ j)
    exact abs_le_of_sq_le_sq (by linarith) (by linarith)
  have hd : |form A j x (fun i => b * x i) - form A j x Y| ≤ L A * (R x * (R x / 2)) := by
    apply form_diff (by positivity)
    intro i l
    rw [← mul_sub,abs_mul]
    exact mul_le_mul (component x i) (hy l) (abs_nonneg _) (by linarith)
  have ev : form A j x (fun i => b * x i) = b * form A j x x := by
    unfold form
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    ring
  rw [ev] at hd
  have ha := (abs_sub_abs_le_abs_sub (b * form A j x x) (form A j x Y)).trans hd
  rw [abs_mul,abs_of_pos h₀] at ha
  apply (mul_le_mul_iff_of_pos_left h₀).mp
  unfold K at hb
  nlinarith [mul_le_mul_of_nonneg_right (one_le_L A) (sq_nonneg (R x))]

/-- Lemma 3.3. r is the designated coordinate (1 in the paper). -/
theorem positive (hf : 0 < forcing A r x b Y v) :
    ∃ k, solution A k ∧ |x r - period (k r)| < 1 ∧ forcing A r x b Y v ≤ x r ^ 2 / 4 := by
  obtain ⟨hw,hu,he⟩ := errors hf
  have hn : 0 ≤ b ^ 2 * errorSq x / 2 := by rw [← χ_sq]; positivity
  have hl : loss A x b Y < R x ^ 2 / 4 := by linarith
  have hb := large_b hl
  obtain ⟨k,hk,hclose⟩ := rounding (x := x) ⟨by linarith,by linarith⟩ (small_form hb hl)
    (small_angle hb (by linarith [loss_nn A x b Y]))
  exact ⟨k,hk,(hclose r).trans_lt (radius_small A x),hu⟩

def Unbounded (A : Family d ℓ) (r : Fin (d+1)) :=
  ∀ B : ℕ, ∃ k, solution A k ∧ (B : ℤ) < |k r|

def ceiling (B : ℕ) : ℝ := (7 * (B:ℝ) + 1)^2 / 4

/-- The pointwise inequality (3.7), uniform over every control and state. -/
theorem bounded (h : ¬ Unbounded A r) :
    ∃ B : ℕ, ∀ x b Y v, forcing A r x b Y v ≤ ceiling B := by
  unfold Unbounded at h
  push Not at h
  obtain ⟨B,hB⟩ := h
  refine ⟨B,fun x b Y v => ?_⟩
  rcases le_or_gt (forcing A r x b Y v) 0 with hn|hp
  · exact hn.trans (by unfold ceiling; positivity)
  obtain ⟨k,hk,hx,hu⟩ := positive hp
  have h₁ : |(k r : ℝ)| ≤ B := by exact_mod_cast hB k hk
  have h₂ : |period (k r)| ≤ B * (7:ℝ) := by
    unfold period
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
    exact mul_le_mul h₁ (by linarith [pi_lt_d2]) (by positivity) (by positivity)
  have h₃ : |x r| ≤ 7 * (B:ℝ) + 1 := by
    linarith [abs_sub_abs_le_abs_sub (x r) (period (k r))]
  exact hu.trans (div_le_div_of_nonneg_right (sq_le_sq.mpr (h₃.trans (le_abs_self _))) (by norm_num))

end GC.Test
