module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Algebra.Order.Round
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-! Lemma 2.1. Use homogeneous integer matrices throughout. An integer
vector with k 0 = 1 represents the ordinary tuple of its remaining entries. -/
@[expose] public section
noncomputable section
open Real Finset
namespace GC.Test

variable {d ℓ : ℕ}
abbrev Point (d : ℕ) := Fin (d+1) → ℝ
abbrev Family (d ℓ : ℕ) := Fin ℓ → Fin (d+1) → Fin (d+1) → ℤ

def form (A : Family d ℓ) (j : Fin ℓ) (x y : Point d) :=
  ∑ i, ∑ l, (A j i l : ℝ) * (x i * y l)

def solution (A : Family d ℓ) (k : Fin (d+1) → ℤ) : Prop :=
  k 0 = 1 ∧ ∀ j, ∑ i, ∑ l, A j i l * (k i * k l) = 0

def mass (A : Family d ℓ) (j : Fin ℓ) := ∑ i, ∑ l, |(A j i l : ℝ)|
def weights (A : Family d ℓ) := insert (1:ℝ) (univ.image (mass A))
def L (A : Family d ℓ) := (weights A).max' (by exact ⟨1,mem_insert_self ..⟩)
def K (A : Family d ℓ) := 100 * L A

theorem one_le_L (A : Family d ℓ) : 1 ≤ L A :=
  le_max' _ _ (mem_insert_self ..)

theorem mass_le (A : Family d ℓ) (j : Fin ℓ) : mass A j ≤ L A :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ j)))

theorem k_lower (A : Family d ℓ) : 100 ≤ K A := by unfold K; linarith [one_le_L A]

def size (x : Point d) := ∑ i, x i ^ 2
def R (x : Point d) := √(1 + size x)
def chord (x : ℝ) := (cos x - 1)^2 + sin x ^ 2
def errorSq (x : Point d) := ∑ i, chord (x i)
def χ (x : Point d) := √(errorSq x)

theorem R_sq (x : Point d) : R x ^ 2 = 1 + size x := by
  exact sq_sqrt (by unfold size; positivity)
theorem R_lower (x : Point d) : 1 ≤ R x := by
  apply one_le_sqrt.mpr
  exact le_add_of_nonneg_right (by unfold size; positivity)
theorem component (x : Point d) (i : Fin (d+1)) : |x i| ≤ R x := by
  apply abs_le_of_sq_le_sq _ (by linarith [R_lower x])
  rw [R_sq]
  exact (single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)
theorem chord_nn (x : ℝ) : 0 ≤ chord x := by unfold chord; positivity
theorem χ_sq (x : Point d) : χ x ^ 2 = errorSq x :=
  sq_sqrt (sum_nonneg fun _ _ => chord_nn _)

theorem chord_eq (x : ℝ) : chord x = 4 * sin (|x|/2)^2 := by
  have hc : cos x = cos (|x|/2)^2 - sin (|x|/2)^2 := by
    rw [← cos_two_mul',mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),cos_abs]
  unfold chord
  nlinarith [sin_sq_add_cos_sq x, sin_sq_add_cos_sq (|x|/2)]

def nearest (x : ℝ) : ℤ := round (x / (2*π))
def period (k : ℤ) := (k : ℝ) * (2*π)

theorem angle (x : ℝ) : |x - period (nearest x)| ^ 2 ≤ 4 * chord x := by
  let δ := x - period (nearest x)
  have he : δ = (x / (2*π) - (nearest x : ℝ)) * (2*π) := by
    unfold δ period
    rw [sub_mul,div_mul_cancel₀ _ (by positivity : 2*π ≠ 0)]
  have hπ : |δ| ≤ π := by
    rw [he,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
    exact (mul_le_mul_of_nonneg_right (abs_sub_round _) (by positivity : 0 ≤ 2*π)).trans
      (by linarith)
  have hb := mul_le_sin (x := |δ|/2) (by positivity) (by linarith)
  have hs : |δ| / 4 ≤ sin (|δ|/2) := by
    apply le_trans _ hb
    field_simp
    nlinarith [mul_nonneg (abs_nonneg δ) (sub_nonneg.mpr pi_lt_four.le)]
  have heq : chord x = chord δ := by
    have e (a : ℝ) : chord a = 2 - 2*cos a := by
      unfold chord
      linarith [sin_sq_add_cos_sq a]
    rw [e,e]
    unfold δ period
    rw [cos_sub_int_mul_two_pi]
  rw [heq,chord_eq]
  change |δ| ^ 2 ≤ _
  nlinarith [pow_le_pow_left₀ (by positivity) hs 2]

theorem form_diff {A : Family d ℓ} {j : Fin ℓ} {x y z w : Point d} {B : ℝ}
    (hb : 0 ≤ B) (h : ∀ i l, |x i * y l - z i * w l| ≤ B) :
    |form A j x y - form A j z w| ≤ L A * B := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (mass_le A j) hb)
  unfold form mass
  rw [← sum_sub_distrib,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rw [← sum_sub_distrib,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun l _ => ?_)
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (h i l) (abs_nonneg _)

theorem radius_small (A : Family d ℓ) (x : Point d) : 4 / (K A * R x) < 1 := by
  have hk := k_lower A
  have hr := R_lower x
  rw [div_lt_one (by nlinarith : 0 < K A * R x)]
  nlinarith

theorem round_form {A : Family d ℓ} {x y : Point d}
    (h : ∀ i, |x i - y i| ≤ 4 / (K A * R x)) (j : Fin ℓ) :
    |form A j y y - form A j x x| < 1/4 := by
  let a := 4 / (K A * R x)
  have hr := R_lower x
  have hk := k_lower A
  have ha : 0 < a := div_pos (by norm_num) (by nlinarith)
  have hy (i) : |y i| ≤ 2 * R x := by
    have hv := abs_sub_abs_le_abs_sub (y i) (x i)
    rw [abs_sub_comm (y i)] at hv
    linarith [component x i,h i,radius_small A x]
  have hprod (i l) : |y i * y l - x i * x l| ≤ a * (3 * R x) := by
    rw [show y i * y l - x i * x l = (y i - x i) * y l + x i * (y l - x l) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_sub_comm,abs_sub_comm (y l)]
    have h₁ := mul_le_mul (h i) (hy l) (abs_nonneg _) ha.le
    have h₂ := mul_le_mul (component x i) (h l) (abs_nonneg _) (by linarith)
    change |x i - y i| * |y l| ≤ a * (2 * R x) at h₁
    change |x i| * |x l - y l| ≤ R x * a at h₂
    linarith
  have hp' : 0 < R x := by linarith
  apply lt_of_le_of_lt (form_diff (by positivity) hprod)
  unfold a K
  have hp : 0 < L A := by linarith [one_le_L A]
  field_simp
  nlinarith

theorem discrete {A : Family d ℓ} (j : Fin ℓ) (k : Fin (d+1) → ℤ)
    (h : |form A j (period ∘ k) (period ∘ k)| < 1) :
    ∑ i, ∑ l, A j i l * (k i * k l) = 0 := by
  let v : ℤ := ∑ i, ∑ l, A j i l * (k i * k l)
  have hv : form A j (period ∘ k) (period ∘ k) = (v:ℝ) * (2*π)^2 := by
    unfold v form
    push_cast
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun l _ => ?_
    simp only [Function.comp_apply,period]
    ring
  rw [hv,abs_mul,abs_of_nonneg (sq_nonneg (2*π))] at h
  by_contra hn
  have h₁ : (1:ℝ) ≤ |(v:ℝ)| := by exact_mod_cast Int.one_le_abs (show v ≠ 0 from hn)
  exact (not_le.mpr h) (one_le_mul_of_one_le_of_one_le h₁ (by nlinarith [pi_gt_three]))

/-- (2.3) with the stated scale and an explicit coordinatewise error bound. -/
theorem rounding {A : Family d ℓ} {x : Point d}
    (hx : 5 < x 0 ∧ x 0 < 8) (hq : ∀ j, |form A j x x| ≤ 3/4)
    (hc : χ x ≤ 2 / (K A * R x)) :
    ∃ k, solution A k ∧ ∀ i, |x i - period (k i)| ≤ 4 / (K A * R x) := by
  let k := nearest ∘ x
  have close (i) : |x i - period (k i)| ≤ 4 / (K A * R x) := by
    have h := single_le_sum (f := fun j => chord (x j)) (fun _ _ => chord_nn _) (mem_univ i)
    change chord (x i) ≤ errorSq x at h
    rw [← χ_sq] at h
    have hh : |x i - period (k i)| ≤ 2 * χ x :=
      (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ 2 * χ x from mul_nonneg (by norm_num) (sqrt_nonneg _))).mp
        (by unfold k; simp only [Function.comp_apply]; nlinarith [angle (x i)])
    apply hh.trans
    convert mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ 2 by norm_num) using 1
    ring
  refine ⟨k,⟨?_,?_⟩,close⟩
  · have hv := abs_lt.mp ((close 0).trans_lt (radius_small A x))
    unfold period at hv
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl|hl
    · have h₁ : (k 0 : ℝ) ≤ 0 := by exact_mod_cast (show k 0 ≤ 0 by omega)
      linarith [mul_nonpos_of_nonpos_of_nonneg h₁ (by positivity : 0 ≤ 2 * π)]
    · have h₁ : (2:ℝ) ≤ k 0 := by exact_mod_cast (show 2 ≤ k 0 by omega)
      nlinarith [pi_gt_three]
  · intro j
    apply discrete j k
    have hd := round_form (A := A) (y := period ∘ k) close j
    linarith [abs_sub_abs_le_abs_sub (form A j (period ∘ k) (period ∘ k)) (form A j x x), hq j]

end GC.Test
