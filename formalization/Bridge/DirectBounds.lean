module

public import Bridge.FieldBounds

/-! A short certificate for a single piece of prescribed length. On a box
of radius R, subtract a common diagonal term a uᵢ from each row, then
bound every remaining monomial at input radius M by exact fractions.
This is a sufficient test for (4.2). It also applies to the field of
Example 4.1, which has finite escape for some inputs. -/
@[expose] public section
namespace GC.Cert.Direct
open Target

def diagonal (i : ℕ) (t : Term) := t.2.2.1 = [] ∧ t.2.2.2 = [i]
instance (i : ℕ) (t : Term) : Decidable (diagonal i t) := by
  unfold diagonal; infer_instance

def linear (i : ℕ) (t : Term) : Fr :=
  if diagonal i t then Fr.frac t.1 t.2.1 else Fr.nat 0

def rest (i R M : ℕ) (t : Term) : Fr :=
  if diagonal i t then Fr.nat 0 else
    Fr.frac (t.1.natAbs * R^t.2.2.1.length * M^t.2.2.2.length : ℕ) t.2.1

def slope (i : ℕ) (l : List Term) : Fr :=
  l.foldr (fun t v => Fr.add (linear i t) v) (Fr.nat 0)

def remainder (i R M : ℕ) (l : List Term) : Fr :=
  l.foldr (fun t v => Fr.add (rest i R M t) v) (Fr.nat 0)

def rowTest (i R M a E : ℕ) (l : List Term) :=
  (slope i l).1 = (a:ℤ) * (slope i l).den ∧
  Fr.positive (Fr.add (Fr.nat E) (Fr.neg (remainder i R M l)))

/-- Tube radius, amplitude, diagonal coefficient and residual bound. -/
abbrev Witness := ℕ × ℕ × ℕ × ℕ

def test (s : System) (J H R M a E : ℕ) :=
  s.1 ≤ s.2.1 ∧ M ≤ R ∧
  2*J*H + E < a*M ∧ J + H*(a*M+E) < R ∧
  ∀ i ∈ List.range s.1, rowTest i R M a E (s.2.2.getD i [])

instance (i R M a E : ℕ) (l : List Term) : Decidable (rowTest i R M a E l) := by
  unfold rowTest; infer_instance
instance (s : System) (J H R M a E : ℕ) : Decidable (test s J H R M a E) := by
  unfold test; infer_instance

section
variable {X : Type} [Primcodable X] {s : X → System} {i J H R M a E : X → ℕ}
    {t : X → Term} {l : X → List Term}

@[fun_prop] theorem diagonal_pr (hi : Primrec i) (ht : Primrec t) :
    PrimrecPred fun x => diagonal (i x) (t x) := by unfold diagonal; fun_prop
@[fun_prop] theorem linear_pr (hi : Primrec i) (ht : Primrec t) :
    Primrec fun x => linear (i x) (t x) := by unfold linear; fun_prop
@[fun_prop] theorem rest_pr (hi : Primrec i) (hR : Primrec R) (hM : Primrec M) (ht : Primrec t) :
    Primrec fun x => rest (i x) (R x) (M x) (t x) := by unfold rest; fun_prop
@[fun_prop] theorem slope_pr (hi : Primrec i) (hl : Primrec l) :
    Primrec fun x => slope (i x) (l x) := by unfold slope; fun_prop
@[fun_prop] theorem remainder_pr (hi : Primrec i) (hR : Primrec R) (hM : Primrec M)
    (hl : Primrec l) : Primrec fun x => remainder (i x) (R x) (M x) (l x) := by
  unfold remainder; fun_prop
@[fun_prop] theorem rowTest_pr (hi : Primrec i) (hR : Primrec R) (hM : Primrec M)
    (ha : Primrec a) (hE : Primrec E) (hl : Primrec l) :
    PrimrecPred fun x => rowTest (i x) (R x) (M x) (a x) (E x) (l x) := by
  unfold rowTest; fun_prop
@[fun_prop] theorem test_pr (hs : Primrec s) (hJ : Primrec J) (hH : Primrec H)
    (hR : Primrec R) (hM : Primrec M) (ha : Primrec a) (hE : Primrec E) :
    PrimrecPred fun x => test (s x) (J x) (H x) (R x) (M x) (a x) (E x) := by
  unfold test; fun_prop
end

noncomputable section
variable {m n R M a E : ℕ} {x : Vec n} {u : Vec m}

private theorem factors_le (hx : ‖x‖ ≤ R) (l : List ℕ) :
    |factors x l| ≤ (R:ℝ)^l.length := by
  induction l with
  | nil => simp [factors]
  | cons i l ih =>
    have h : |if h : i < n then x ⟨i,h⟩ else 0| ≤ (R:ℝ) := by
      split
      · exact (Real.norm_eq_abs _ ▸ (norm_le_pi_norm x _).trans hx)
      · simp
    rw [List.length_cons,pow_succ']
    simp only [factors,List.map_cons,List.prod_cons,abs_mul] at ih ⊢
    exact mul_le_mul h ih (abs_nonneg _) (by positivity)

def mon (x : Vec n) (u : Vec m) (t : Term) : ℝ :=
  t.1 / (t.2.1 : ℝ) * factors x t.2.2.1 * factors u t.2.2.2

theorem term_le (hx : ‖x‖ ≤ R) (hu : ‖u‖ ≤ M) (i : Fin m) (t : Term) :
    |mon x u t - (linear i.val t).val * u i| ≤ (rest i.val R M t).val := by
  by_cases h : diagonal i.val t
  · simp [mon,h.1,h.2,linear,rest,ite_eq_left h,factors]
  · simp only [mon,linear,rest,ite_eq_right h,Fr.val_nat,Nat.cast_zero,zero_mul,sub_zero,
      abs_mul,abs_div,Fr.val_frac,Int.cast_natCast,Nat.cast_mul,Nat.cast_pow,
      Int.cast_mul,Int.cast_pow,Int.natCast_natAbs,Int.cast_abs,abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ (t.2.1:ℝ))]
    rw [show |(t.1:ℝ)| * (R:ℝ)^t.2.2.1.length * (M:ℝ)^t.2.2.2.length / t.2.1 =
      |(t.1:ℝ)| / t.2.1 * (R:ℝ)^t.2.2.1.length * (M:ℝ)^t.2.2.2.length by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (factors_le hx _) (by positivity))
      (factors_le hu _) (abs_nonneg _) (by positivity)

theorem row_le (hx : ‖x‖ ≤ R) (hu : ‖u‖ ≤ M) (i : Fin m) (l : List Term) :
    |(l.map (mon x u)).sum - (slope i.val l).val * u i| ≤ (remainder i.val R M l).val := by
  induction l with
  | nil => simp [slope,remainder]
  | cons t l ih =>
    simp only [slope,remainder,List.foldr_cons,Fr.val_add,List.map_cons,List.sum_cons,add_mul]
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (term_le hx hu i t) ih)

theorem checked_row (hx : ‖x‖ ≤ R) (hu : ‖u‖ ≤ M) (i : Fin m) {l : List Term}
    (h : rowTest i.val R M a E l) :
    |(l.map (mon x u)).sum - (a:ℝ) * u i| ≤ E := by
  have he := (Fr.positive_iff _).mp h.2
  rw [Fr.val_add,Fr.val_neg,Fr.val_nat] at he
  have hs : (slope i.val l).val = a := by
    rw [Fr.val,h.1,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
    exact mul_div_cancel_right₀ _ (Fr.den_real _).ne'
  simpa only [hs] using (row_le hx hu i l).trans (show (remainder i.val R M l).val ≤ E by linarith)

end
end GC.Cert.Direct
