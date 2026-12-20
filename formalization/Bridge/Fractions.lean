module

public import Bridge.PR

/-! Rational arithmetic on pairs. A denominator is stored minus one, so
every pair has a strictly positive denominator. No gcd is needed. -/
@[expose] public section
namespace GC.Cert
abbrev Fr := ℤ × ℕ
namespace Fr

def den (q : Fr) := q.2 + 1
noncomputable def val (q : Fr) : ℝ := q.1 / (den q : ℝ)
def nat (n : ℕ) : Fr := (n,0)
def frac (a : ℤ) (b : ℕ) : Fr := if b = 0 then (0,0) else (a,b-1)
def neg (q : Fr) : Fr := (-q.1,q.2)
def add (q r : Fr) : Fr := (q.1 * den r + r.1 * den q, den q * den r - 1)
def mul (q r : Fr) : Fr := (q.1 * r.1, den q * den r - 1)
def positive (q : Fr) : Prop := 0 < q.1.toNat
instance (q : Fr) : Decidable (positive q) := inferInstanceAs (Decidable (0 < q.1.toNat))

variable {X : Type} [Primcodable X] {f g : X → Fr}
@[fun_prop] theorem den_pr : Primrec den := by unfold den; fun_prop
@[fun_prop] theorem nat_pr : Primrec nat := by unfold nat; fun_prop
@[fun_prop] theorem neg_pr : Primrec neg := by unfold neg; fun_prop
@[fun_prop] theorem pos_pr : PrimrecPred positive := by unfold positive; fun_prop
@[fun_prop] theorem frac_pr {a : X → ℤ} {b : X → ℕ} (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => frac (a x) (b x)) := by unfold frac; fun_prop
@[fun_prop] theorem add_pr (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => add (f x) (g x)) := by unfold add; fun_prop
@[fun_prop] theorem mul_pr (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => mul (f x) (g x)) := by unfold mul; fun_prop

theorem den_pos (q : Fr) : 0 < den q := Nat.succ_pos _
theorem den_real (q : Fr) : (0:ℝ) < den q := by exact_mod_cast den_pos q

@[simp] theorem val_nat (n : ℕ) : val (nat n) = n := by simp [val,nat,den]
@[simp] theorem val_frac (a : ℤ) (b : ℕ) : val (frac a b) = a / (b : ℝ) := by
  by_cases hb : b = 0
  · simp [frac,hb,val,den]
  simp [frac,hb,val,den,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hb)]
@[simp] theorem val_neg (q : Fr) : val (neg q) = -val q := by simp [val,neg,den,neg_div]

private theorem den_mul (q r : Fr) : den (mul q r) = den q * den r :=
  Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.mul_pos (den_pos q) (den_pos r)))

@[simp] theorem val_mul (q r : Fr) : val (mul q r) = val q * val r := by
  rw [val,den_mul]
  simp only [mul,val,Int.cast_mul,Nat.cast_mul]
  ring

@[simp] theorem val_add (q r : Fr) : val (add q r) = val q + val r := by
  have hd : den (add q r) = den q * den r := den_mul q r
  rw [val,hd]
  simp only [add,val,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  have hq := den_real q
  have hr := den_real r
  field_simp

@[simp] theorem positive_iff (q : Fr) : positive q ↔ 0 < val q := by
  rw [val,lt_div_iff₀ (den_real _),zero_mul,positive]
  norm_cast
  omega

theorem abs_val (q : Fr) : |val q| ≤ (q.1.natAbs : ℝ) := by
  have hd : (1:ℝ) ≤ den q := by exact_mod_cast den_pos q
  rw [val,abs_div,abs_of_pos (den_real q),← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact div_le_self (by positivity) hd

theorem dense : DenseRange val := by
  intro y
  refine closure_mono ?_ (Rat.denseRange_cast (𝕜 := ℝ) y)
  rintro _ ⟨q,rfl⟩
  exact ⟨frac q.num q.den, by rw [val_frac,Rat.cast_def]⟩

end Fr

noncomputable def mesh (j : ℕ) : ℝ := 1 / ((j:ℝ)+1)
theorem mesh_pos (j : ℕ) : 0 < mesh j := by unfold mesh; positivity
theorem mesh_anti : Antitone mesh :=
  fun _ _ h => one_div_le_one_div_of_le (by positivity) (by gcongr)

end GC.Cert
