module

public import Bridge.Fractions

/-! An integer bound for values and differences, shared by the polynomial
field estimator and the rational mesh test. -/
@[expose] public section
namespace GC.Cert

def Bound (δ : ℝ) (a b : ℝ) (M : ℕ) :=
  |a| ≤ M ∧ |b| ≤ M ∧ |a-b| ≤ M * δ

namespace Bound
variable {a a' b b' δ : ℝ} {A B : ℕ}

theorem const (hd : 0 ≤ δ) (ha : |a| ≤ A) : Bound δ a a A :=
  ⟨ha,ha, by rw [sub_self,abs_zero]; positivity⟩

theorem mono (hd : 0 ≤ δ) (ha : Bound δ a a' A) (h : A ≤ B) : Bound δ a a' B :=
  ⟨ha.1.trans (by exact_mod_cast h),ha.2.1.trans (by exact_mod_cast h),
    ha.2.2.trans (by gcongr)⟩

theorem add (ha : Bound δ a a' A) (hb : Bound δ b b' B) :
    Bound δ (a+b) (a'+b') (A+B) := by
  unfold Bound
  rw [Nat.cast_add,add_mul,add_sub_add_comm]
  exact ⟨(abs_add_le _ _).trans (add_le_add ha.1 hb.1),
    (abs_add_le _ _).trans (add_le_add ha.2.1 hb.2.1),
    (abs_add_le _ _).trans (add_le_add ha.2.2 hb.2.2)⟩

theorem mul (ha : Bound δ a a' A) (hb : Bound δ b b' B) :
    Bound δ (a*b) (a'*b') (2*A*B) := by
  unfold Bound
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,abs_mul,abs_mul]
  have h : (A : ℝ) * B ≤ 2 * A * B := by nlinarith [Nat.cast_nonneg (α := ℝ) (A * B)]
  refine ⟨(mul_le_mul ha.1 hb.1 (abs_nonneg _) (by positivity)).trans h,
    (mul_le_mul ha.2.1 hb.2.1 (abs_nonneg _) (by positivity)).trans h,?_⟩
  calc
    _ = |a * (b - b') + b' * (a - a')| := by ring_nf
    _ ≤ |a * (b - b')| + |b' * (a - a')| := abs_add_le _ _
    _ ≤ A * (B * δ) + B * (A * δ) := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul ha.1 hb.2.2 (abs_nonneg _) (by positivity))
        (mul_le_mul hb.2.1 ha.2.2 (abs_nonneg _) (by positivity))
    _ = _ := by ring

theorem sum {X : Type*} {f g : X → ℝ} {K : X → ℕ} {l : List X}
    (h : ∀ i ∈ l, Bound δ (f i) (g i) (K i)) :
    Bound δ (l.map f).sum (l.map g).sum (l.map K).sum := by
  induction l with
  | nil => simp [Bound]
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h i (by simp)).add (ih fun t ht => h t (by simp [ht]))

theorem prod {X : Type*} (hd : 0 ≤ δ) {f g : X → ℝ} {l : List X}
    (h : ∀ i ∈ l, Bound δ (f i) (g i) A) :
    Bound δ (l.map f).prod (l.map g).prod ((2*A)^l.length) := by
  induction l with
  | nil => simpa using (const (a := 1) (A := 1) hd (by simp))
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ']
    exact (h i (by simp)).mul (ih fun t ht => h t (by simp [ht]))

end Bound
end GC.Cert
