module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.NumberTheory.SumFourSquares

/-! A fixed finite quadratic presentation over the integers, with the input
variables retained. Neither the set of gates nor the witness type depends
on the values assigned to the inputs. -/
@[expose] public section
noncomputable section
namespace GC.Quad
open MvPolynomial Sum
variable {I J : Type}

inductive Q : ((I → ℤ) → ℤ) → Prop
  | c (a : ℤ) : Q (fun _ => a)
  | x (i : I) : Q (fun z => z i)
  | prod (i j : I) : Q (fun z => z i * z j)
  | add {f g} : Q f → Q g → Q (fun z => f z + g z)
  | sub {f g} : Q f → Q g → Q (fun z => f z - g z)

theorem Q.rename {f : (I → ℤ) → ℤ} (h : Q f) (r : I → J) :
    Q (fun z => f (z ∘ r)) := by
  induction h with
  | c a => exact .c a
  | x i => exact .x (r i)
  | prod i j => exact .prod (r i) (r j)
  | add _ _ h k => exact h.add k
  | sub _ _ h k => exact h.sub k

/-- A system of finitely many equations with arbitrary integer auxiliaries. -/
def Presented (P : (I → ℤ) → Prop) : Prop :=
  ∃ (A B : Type), Finite A ∧ Finite B ∧
    ∃ F : B → ((I ⊕ A) → ℤ) → ℤ, (∀ j, Q (F j)) ∧
      ∀ z, P z ↔ ∃ y, ∀ j, F j (Sum.elim z y) = 0

namespace Presented
variable {P S : (I → ℤ) → Prop}

theorem congr (h : Presented P) (e : ∀ z, P z ↔ S z) : Presented S :=
  (show P = S from funext fun z => propext (e z)) ▸ h

theorem equations {B : Type} [Finite B] (F : B → (I → ℤ) → ℤ) (h : ∀ j, Q (F j)) :
    Presented (fun z => ∀ j, F j z = 0) := by
  refine ⟨Empty, B, inferInstance, inferInstance, fun j z => F j (z ∘ inl),
    fun j => (h j).rename inl, fun z => ?_⟩
  exact ⟨fun k => ⟨Empty.elim,k⟩,fun ⟨_,k⟩ => k⟩

theorem eq {f g : (I → ℤ) → ℤ} (hf : Q f) (hg : Q g) :
    Presented (fun z => f z = g z) :=
  (equations (fun _ : Unit => fun z => f z - g z) (fun _ => hf.sub hg)).congr
    (fun z => by simp [sub_eq_zero])

theorem and (h : Presented P) (k : Presented S) : Presented (fun z => P z ∧ S z) := by
  obtain ⟨A,B,ha,hb,F,hF,p⟩ := h
  obtain ⟨C,D,hc,hd,G,hG,q⟩ := k
  let l : I ⊕ A → I ⊕ (A ⊕ C) := Sum.map id inl
  let r : I ⊕ C → I ⊕ (A ⊕ C) := Sum.map id inr
  refine ⟨A ⊕ C,B ⊕ D,inferInstance,inferInstance,
    Sum.elim (fun i z => F i (z ∘ l)) (fun j z => G j (z ∘ r)),?_,?_⟩
  · rintro (i|j)
    · exact (hF i).rename l
    · exact (hG j).rename r
  intro z
  dsimp only
  rw [p,q]
  have el (w : A ⊕ C → ℤ) : Sum.elim z w ∘ l = Sum.elim z (w ∘ inl) := by
    funext i; cases i <;> rfl
  have er (w : A ⊕ C → ℤ) : Sum.elim z w ∘ r = Sum.elim z (w ∘ inr) := by
    funext i; cases i <;> rfl
  constructor
  · rintro ⟨⟨a,ha'⟩,c,hc'⟩
    refine ⟨Sum.elim a c,?_⟩
    rintro (i|j)
    · change F i (Sum.elim z (Sum.elim a c) ∘ l) = 0
      rw [el]; exact ha' i
    · change G j (Sum.elim z (Sum.elim a c) ∘ r) = 0
      rw [er]; exact hc' j
  · rintro ⟨w,hw⟩
    exact ⟨⟨w ∘ inl,fun i => by rw [← el]; exact hw (inl i)⟩,
      ⟨w ∘ inr,fun j => by rw [← er]; exact hw (inr j)⟩⟩

theorem ex [Finite J] {R : ((I ⊕ J) → ℤ) → Prop} (h : Presented R) :
    Presented (fun z => ∃ w, R (Sum.elim z w)) := by
  obtain ⟨A,B,ha,hb,F,hF,p⟩ := h
  let l := Equiv.sumAssoc I J A
  refine ⟨J ⊕ A,B,inferInstance,hb,fun i z => F i (z ∘ l),fun i => (hF i).rename l,?_⟩
  intro z
  have e (w : J ⊕ A → ℤ) : Sum.elim z w ∘ l =
      Sum.elim (Sum.elim z (w ∘ inl)) (w ∘ inr) := by
    funext i; rcases i with (i|j)|a <;> rfl
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨a,ha'⟩ := (p _).mp hv
    exact ⟨Sum.elim v a,fun i => by dsimp only; rw [e]; exact ha' i⟩
  · rintro ⟨w,hw⟩
    exact ⟨w ∘ inl,(p _).mpr ⟨w ∘ inr,fun i => by rw [← e]; exact hw i⟩⟩

/-- A fresh output coordinate for each addition or multiplication. -/
theorem graph (p : MvPolynomial I ℤ) (r : I → J) (o : J) :
    Presented (fun z => z o = eval (z ∘ r) p) := by
  induction p using MvPolynomial.induction_on generalizing J with
  | C a =>
    exact (eq (.x o) (.c a)).congr (fun z => by simp)
  | add p q hp hq =>
    let l : I → J ⊕ Bool := inl ∘ r
    have h := ((hp l (inr true)).and (hq l (inr false))).and
      (eq (.x (inl o)) ((Q.x (inr true)).add (.x (inr false))))
    apply h.ex.congr
    intro z
    rw [map_add]
    constructor
    · rintro ⟨w,⟨e₁,e₂⟩,e⟩
      change z o = w true + w false at e
      rw [e]
      exact congrArg₂ (· + ·) e₁ e₂
    · intro e
      exact ⟨fun b => if b then eval (z ∘ r) p else eval (z ∘ r) q,⟨rfl,rfl⟩,e⟩
  | mul_X p i hp =>
    let l : I → J ⊕ Unit := inl ∘ r
    have h := (hp l (inr ())).and (eq (.x (inl o)) (.prod (inr ()) (inl (r i))))
    apply h.ex.congr
    intro z
    rw [map_mul,eval_X]
    constructor
    · rintro ⟨w,e₁,e⟩
      change z o = w () * z (r i) at e
      rw [e]
      exact congrArg (· * z (r i)) e₁
    · intro e
      exact ⟨fun _ => eval (z ∘ r) p,rfl,e⟩

theorem zero (p : MvPolynomial I ℤ) :
    Presented (fun z => eval z p = 0) := by
  have h := (graph p (inl : I → I ⊕ Unit) (inr ())).and (eq (.x (inr ())) (.c 0))
  apply h.ex.congr
  intro z
  exact ⟨fun ⟨_,a,b⟩ => a.symm.trans b, fun e => ⟨fun _ => 0,e.symm,rfl⟩⟩

def squares (v : Fin 4 → ℤ) := v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3

theorem has_squares (a : ℤ) : 0 ≤ a ↔ ∃ v, a = squares v := by
  constructor
  · intro ha
    obtain ⟨i,j,k,l,h⟩ := Nat.sum_four_squares a.toNat
    have e := congrArg (fun x : ℕ => (x : ℤ)) h
    push_cast at e
    rw [Int.toNat_of_nonneg ha] at e
    exact ⟨![(i:ℤ),j,k,l],by simpa [squares,pow_two] using e.symm⟩
  · rintro ⟨v,rfl⟩
    simp only [squares, ← pow_two]
    positivity

theorem nonneg (I : Type) [Finite I] : Presented (fun z : I → ℤ => ∀ i, 0 ≤ z i) := by
  let w (i : I) (j : Fin 4) : I ⊕ (I × Fin 4) := inr (i,j)
  let F (i : I) (z : I ⊕ (I × Fin 4) → ℤ) := z (inl i) - squares (z ∘ w i)
  have h (i : I) : Q (F i) :=
    (Q.x (inl i)).sub ((((Q.prod (w i 0) (w i 0)).add
      (.prod (w i 1) (w i 1))).add (.prod (w i 2) (w i 2))).add (.prod (w i 3) (w i 3)))
  apply (equations F h).ex.congr
  intro z
  constructor
  · rintro ⟨v,hv⟩ i
    exact (has_squares _).mpr ⟨fun j => v (i,j),sub_eq_zero.mp (hv i)⟩
  · intro hz
    choose v e using (fun i => (has_squares _).mp (hz i))
    exact ⟨fun p => v p.1 p.2, fun i => sub_eq_zero.mpr (e i)⟩

end Presented
end GC.Quad
