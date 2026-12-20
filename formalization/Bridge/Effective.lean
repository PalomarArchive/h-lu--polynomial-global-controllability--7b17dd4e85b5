module

public import Bridge.Codes
public import Hilbert10.Internal.ForMathlib.PrimrecInt

/-! Effective integer arithmetic and uniform fixed-shape coding. -/
@[expose] public section
namespace GC
open Test Test.Codes
variable {X : Type} [Primcodable X]

theorem signed_iff {f : X → ℤ} : Signed f ↔ Primrec f := by
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    exact (Primrec.int_subNat.comp ha hb).of_eq fun i => (h i).symm
  · intro h
    exact ⟨_,_,Primrec.int_toNat.comp h, Primrec.int_toNat.comp (Primrec.int_neg.comp h),
      fun i => by simp⟩

namespace PR
variable {f g : X → ℤ}

theorem add (hf : Primrec f) (hg : Primrec g) : Primrec (fun x => f x + g x) :=
  signed_iff.mp ((signed_iff.mpr hf).add (signed_iff.mpr hg))

theorem sub (hf : Primrec f) (hg : Primrec g) : Primrec (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using add hf (Primrec.int_neg.comp hg)

theorem mul (hf : Primrec f) (hg : Primrec g) : Primrec (fun x => f x * g x) :=
  Primrec.int_mul.comp hf hg

theorem sum {J : Type} [Fintype J] {u : J → X → ℤ} (h : ∀ i, Primrec (u i)) :
    Primrec (fun x => ∑ i, u i x) :=
  signed_iff.mp (Signed.sum fun i => signed_iff.mpr (h i))

theorem read {I : Type} [Encodable I] (i : I) :
    Primrec (fun x : ℕ => Codes.read x i) :=
  signed_iff.mp (Signed.read_entry Primrec.id i)

theorem fill (n : ℕ) (g : ℕ → X → ℕ) (hg : ∀ i, Primrec (g i)) :
    ∃ e : X → ℕ, Primrec e ∧ ∀ x i, i < n → entry i (e x) = g i x := by
  induction n generalizing g with
  | zero => exact ⟨_,Primrec.const 0,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨e,he,h⟩ := ih (fun i => g (i+1)) (fun i => hg _)
    refine ⟨_,Primrec₂.natPair.comp (hg 0) he,fun x => ?_⟩
    rintro (_|i) hi
    · simp [entry]
    · simpa [entry] using h x i (by omega)

theorem encode {I : Type} [Fintype I] [Encodable I] {v : X → I → ℤ}
    (hv : ∀ i, Primrec fun x => v x i) :
    ∃ e : X → ℕ, Primrec e ∧ ∀ x, Codes.read (e x) = v x := by
  classical
  let g := fun i x => Nat.pair (v x i).toNat (-(v x i)).toNat
  let u := Function.extend Encodable.encode g (fun _ _ => 0)
  have hu (a : ℕ) : Primrec (u a) := by
    by_cases h : ∃ i : I, Encodable.encode i = a
    · obtain ⟨i,rfl⟩ := h
      unfold u
      rw [Encodable.encode_injective.extend_apply]
      exact Primrec₂.natPair.comp (Primrec.int_toNat.comp (hv i))
        (Primrec.int_toNat.comp (Primrec.int_neg.comp (hv i)))
    · simpa [u, Function.extend, h] using (Primrec.const (α := X) (0:ℕ))
  obtain ⟨e,he,h⟩ := fill (Finset.univ.sup (Encodable.encode (α := I)) + 1) u hu
  refine ⟨e, he,fun x => funext fun i => ?_⟩
  unfold Codes.read
  rw [h _ _ (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)))]
  simp [u, Encodable.encode_injective.extend_apply,g]

theorem matrices {d ℓ : ℕ} {A : X → Family d ℓ}
    (h : ∀ j i l, Primrec (fun x => A x j i l)) :
    ∃ e : X → ℕ, Primrec e ∧ ∀ x, Codes.matrices d ℓ (e x) = A x := by
  obtain ⟨e,he,h'⟩ := encode (v := fun x (p : Fin ℓ × Fin (d+1) × Fin (d+1)) =>
    A x p.1 p.2.1 p.2.2) fun p => h _ _ _
  exact ⟨e,he,fun x => funext fun j => funext fun i => funext fun l =>
    congrFun (h' x) (j,i,l)⟩

end PR
end GC

namespace GC.Test.Codes

/-- Keep every matrix entry fixed except slot zero. The signed value
there becomes -e, the constant term of the equation fixing the index. -/
def pinCode (tail e : ℕ) := Nat.pair (Nat.pair 0 e) tail

theorem pinCode_prim (tail : ℕ) : Primrec (pinCode tail) :=
  Primrec₂.natPair.comp (Primrec₂.natPair.comp (Primrec.const 0) Primrec.id)
    (Primrec.const tail)

variable {I : Type} [Encodable I] {i : I}

theorem read_pin_zero (hi : Encodable.encode i = 0) (tail e : ℕ) :
    read (pinCode tail e) i = -(e:ℤ) := by
  simp [read,hi,entry,pinCode]

theorem read_pin_ne (hi : Encodable.encode i ≠ 0) (a e : ℕ) :
    read (pinCode a.unpair.2 e) i = read a i := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hi
  simp [read,hn,entry,pinCode]

theorem read_pin_const (hi : Encodable.encode i ≠ 0) (tail e : ℕ) :
    read (pinCode tail e) i = read (Nat.pair 0 tail) i := by
  simpa only [Nat.unpair_pair] using read_pin_ne hi (Nat.pair 0 tail) e

end GC.Test.Codes
