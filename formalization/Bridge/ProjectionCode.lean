module

public import Bridge.Quadratize
public import Bridge.Effective

/-! From one representation of a binary relation to uniform integer
matrices. The zeroth homogeneous variable is one. Variable one is the
nonnegative prefix length. One extra equation specializes the index. -/
@[expose] public section
noncomputable section
namespace GC.Quad
open MvPolynomial Sum Test

def fiber (R : ℕ → ℕ → Prop) (z : Fin 2 → ℤ) :=
  ∃ e N : ℕ, z 0 = (e:ℤ) ∧ z 1 = (N:ℤ) ∧ R e N

theorem represent {m : ℕ} {R : ℕ → ℕ → Prop} (p : MvPolynomial (Fin 2 ⊕ Fin m) ℤ)
    (h : ∀ v : Fin 2 → ℕ, R (v 0) (v 1) ↔ ∃ w : Fin m → ℕ,
      eval (Sum.elim (fun i => (v i : ℤ)) fun j => (w j : ℤ)) p = 0) :
    Presented (fiber R) := by
  apply ((Presented.nonneg _).and (Presented.zero p)).ex.congr
  intro z
  constructor
  · rintro ⟨y,hpos,hp⟩
    have hz (i) : 0 ≤ z i := hpos (inl i)
    have hy (i) : 0 ≤ y i := hpos (inr i)
    refine ⟨_,_,(Int.toNat_of_nonneg (hz 0)).symm,(Int.toNat_of_nonneg (hz 1)).symm,
      (h (fun i => (z i).toNat)).mpr ⟨fun i => (y i).toNat,?_⟩⟩
    simpa only [Int.toNat_of_nonneg (hz _),Int.toNat_of_nonneg (hy _)] using hp
  · rintro ⟨e,N,h0,h1,r⟩
    obtain ⟨w,hw⟩ := (h ![e,N]).mp r
    have he : z = fun i => ((![e,N] i : ℕ) : ℤ) := by
      funext i; fin_cases i
      · exact h0
      · exact h1
    rw [he]
    refine ⟨fun i => (w i:ℤ),?_,hw⟩
    rintro (i|j) <;> simp

variable {d : ℕ}
abbrev Mat (d : ℕ) := Fin (d+1) → Fin (d+1) → ℤ
def val (M : Mat d) (x : Fin (d+1) → ℤ) := ∑ i, ∑ j, M i j * (x i * x j)
def unit (a : ℤ) (i j : Fin (d+1)) : Mat d :=
  fun u v => if u = i then if v = j then a else 0 else 0

theorem unit_val (a : ℤ) (i j : Fin (d+1)) (x : Fin (d+1) → ℤ) :
    val (unit a i j) x = a * (x i * x j) := by
  simp [val,unit,ite_mul]

theorem Q.matrix {I : Type} {f : (I → ℤ) → ℤ} (hf : Q f) (r : I → Fin (d+1)) :
    ∃ M : Mat d, ∀ x, x 0 = 1 → val M x = f (x ∘ r) := by
  induction hf with
  | c a => exact ⟨unit a 0 0,fun x hx => by simp [unit_val,hx]⟩
  | x i => exact ⟨unit 1 (r i) 0,fun x hx => by simp [unit_val,hx]⟩
  | prod i j => exact ⟨unit 1 (r i) (r j),fun x _ => by simp [unit_val]⟩
  | add _ _ a b =>
    obtain ⟨M,m⟩ := a
    obtain ⟨N,n⟩ := b
    refine ⟨fun i j => M i j + N i j,fun x hx => ?_⟩
    dsimp only
    rw [← m x hx, ← n x hx]
    simp [val,add_mul,Finset.sum_add_distrib]
  | sub _ _ a b =>
    obtain ⟨M,m⟩ := a
    obtain ⟨N,n⟩ := b
    refine ⟨fun i j => M i j - N i j,fun x hx => ?_⟩
    dsimp only
    rw [← m x hx, ← n x hx]
    simp [val,sub_mul,Finset.sum_sub_distrib]

/-- The convention of §2.1 puts each mixed coefficient above the
diagonal. Do this before using the bilinear test with independent Y. -/
def upper (M : Mat d) : Mat d := fun i j =>
  (if i ≤ j then M i j else 0) + (if i < j then M j i else 0)

def Triangular (M : Mat d) := ∀ i j, j < i → M i j = 0

theorem upper_triangular (M : Mat d) : Triangular (upper M) := by
  intro i j h
  simp [upper,h.not_ge,h.not_gt]

theorem upper_val (M : Mat d) (x : Fin (d+1) → ℤ) : val (upper M) x = val M x := by
  simp only [val,upper,add_mul,Finset.sum_add_distrib]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases le_or_gt i j with h|h
  · simp [h,h.not_gt]
  · simp [h,h.not_ge,mul_comm (x j) (x i)]

def pin (s : Fin (d+1)) (e : ℕ) : Mat d :=
  fun i j => unit 1 0 s i j - unit (e : ℤ) 0 0 i j

theorem pin_val (s : Fin (d+1)) (e : ℕ) (x : Fin (d+1) → ℤ) (h : x 0 = 1) :
    val (pin s e) x = 0 ↔ x s = (e : ℤ) := by
  have eq : val (pin s e) x = val (unit 1 0 s) x - val (unit (e:ℤ) 0 0) x := by
    simp [val,pin,sub_mul,Finset.sum_sub_distrib]
  simp [eq,unit_val,h,sub_eq_zero]

theorem pin_prim (s i j : Fin (d+1)) : Primrec (fun e => pin s e i j) := by
  apply PR.sub (Primrec.const _)
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [unit,hi,hj]
  all_goals first | exact Primrec.int_natCast | exact Primrec.const _

theorem pin_triangular (s : Fin (d+1)) (e : ℕ) : Triangular (pin s e) := by
  intro i j h
  have hi : i ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) h)
  simp [pin,unit,hi]

def Realizes (R : ℕ → ℕ → Prop) {d ℓ : ℕ} (A : ℕ → Family d ℓ) (r : Fin (d+1)) :=
  ∀ e t, (∃ k, solution (A e) k ∧ k r = t) ↔ ∃ N : ℕ, t = (N:ℤ) ∧ R e N

theorem specialize {R : ℕ → ℕ → Prop} (h : Presented (fiber R)) :
    ∃ (d ℓ : ℕ) (r : Fin (d+1)) (tail : ℕ),
      r.val = 1 ∧
      (∀ e j, Triangular (Codes.matrices d (ℓ+1) (Codes.pinCode tail e) j)) ∧
      Realizes R (fun e => Codes.matrices d (ℓ+1) (Codes.pinCode tail e)) r := by
  classical
  obtain ⟨I,J,hI,hJ,F,hF,q⟩ := h
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let d := 2 + Fintype.card I
  let ℓ := Fintype.card J
  let a : Fin 2 ⊕ I ≃ Fin d :=
    (Equiv.sumCongr (Equiv.swap 0 1) (Fintype.equivFin I)).trans finSumFinEquiv
  let b : J ≃ Fin ℓ := Fintype.equivFin J
  let r := fun i => (a i).succ
  choose M hM using fun j => (hF j).matrix r
  let A : ℕ → Family d (ℓ+1) := fun e =>
    Fin.cons (pin (r (inl 0)) e) (fun j => upper (M (b.symm j)))
  have sol (e : ℕ) (k : Fin (d+1) → ℤ) : solution (A e) k ↔
      k 0 = 1 ∧ k (r (inl 0)) = (e:ℤ) ∧ ∀ j, F j (k ∘ r) = 0 := by
    change (k 0 = 1 ∧ ∀ j, val (A e j) k = 0) ↔ _
    constructor
    · rintro ⟨hk,hs⟩
      refine ⟨hk,(pin_val _ _ _ hk).mp (by simpa [A] using hs 0),fun j => ?_⟩
      rw [← hM j k hk]
      simpa [A,upper_val] using hs (b j).succ
    · rintro ⟨hk,hp,hf⟩
      refine ⟨hk,?_⟩
      intro j
      cases j using Fin.cases with
      | zero => simpa [A] using (pin_val _ _ _ hk).mpr hp
      | succ j => simpa [A,upper_val,hM _ k hk] using hf (b.symm j)
  obtain ⟨c,hc⟩ := Codes.matrices_onto (A 0)
  have same (e : ℕ) : Codes.matrices d (ℓ+1) (Codes.pinCode c.unpair.2 e) = A e := by
    funext j i l
    by_cases h : Encodable.encode (j,i,l) = 0
    · have t : (j,i,l) = (0,0,0) := Encodable.encode_injective (by exact h)
      obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj t |>.imp_right Prod.mk.inj
      rw [Codes.matrices,Codes.read_pin_zero h]
      have hn : r (inl 0) ≠ 0 := Fin.succ_ne_zero _
      simp [A,pin,unit,Ne.symm hn]
    · unfold Codes.matrices
      rw [Codes.read_pin_ne h]
      change Codes.matrices d (ℓ+1) c j i l = _
      rw [hc]
      cases j using Fin.cases with
      | zero =>
        have hn : i ≠ 0 ∨ l ≠ 0 := by
          by_contra! he
          apply h
          rw [he.1,he.2]
          rfl
        rcases hn with hi|hl
        · simp [A,pin,unit,hi]
        · simp [A,pin,unit,hl]
      | succ j => simp [A]
  refine ⟨d,ℓ,r (inl 1),c.unpair.2,?_,?_,?_⟩
  · simp [r,a,Equiv.swap_apply_right]; rfl
  · intro e j
    rw [same]
    cases j using Fin.cases with
    | zero => simpa [A] using pin_triangular (r (inl 0)) e
    | succ j => simpa [A] using upper_triangular (M (b.symm j))
  simp only [same]
  intro e t
  constructor
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨-,hp,hf⟩ := (sol _ _).mp hk
    have hrel := (q (k ∘ r ∘ inl)).mpr ⟨k ∘ r ∘ inr,by
      have hh : Sum.elim (k ∘ r ∘ inl) (k ∘ r ∘ inr) = k ∘ r := by
        funext i; cases i <;> rfl
      rwa [hh]⟩
    obtain ⟨e',N,h0,h1,hR⟩ := hrel
    have he : e' = e := Int.ofNat_inj.mp (h0.symm.trans hp)
    exact ⟨N,h1,he ▸ hR⟩
  · rintro ⟨N,rfl,hR⟩
    let z : Fin 2 → ℤ := ![(e:ℤ),N]
    obtain ⟨y,hy⟩ := (q z).mp ⟨e,N,rfl,rfl,hR⟩
    let k : Fin (d+1) → ℤ := Fin.cons 1 (Sum.elim z y ∘ a.symm)
    have eq : k ∘ r = Sum.elim z y := by funext i; simp [k,r]
    refine ⟨k,(sol _ _).mpr ⟨by simp [k],congrFun eq (inl 0),?_⟩,congrFun eq (inl 1)⟩
    rwa [eq]

end GC.Quad
