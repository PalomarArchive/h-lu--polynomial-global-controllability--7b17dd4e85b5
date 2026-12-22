module

public import Bridge.DampedPaths
public import Bridge.Hierarchy

/-! A total coding of integer matrices of fixed finite shape. An integer
entry is a difference of two naturals. All operations used in the
quantifier-free predicate are primitive recursive. -/
@[expose] public section
namespace GC.Test.Codes
open Finset Arithmetic Encodable

def entry : ℕ → ℕ → ℕ
  | 0,e => e.unpair.1
  | i+1,e => entry i e.unpair.2

theorem entry_rec (i : ℕ) : Primrec (entry i) := by
  induction i with
  | zero => exact Primrec.fst.comp Primrec.unpair
  | succ i ih => exact ih.comp (Primrec.snd.comp Primrec.unpair)

theorem fill (n : ℕ) (g : ℕ → ℕ) : ∃ e, ∀ i < n, entry i e = g i := by
  induction n generalizing g with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨e,he⟩ := ih (fun i => g (i+1))
    refine ⟨Nat.pair (g 0) e,?_⟩
    rintro (_|i) hi
    · simp [entry]
    · simpa [entry] using he i (by omega)

variable {ι : Type} [Encodable ι]
def read (e : ℕ) (i : ι) : ℤ :=
  let p := (entry (Encodable.encode i) e).unpair
  (p.1:ℤ) - p.2

theorem onto [Fintype ι] (v : ι → ℤ) : ∃ e, read e = v := by
  let g := fun i => Nat.pair (v i).toNat (-(v i)).toNat
  obtain ⟨e,he⟩ := fill (univ.sup (Encodable.encode (α := ι)) + 1) (Function.extend Encodable.encode g (fun _ => 0))
  refine ⟨e,funext fun i => ?_⟩
  unfold read
  rw [he _ (Nat.lt_succ_of_le (le_sup (mem_univ i))),encode_injective.extend_apply]
  simp [g]

variable {X : Type} [Primcodable X] {f g : X → ℤ}

def Signed (f : X → ℤ) :=
  ∃ a b : X → ℕ, Primrec a ∧ Primrec b ∧ ∀ x, f x = (a x : ℤ) - b x

theorem Signed.read_entry {e : X → ℕ} (he : Primrec e) (i : ι) :
    Signed (fun x => read (e x) i) := by
  have hp := Primrec.unpair.comp ((entry_rec (Encodable.encode i)).comp he)
  exact ⟨_,_,Primrec.fst.comp hp,Primrec.snd.comp hp,fun _ => rfl⟩

theorem Signed.add (hf : Signed f) (hg : Signed g) : Signed (fun x => f x + g x) := by
  obtain ⟨a,b,ha,hb,h⟩ := hf
  obtain ⟨c,d,hc,hd,k⟩ := hg
  refine ⟨_,_,Primrec.nat_add.comp ha hc,Primrec.nat_add.comp hb hd,fun x => ?_⟩
  simp only [h,k,Nat.cast_add]
  ring

theorem Signed.mul (hf : Signed f) (hg : Signed g) : Signed (fun x => f x * g x) := by
  obtain ⟨a,b,ha,hb,h⟩ := hf
  obtain ⟨c,d,hc,hd,k⟩ := hg
  refine ⟨_,_,Primrec.nat_add.comp (Primrec.nat_mul.comp ha hc) (Primrec.nat_mul.comp hb hd),
    Primrec.nat_add.comp (Primrec.nat_mul.comp ha hd) (Primrec.nat_mul.comp hb hc),fun x => ?_⟩
  simp only [h,k,Nat.cast_add,Nat.cast_mul]
  ring

theorem Signed.sum {J : Type} [Fintype J] {u : J → X → ℤ} (h : ∀ i, Signed (u i)) :
    Signed (fun x => ∑ i, u i x) := by
  classical
  generalize (univ : Finset J) = s
  induction s using Finset.induction_on with
  | empty => exact ⟨_,_,Primrec.const 0,Primrec.const 0,by simp⟩
  | @insert i s hi ih => simpa [sum_insert hi] using (h i).add ih

theorem Signed.eq_nat (hf : Signed f) (n : ℕ) : PrimrecPred (fun x => f x = (n:ℤ)) := by
  obtain ⟨a,b,ha,hb,h⟩ := hf
  apply (Primrec.eq.comp ha (Primrec.nat_add.comp (Primrec.const n) hb)).of_eq
  intro x
  rw [h]
  omega

theorem Signed.large (hf : Signed f) {b : X → ℕ} (hb : Primrec b) :
    PrimrecPred (fun x => (b x : ℤ) < |f x|) := by
  obtain ⟨a,c,ha,hc,h⟩ := hf
  apply ((Primrec.nat_lt.comp (Primrec.nat_add.comp hb hc) ha).or
    (Primrec.nat_lt.comp (Primrec.nat_add.comp hb ha) hc)).of_eq
  intro x
  rw [h]
  rw [abs_eq_max_neg]
  omega

theorem all_rec {J : Type} [Fintype J] {P : J → X → Prop} (h : ∀ j, PrimrecPred (P j)) :
    PrimrecPred (fun x => ∀ j, P j x) := by
  classical
  suffices ∀ s : Finset J, PrimrecPred (fun x => ∀ j ∈ s, P j x) by simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact (Primrec.eq.comp (Primrec.const (0:ℕ)) (Primrec.const 0)).of_eq (by simp)
  | @insert j s hj ih => simpa using (h j).and ih

variable {d ℓ : ℕ}
def matrices (d ℓ e : ℕ) : Family d ℓ := fun j i l => read e (j,i,l)

theorem matrices_onto (A : Family d ℓ) : ∃ e, matrices d ℓ e = A := by
  obtain ⟨e,he⟩ := onto (fun p : Fin ℓ × Fin (d+1) × Fin (d+1) => A p.1 p.2.1 p.2.2)
  exact ⟨e,by funext j i l; unfold matrices; rw [he]⟩

abbrev Data := ℕ × ℕ × ℕ
def test (ℓ : ℕ) (r : Fin (d+1)) (z : Data) :=
  solution (matrices d ℓ z.1) (read z.2.2) ∧ (z.2.1:ℤ) < |read z.2.2 r|

theorem test_rec (ℓ : ℕ) (r : Fin (d+1)) : PrimrecPred (test ℓ r) := by
  have hk (i : Fin (d+1)) : Signed (fun z : Data => read z.2.2 i) :=
    Signed.read_entry (Primrec.snd.comp Primrec.snd) i
  have ha (j i l) : Signed (fun z : Data => matrices d ℓ z.1 j i l) :=
    Signed.read_entry Primrec.fst (j,i,l)
  have hv (j) : Signed (fun z : Data => ∑ i, ∑ l,
      matrices d ℓ z.1 j i l * (read z.2.2 i * read z.2.2 l)) := by
    apply Signed.sum (u := fun i (z : Data) => ∑ l,
      matrices d ℓ z.1 j i l * (read z.2.2 i * read z.2.2 l))
    intro i
    exact Signed.sum (u := fun l (z : Data) => matrices d ℓ z.1 j i l *
      (read z.2.2 i * read z.2.2 l)) (fun l => (ha j i l).mul ((hk i).mul (hk l)))
  have hq := all_rec (fun j => (hv j).eq_nat 0)
  unfold test solution
  simpa using (((hk 0).eq_nat 1).and hq).and
    ((hk r).large (Primrec.fst.comp Primrec.snd))

theorem projection_pi (ℓ : ℕ) (r : Fin (d+1)) :
    Pi2 (fun e => Unbounded (matrices d ℓ e) r) := by
  refine ⟨test ℓ r,(test_rec ℓ r).computablePred,?_⟩
  intro e
  apply forall_congr'
  intro B
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨a,rfl⟩ := onto k
    exact ⟨a,hk⟩
  · rintro ⟨a,ha⟩
    exact ⟨read a,ha⟩

/-- Classification upper bounds on the concrete degree-four family,
indexed by all integer matrices of the specified shape. -/
theorem damped_upper (ℓ : ℕ) (r : Fin (d+1)) :
    Pi2 (fun e => Global (damped (matrices d ℓ e) r)) ∧
    Sigma2 (fun e => ¬ Global (damped (matrices d ℓ e) r)) ∧
    Pi2 (fun e => Prescribed (damped (matrices d ℓ e) r)) ∧
    Sigma2 (fun e => ¬ Prescribed (damped (matrices d ℓ e) r)) := by
  simp only [Sigma2,not_not,(proposition_3_4 _ _).1,(proposition_3_4 _ _).2]
  exact ⟨projection_pi ℓ r,projection_pi ℓ r,projection_pi ℓ r,projection_pi ℓ r⟩

end GC.Test.Codes
