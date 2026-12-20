module

public import Bridge.Param
public import Bridge.Conjugacy

/-! Effective families of affine-in-control systems. For a row of
total degree d+1 the coefficients of the controls have degree at most d.
All finite dimensions here are independent of the integer parameter. -/
@[expose] public section
noncomputable section
open Finset
namespace GC
variable {n m d k : ℕ}

def AffRow (n m d : ℕ) (f : ℕ → Vec m → Vec n → ℝ) :=
  ∃ (c : ℕ → Vec n → ℝ) (b : Fin m → ℕ → Vec n → ℝ),
    Param n (d+1) c ∧ (∀ j, Param n d (b j)) ∧
      ∀ e w x, f e w x = c e x + ∑ j, w j * b j e x

namespace AffRow
variable {f g : ℕ → Vec m → Vec n → ℝ} {a : ℕ → Vec n → ℝ}

theorem pure (h : Param n (d+1) a) : AffRow n m d (fun e _ x => a e x) :=
  ⟨a,fun _ _ _ => 0,h,fun _ => Param.zero,by simp⟩

theorem zero : AffRow n m d (fun _ _ _ => 0) := pure Param.zero

theorem input (i : Fin m) : AffRow n m d (fun _ w _ => w i) := by
  refine ⟨fun _ _ => 0,fun j _ _ => if j = i then 1 else 0,Param.zero,?_,?_⟩
  · intro j
    dsimp only
    split_ifs
    · simpa using Param.rat (n := n) (d := d) 1
    · exact Param.zero
  · simp [mul_ite]

theorem add (h : AffRow n m d f) (l : AffRow n m d g) :
    AffRow n m d (fun e w x => f e w x + g e w x) := by
  obtain ⟨p,b,hp,hb,ep⟩ := h
  obtain ⟨q,c,hq,hc,eq⟩ := l
  refine ⟨_,_,hp.add hq,fun j => (hb j).add (hc j),fun e w x => ?_⟩
  simp only [ep,eq,mul_add,sum_add_distrib]
  ring

theorem neg (h : AffRow n m d f) : AffRow n m d (fun e w x => -f e w x) := by
  obtain ⟨p,b,hp,hb,ep⟩ := h
  refine ⟨_,_,hp.neg,fun j => (hb j).neg,fun e w x => ?_⟩
  simp [ep,add_comm]

theorem sub (h : AffRow n m d f) (l : AffRow n m d g) :
    AffRow n m d (fun e w x => f e w x - g e w x) := by
  simpa [sub_eq_add_neg] using h.add l.neg

theorem times (h : AffRow n m d f) (l : Param n k a) :
    AffRow n m (d+k) (fun e w x => f e w x * a e x) := by
  obtain ⟨p,b,hp,hb,ep⟩ := h
  refine ⟨fun e x => p e x * a e x,_,?_,fun j => (hb j).mul l,fun e w x => ?_⟩
  · simpa [Nat.add_right_comm d 1 k] using hp.mul l
  · simp only [ep,add_mul,sum_mul,mul_assoc]

theorem left (l : Param n k a) (h : AffRow n m d f) :
    AffRow n m (d+k) (fun e w x => a e x * f e w x) := by
  simpa only [mul_comm] using h.times l

theorem sum {I : Type} [Fintype I] {u : I → ℕ → Vec m → Vec n → ℝ}
    (h : ∀ i, AffRow n m d (u i)) : AffRow n m d (fun a w x => ∑ i, u i a w x) := by
  classical
  generalize (univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simpa using (zero (n := n) (m := m) (d := d))
  | @insert i s hi ih => simpa [sum_insert hi] using (h i).add ih

end AffRow

namespace Multi

def Uniform (S : ℕ → Multi n m) : Prop :=
  (∀ i, Param n 2 (fun e x => (S e).g x i)) ∧
  (∀ i j, Param n 1 (fun e x => ((S e).b + (S e).L x) (Pi.single j 1) i))

/-- Recover the continuous linear maps from affine scalar rows. -/
theorem ofRows {F : ℕ → Vec m → Vec n → Vec n}
    (h : ∀ i, AffRow n m 1 (fun e w x => F e w x i)) :
    ∃ S : ℕ → Multi n m, Uniform S ∧ ∀ e, (S e).field = F e := by
  choose c b hc hb eq using h
  choose L hL using fun i j e => ((hb i j).poly e).lowDegree.2 le_rfl
  let B (e) : Vec m →L[ℝ] Vec n :=
    ContinuousLinearMap.pi fun i =>
      ∑ j, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).smulRight (b i j e 0)
  let D (e) : Vec n →L[ℝ] Vec m →L[ℝ] Vec n :=
    LinearMap.toContinuousLinearMap {
      toFun := fun x => ContinuousLinearMap.pi fun i => ∑ j,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).smulRight (L i j e x)
      map_add' := by
        intro x y
        ext w i
        simp [mul_add,sum_add_distrib]
      map_smul' := by
        intro a x
        ext w i
        simp [mul_sum,mul_left_comm] }
  have act (e x w i) : (B e + D e x) w i = ∑ j, w j * b i j e x := by
    have dx : D e x = ContinuousLinearMap.pi (φ := fun _ : Fin n => ℝ) (fun i => ∑ j,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).smulRight (L i j e x)) :=
      rfl
    simp [dx,B,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [hL i j e x]
    ring
  have cols (e x i j) : (B e + D e x) (Pi.single j 1) i = b i j e x := by
    simp [act,Pi.single_apply]
  let S (e) : Multi n m := {
    g := fun x i => c i e x
    b := B e
    L := D e
    hg := fun i => (hc i).poly e
    hB := fun i j => by simp only [cols]; exact (hb i j).poly e }
  refine ⟨S,⟨hc,fun i j => ?_⟩,?_⟩
  · simp only [S,cols]
    exact hb i j
  · intro e
    funext w x i
    exact (congrArg (c i e x + ·) (act e x w i)).trans (eq i e w x).symm

end Multi
end GC
