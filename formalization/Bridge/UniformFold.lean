module

public import Bridge.AffineRows

/-! The rotation construction is uniform in the index of the system.
The same computable output code works for both time conventions. -/
@[expose] public section
noncomputable section
namespace GC

namespace Multi
variable {n m p : ℕ} {S : ℕ → Multi n m} (h : m ≤ p*2)

theorem Uniform.old (u : Uniform S) (i : Fin n) :
    Param (Dim n p) 2 (fun e x => (S e).field (cut h (output x)) (decode x).1.1 i) := by
  let s := fun x : Vec (Dim n p) => (decode (n := n) (p := p) x).1.1
  have hx : ∀ j, QPoly (Dim n p) 1 (fun x => s x j) := fun j => .var _
  simp_rw [field_apply]
  refine ((u.1 i).subst hx).add ?_
  exact Param.sum (u := fun j e x => cut h (output x) j *
    ((S e).b + (S e).L (s x)) (Pi.single j 1) i)
    (fun j => (Param.fixed (output_cut h j)).mul ((u.2 i j).subst hx))

theorem Uniform.drift (u : Uniform S) (i : Fin (Dim n p)) :
    Param (Dim n p) 2 (fun e x => (S e).drift h x i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Multi.drift,encode,Fin.snoc_last]
    exact Param.zero
  · simp only [Multi.drift,encode,Fin.snoc_castSucc]
    refine Fin.addCases (m := n) (n := p*2) (fun l => ?_) (fun r => ?_) j
    · simp only [Fin.append_left]
      exact u.old h l
    · simp only [Fin.append_right]
      exact .fixed (plane_poly r)

end Multi

namespace Target

/-- Actual positive trajectories and a pair excluded even with arbitrary
controls on the negative instances. Neither implication uses an
approximate reachability predicate. -/
def Implements (k : ℕ) (P : ℕ → Prop) (c : ℕ → ℕ) :=
  Primrec c ∧ ∀ e, driftOK (k+1) (c e) ∧
    (P e → ∀ x y, ∀ T > 0, Trajectory (restricted k (c e)) x T y) ∧
    (¬P e → ∃ x y, ∀ T ≥ 0, ¬AnyTransfer (restricted k (c e)) x T y)

theorem Implements.cases {k : ℕ} {P : ℕ → Prop} {c : ℕ → ℕ} (h : Implements k P c) (e : ℕ) :
    driftOK (k+1) (c e) ∧ (P e ↔ Global (restricted k (c e))) ∧
      (P e ↔ Prescribed (restricted k (c e))) := by
  obtain ⟨valid,pos,neg⟩ := h.2 e
  have yes (hp : P e) : Prescribed (restricted k (c e)) :=
    fun x y t ht => (restricted_trajectory valid x y t).mpr (pos hp x y t ht)
  have rev (hg : Global (restricted k (c e))) : P e := by
    by_contra hn
    obtain ⟨x,y,hxy⟩ := neg hn
    obtain ⟨t,ht,hr⟩ := hg x y
    obtain ⟨_,u,γ,_,_,s,f,a,b⟩ := (restricted_trajectory valid x y t).mp hr
    exact hxy t ht ⟨u,γ,s,f,a,b⟩
  exact ⟨valid,⟨fun hp => (yes hp).global,rev⟩,⟨yes, fun hp => rev hp.global⟩⟩

/-- Equation (A.8) with the scalar input set to zero, before clearing
denominators. The entries of the planes are interleaved and α is last. -/
def rotate {n m : ℕ} (F : Vec m → Vec n → Vec n) (x : Vec (fixedDim n m)) :=
  let z : Space n (pairs m) := decode x
  let w := z.1.2 - z.2 • Rotations.center (pairs m)
  encode ((F (cut (show m ≤ pairs m * 2 by unfold pairs; omega) w) z.1.1,
    z.2 • Rotations.omega (pairs m) w),0)

def CompiledDrift {n m : ℕ} (c : ℕ → ℕ) (b : ℕ) (F : ℕ → Vec m → Vec n → Vec n) :=
  ∀ a, drift (fixedDim n m) (Denumerable.ofNat Drift (c a)) =
    fun x => (b:ℝ) • rotate (F a) x

theorem compile_fold {n m : ℕ} {P : ℕ → Prop} {S : ℕ → Multi n m}
    (h : Multi.Uniform S) (ht : ∀ e, Transfer (P e) (S e).field) :
    ∃ c, Implements (n+pairs m*2) P c ∧ ByTemplate c ∧
      ∃ b, 0 < b ∧ CompiledDrift c b (fun a => (S a).field) := by
  have hcut : m ≤ pairs m * 2 := by unfold pairs; omega
  obtain ⟨b,c,hb,hc,he,e⟩ := uniform_drift (G := fun a => (S a).drift hcut) (h.drift hcut)
  refine ⟨c,⟨hc,fun a => ⟨(e a).1,?_⟩⟩,he,b,hb,fun a => (e a).2⟩
  have eq : restricted (n+pairs m*2) (c a) = lastSystem ((S a).scaled hcut b) := by
    unfold restricted
    rw [(e a).2]
    rfl
  refine ⟨?_,by rw [eq]; exact fun hn => (S a).no_transfer hcut hb ((ht a).no hn)⟩
  intro hp x y t ht'
  apply (restricted_trajectory (e a).1 x y t).mp
  rw [eq]
  exact ((S a).scaled_equiv hcut hb).2.mpr
    ((S a).fold_positive hcut (ht a).patch ((ht a).yes hp)) x y t ht'

end Target
end GC
