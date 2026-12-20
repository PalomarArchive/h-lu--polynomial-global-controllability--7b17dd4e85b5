module

public import Bridge.Rational

/-! The A.3–A.4 transfer in real coordinates, in the direction used
for hardness. The negative case projects onto a continuous effective
input, which need not be piecewise constant. -/

@[expose] public section
noncomputable section
open Set Function
namespace GC
open Rotations

variable {E U V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : U → E → E} {s t : E} {T : ℝ}

theorem Reach.reindex {H : V → E → E} (r : V → U) (hr : Surjective r)
    (he : ∀ v x, H v x = F (r v) x) (h : Reach F s T t) : Reach H s T t := by
  obtain ⟨w,rfl,hw⟩ := h
  induction hw with
  | nil => exact .refl _ _
  | @cons x y z u d w hd hs _ ih =>
    obtain ⟨v,rfl⟩ := hr u
    rw [← funext (he v)] at hs
    exact (Reach.single hs).trans ih

/-- Sufficient for the negative direction. A barrier valid for bounded
measurable controls applies, in particular, to these continuous inputs. -/
def Barrier [TopologicalSpace U] (F : U → E → E) : Prop :=
  ∃ K : Set E, K.Nonempty ∧ Kᶜ.Nonempty ∧
    ∀ (T : ℝ), 0 ≤ T → ∀ (u : ℝ → U) (x : ℝ → E), ContinuousOn u (Icc 0 T) →
      (∀ s ∈ Icc 0 T, HasDerivWithinAt x (F (u s) (x s)) (Icc 0 T) s) →
      x 0 ∈ K → x T ∈ K

def pairs (m : ℕ) := (m+1)/2
def fixedDim (n m : ℕ) := Dim n (pairs m)

namespace Multi
variable {n m p : ℕ} (S : Multi n m) (h : m ≤ p*2)

theorem fold_positive (hn : NoPatch (aug S.field)) (hc : Prescribed S.field) :
    Prescribed (S.plant h).folded := by
  apply (S.plant h).exact_fold rfl rfl (Poly.paths_vec S.hg)
  · intro D _ _ _ φ a hd hi ht
    apply hn D φ a hd hi
    intro u
    obtain ⟨y,rfl⟩ := cut_surj h u
    exact ht y
  · intro x y t ht
    exact (hc x y t ht).reindex (cut h) (cut_surj h) (S.multi_apply h)

theorem fold_negative (hb : Barrier S.field) : ¬Global (S.plant h).folded := by
  obtain ⟨K,⟨x,hx⟩,⟨z,hz⟩,hk⟩ := hb
  have inv {a b : Space n p} {w} (hr : Run (S.plant h).folded a w b) :
      a.1.1 ∈ K → b.1.1 ∈ K := by
    induction hr with
    | nil => exact id
    | @cons a b c v d w hd k _ ih =>
      obtain ⟨_,γ,rfl,rfl,hγ⟩ := k
      let u := fun s => cut h ((γ s).1.2 - (γ s).2 • center p)
      have hu : ContinuousOn u (Icc 0 d) :=
        (cut h).continuous.comp_continuousOn
          (hγ.cont.fst.snd.sub (hγ.cont.snd.smul continuousOn_const))
      exact fun h0 => ih (hk d hd.le u (fun s => (γ s).1.1) hu
        (fun s hs => deriv_fst (deriv_fst (hγ s hs))) h0)
  intro hgc
  obtain ⟨_,_,w,_,hr⟩ := hgc ((x,0),0) ((z,0),0)
  exact hz (inv hr hx)

def scaled (S : Multi n m) (h : m ≤ p*2) (a : ℕ) (x : Vec (Dim n p)) :=
  (a:ℝ) • S.drift h x

theorem scaled_field (a : ℕ) (v : ℝ) (x : Space n p) :
    lastSystem (S.scaled h a) (a*v) (coords n p x) =
      (a:ℝ) • coords n p ((S.plant h).folded v x) := by
  have e : (S.plant h).folded v x = (S.plant h).folded 0 x + ((0,0),v) := by
    simp [Plant.folded,Prod.mk_add_mk]
  have e₀ : S.drift h (coords n p x) = coords n p ((S.plant h).folded 0 x) := by
    change encode ((S.plant h).folded 0 (decode (encode x))) = _
    rw [decode_encode]
    rfl
  have e₁ : coords n p ((0,0),v) = v • Pi.single (Fin.last (n+p*2)) (1:ℝ) := encode_input v
  rw [e,map_add,e₁,smul_add,← mul_smul]
  unfold lastSystem scaled
  rw [e₀]

theorem scaled_equiv {a : ℕ} (ha : 0 < a) :
    (Global (lastSystem (S.scaled h a)) ↔ Global (S.plant h).folded) ∧
    (Prescribed (lastSystem (S.scaled h a)) ↔ Prescribed (S.plant h).folded) := by
  have hp : (0:ℝ) < a := by exact_mod_cast ha
  exact time_properties (coords n p) hp (Equiv.mulLeft₀ _ hp.ne') (S.scaled_field h a)

/-- A.3–A.4, including a single choice of the drift for *both* time
conventions. All the extra states, including the spare component if m is
odd, occur on both sides of the universal endpoint quantifiers. -/
theorem integer_fold :
    ∃ g : Vec (fixedDim n m) → Vec (fixedDim n m),
      (∀ i, ZPoly (fixedDim n m) 2 (fun x => g x i)) ∧
      (NoPatch (aug S.field) → Prescribed S.field →
        ∀ x y, ∀ T > 0, Trajectory (lastSystem g) x T y) ∧
      (Barrier S.field → ¬ Global (lastSystem g) ∧ ¬ Prescribed (lastSystem g)) := by
  have hm : m ≤ pairs m * 2 := by unfold pairs; omega
  obtain ⟨a,ha,hg⟩ := QPoly.common (G := S.drift hm) (S.drift_poly hm)
  refine ⟨S.scaled hm a,hg,?_,?_⟩
  · intro hn hc x y T ht
    have hpres := (S.scaled_equiv hm ha).2.mpr (S.fold_positive hm hn hc)
    have dg : Continuous (S.scaled hm a) :=
      (Poly.paths_vec (G := S.scaled hm a) hg).smooth.continuous
    exact (hpres x y T ht).trajectory (fun u => dg.add continuous_const)
  · intro hb
    have he := (S.scaled_equiv hm ha).1
    have hneg := mt he.mp (S.fold_negative hm hb)
    exact ⟨hneg,fun hp => hneg hp.global⟩

end Multi
end GC
