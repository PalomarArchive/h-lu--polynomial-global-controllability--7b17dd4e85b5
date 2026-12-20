module

public import Bridge.Amplitudes

/-! Negative direction of the fold, including integer time dilation.
There is no regularity restriction on the last input in this obstruction.
Only trajectories absolutely continuous throughout the interval count. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
namespace GC
open Rotations

def AnyTransfer {U E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : U → E → E) (p : E) (T : ℝ) (q : E) :=
  ∃ (u : ℝ → U) (γ : ℝ → E), γ 0 = p ∧ γ T = q ∧
    AbsolutelyContinuousOnInterval γ 0 T ∧ AEFlow F u γ 0 T

namespace Multi
variable {n m p : ℕ} (S : Multi n m) (h : m ≤ p*2)

def base : Vec (Dim n p) →L[ℝ] Vec n :=
  (ContinuousLinearMap.fst ℝ (Vec n) (Planes p)).comp
    ((ContinuousLinearMap.fst ℝ (Vec n × Planes p) ℝ).comp
      (coords n p).symm.toContinuousLinearMap)

def actual (h : m ≤ p*2) (z : Vec (Dim n p)) := cut h (output z)

theorem actual_cont : Continuous (actual (n := n) h) := by
  have hc : Continuous (decode (n := n) (p := p)) := (coords n p).symm.continuous
  exact (cut h).continuous.comp (hc.fst.snd.sub (hc.snd.smul continuous_const))

theorem projection (a : ℕ) (ha : (0:ℝ) < a) (u : ℝ) (z : Vec (Dim n p)) :
    base (lastSystem (S.scaled h a) u z) = (a:ℝ) • S.field (actual h z) (base z) := by
  obtain ⟨x,rfl⟩ := (coords n p).surjective z
  have e := S.scaled_field h a (u/a) x
  rw [mul_div_cancel₀ _ ha.ne'] at e
  rw [e,map_smul]
  have hb (w : Space n p) : base (coords n p w) = w.1.1 := by
    change ((coords n p).symm (coords n p w)).1.1 = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [hb,hb]
  unfold actual output
  have ed : decode (coords n p x) = x := decode_encode x
  rw [ed]
  rfl

theorem no_transfer {a : ℕ} (ha : 0 < a) (hb : Barrier S.field) :
    ∃ x y, ∀ T ≥ 0, ¬AnyTransfer (lastSystem (S.scaled h a)) x T y := by
  obtain ⟨K,⟨p₀,hp⟩,⟨q₀,hq⟩,hk⟩ := hb
  let lift := fun v : Vec n => coords n p ((v,0),0)
  have hl (v : Vec n) : base (lift v) = v := by
    change ((coords n p).symm (coords n p ((v,0),0))).1.1 = v
    rw [ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨lift p₀,lift q₀,?_⟩
  rintro T ht ⟨u,γ,h₀,hT,hac,hd⟩
  have ha' : (0:ℝ) < a := by positivity
  let x := base (n := n) (p := p) ∘ γ
  let w := actual h ∘ γ
  have hx : AbsolutelyContinuousOnInterval x 0 T :=
    base.lipschitzWith.comp_absolutelyContinuousOnInterval hac
  have hc : ContinuousOn γ (Icc 0 T) := by simpa [uIcc_of_le ht] using hac.continuousOn
  have hw : ContinuousOn w (Icc 0 T) := (actual_cont h).comp_continuousOn hc
  have hc' : ContinuousOn x (Icc 0 T) := base.continuous.comp_continuousOn hc
  have hg := (Poly.paths_vec S.hg).smooth.continuous
  have hv : ContinuousOn (fun s => (a:ℝ) • S.field (w s) (x s)) (Icc 0 T) := by
    unfold field
    exact (show ContinuousOn (fun _ : ℝ => (a:ℝ)) (Icc 0 T) from continuousOn_const).smul ((hg.comp_continuousOn hc').add
      ((continuousOn_const.add (S.L.continuous.comp_continuousOn hc')).clm_apply hw))
  have dx := classical_rhs hv ht hx (by
    filter_upwards [hd] with s hs hmem
    have d := base.hasFDerivAt.comp_hasDerivAt s (hs (Ioo_subset_Icc_self hmem))
    rw [S.projection h a ha'] at d
    exact d)
  let ρ := fun s : ℝ => s / a
  have hm : MapsTo ρ (Icc 0 (T*a)) (Icc 0 T) := by
    rintro s ⟨h₁,h₂⟩
    exact ⟨div_nonneg h₁ ha'.le,(div_le_iff₀ ha').mpr h₂⟩
  have hfinal := hk (T*a) (mul_nonneg ht ha'.le) (w ∘ ρ) (x ∘ ρ)
    (hw.comp (by unfold ρ; fun_prop) hm)
    (fun s hs => by
      simpa [Function.comp_def,ρ,ha'.ne',smul_smul] using (dx _ (hm hs)).scomp
        (h := ρ) s ((hasDerivAt_id' s).div_const (a:ℝ)).hasDerivWithinAt hm)
    (by simpa [x,ρ,h₀,hl] using hp)
  exact hq (by simpa [x,ρ,hT,ha'.ne',hl] using hfinal)

/-- Combined dynamic consequence of A.3–A.4. This is an existence theorem
about folding each given rational multi-input system. It does not assert
computability of a transformation on Gödel codes. -/
theorem integer_bridge :
    ∃ g : Vec (fixedDim n m) → Vec (fixedDim n m),
      (∀ i, ZPoly (fixedDim n m) 2 (fun x => g x i)) ∧
      (NoPatch (aug S.field) → Prescribed S.field →
        ∀ x y, ∀ T > 0, Trajectory (rational (lastSystem g)) x T y) ∧
      (Barrier S.field → ∃ x y, ∀ T ≥ 0, ¬ AnyTransfer (lastSystem g) x T y) := by
  have hm : m ≤ pairs m * 2 := by unfold pairs; omega
  obtain ⟨a,ha,hg⟩ := QPoly.common (G := S.drift hm) (S.drift_poly hm)
  refine ⟨S.scaled hm a,hg,?_,S.no_transfer hm ha⟩
  intro hn hc x y T ht
  have dg : Continuous (S.scaled hm a) :=
    (Poly.paths_vec (G := S.scaled hm a) hg).smooth.continuous
  exact (S.scaled_rational hm ha hn hc x y T ht).trajectory (fun _ => dg.add continuous_const)

end Multi
end GC
