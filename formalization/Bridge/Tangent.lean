module

public import Bridge.Patch

/-! Tangency under brackets with constant fields. We differentiate the
parametric identity and cancel the symmetric second derivatives. -/
@[expose] public section
noncomputable section
open Set Filter Function
open scoped Topology
namespace GC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {φ : D → E} {a : D} {f g : E → E} {v w : E}

theorem Touch.add (h : Touch φ a v) (k : Touch φ a w) : Touch φ a (v+w) := by
  obtain ⟨x,rfl⟩ := h
  obtain ⟨y,rfl⟩ := k
  exact ⟨x+y,map_add _ _ _⟩

theorem Touch.sub (h : Touch φ a v) (k : Touch φ a w) : Touch φ a (v-w) := by
  obtain ⟨x,rfl⟩ := h
  obtain ⟨y,rfl⟩ := k
  exact ⟨x-y,map_sub _ _ _⟩

theorem Touch.smul (h : Touch φ a v) (r : ℝ) : Touch φ a (r • v) := by
  obtain ⟨x,rfl⟩ := h
  exact ⟨r • x,map_smul _ _ _⟩

theorem Tangent.sub (h : Tangent φ a f) (k : Tangent φ a g) :
    Tangent φ a (fun x => f x - g x) := by
  filter_upwards [h,k] with b hb kb using hb.sub kb

variable [FiniteDimensional ℝ D]

/-- A limit of vectors in varying ranges is in the limiting range if
the limiting differential is injective. -/
theorem Touch.limit {b : ℝ → D} {z : ℝ → E} (hi : Injective (fderiv ℝ φ a))
    (hc : ContinuousAt (fderiv ℝ φ) a) (hb : Tendsto b (𝓝[>] 0) (𝓝 a))
    (hz : Tendsto z (𝓝[>] 0) (𝓝 v))
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), Touch φ (b t) (z t)) : Touch φ a v := by
  let H := fun p : D × E => (fderiv ℝ φ p.1).comp (ContinuousLinearMap.fst ℝ D ℝ) +
    (ContinuousLinearMap.smulRightL ℝ (D × ℝ) E (ContinuousLinearMap.snd ℝ D ℝ)) p.2
  have hH : ContinuousAt H (a,v) := by
    have h' : ContinuousAt (fun p : D × E => fderiv ℝ φ p.1) (a,v) :=
      hc.comp (continuousAt_fst (p := (a,v)))
    exact (h'.clm_comp continuousAt_const).add
      ((ContinuousLinearMap.smulRightL ℝ (D × ℝ) E (ContinuousLinearMap.snd ℝ D ℝ)).continuous.continuousAt.comp (continuousAt_snd (p := (a,v))))
  have he (p : D × E) (d : D × ℝ) : H p d = fderiv ℝ φ p.1 d.1 + d.2 • p.2 := rfl
  by_contra hn
  have inj := Patch.transverse _ _ hi hn _ (he (a,v))
  have hlim := hH.tendsto.comp (hb.prodMk_nhds hz)
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), Injective (H (b t,z t)) :=
    hlim.eventually (ContinuousLinearMap.isOpen_injective.eventually_mem inj)
  obtain ⟨t,ht,⟨u,hu⟩⟩ := (hev.and h).exists
  have eq : (u,(0:ℝ)) = (0,1) := ht (by simp [he,hu])
  exact zero_ne_one (congrArg Prod.snd eq)

private theorem variation (hd : ContDiffAt ℝ 2 φ a) (hi : Injective (fderiv ℝ φ a))
    (h : Tangent φ a f) (df : DifferentiableAt ℝ f (φ a))
    (u w : D) (hw : fderiv ℝ φ a w = f (φ a)) :
    Touch φ a (fderiv ℝ f (φ a) (fderiv ℝ φ a u) -
      fderiv ℝ (fderiv ℝ φ) a u w) := by
  let b := fun t : ℝ => a + t • u
  have hb : HasDerivAt b u 0 := by
    simpa [b] using (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add a)
  have e : b 0 = a := by simp [b]
  have hl : Tendsto b (𝓝[>] 0) (𝓝 a) := by
    rw [← e]; exact hb.continuousAt.continuousWithinAt
  have h₁ : HasDerivAt (fun t => f (φ (b t))) (fderiv ℝ f (φ a) (fderiv ℝ φ a u)) 0 := by
    have hf := (df.hasFDerivAt.comp a (hd.differentiableAt (by decide)).hasFDerivAt)
    rw [← e] at hf ⊢
    exact hf.comp_hasDerivAt 0 hb
  have h₂ : HasDerivAt (fun t => fderiv ℝ φ (b t) w) (fderiv ℝ (fderiv ℝ φ) a u w) 0 := by
    have hf := ((hd.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt
    rw [← e] at hf ⊢
    simpa [Function.comp_def] using
      (hf.comp_hasDerivAt 0 hb).clm_apply (hasDerivAt_const (0:ℝ) w)
  apply Touch.limit hi (hd.continuousAt_fderiv (by decide)) hl (h₁.sub h₂).tendsto_slope_zero_right
  filter_upwards [hl.eventually h] with t ht
  simp only [Pi.sub_apply,zero_add,e,hw,sub_self,sub_zero]
  exact (ht.sub (show Touch φ (b t) (fderiv ℝ φ (b t) w) from ⟨w,rfl⟩)).smul _

/-- Bracket [constant v,f] = Df v. -/
theorem Tangent.partial (hd : ContDiffAt ℝ 2 φ a) (hi : Injective (fderiv ℝ φ a))
    (h : Tangent φ a f) (df : Differentiable ℝ f)
    (hv : Tangent φ a (fun _ => v)) :
    Tangent φ a (fun x => fderiv ℝ f x v) := by
  have hg : Patch.Good univ φ a := ⟨hd,hi,Eventually.of_forall (fun _ => trivial)⟩
  filter_upwards [Patch.persistent hg, h.eventually_nhds, hv.eventually_nhds] with b hb hf hv'
  obtain ⟨u,hu⟩ := hv'.self_of_nhds
  obtain ⟨w,hw⟩ := hf.self_of_nhds
  have d₁ := variation hb.1 hb.2.1 hf (df _) u w hw
  have d₂ := variation (f := fun _ => v) hb.1 hb.2.1 hv' (differentiableAt_const _) w u hu
  have he := hb.1.isSymmSndFDerivAt (by simp) u w
  simpa [he,hu] using d₁.sub d₂

end GC
