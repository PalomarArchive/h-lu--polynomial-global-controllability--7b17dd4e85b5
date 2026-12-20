module

public import Bridge.FoldTangent
public import Bridge.Polynomial

/-! (A.2) Turning inputs into states. We prove the tangent-patch step
for fields of degree at most two in the inputs, allowing higher degree in
the states. This is the input dependence of (3.4). -/
@[expose] public section
noncomputable section
open Set Filter Function Module
open scoped Topology
namespace GC.Integrator
variable {X U : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {F : U → X → X}

def extend (F : U → X → X) (w : U) (s : X × U) := (F s.2 s.1,w)

def QuadInput (F : U → X → X) :=
  ∀ x u d, ∃ b c : X, ∀ t : ℝ, F (u+t • d) x = F u x + t • b + t^2 • c

theorem paths (hf : OnPaths (fun z : X × U => F z.2 z.1)) (w : U) :
    OnPaths (extend F w) := hf.pair (OnPaths.const w)

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ U]
    {p : X × U} {x y : X} {u : U} {t : ℝ}

theorem ramp (hf : OnPaths (fun z : X × U => F z.2 z.1))
    (h : ((x,u),t) ∈ Joint (extend F) p) (v : U) :
    ((x,v),t) ∈ Joint (extend F) p := by
  let H : ℝ → X × U → X × U := fun ε z => (ε • F z.2 z.1,v-u)
  have hH : ContDiff ℝ 1 (Function.uncurry H) :=
    (contDiff_fst.smul (hf.smooth.comp contDiff_snd)).prodMk contDiff_const
  have h₀ : Segment (H 0) (x,u) 1 (x,v) := by
    have he : H 0 = fun _ => ((0:X),v-u) := by funext z; simp [H]
    rw [he]
    simpa [Prod.mk_add_mk] using Plant.line ((0:X),v-u) (x,u) zero_le_one
  obtain ⟨w,hw,hseg⟩ := Segment.perturb hH h₀ (z := fun _ => (x,u)) tendsto_const_nhds
  have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht : Tendsto (fun ε => t + ε) (𝓝[>] 0) (𝓝 t) := by simpa using hi.const_add t
  apply isClosed_closure.mem_of_tendsto (hw.prodMk_nhds ht)
  filter_upwards [hseg,self_mem_nhdsWithin] with ε hs he
  change 0 < ε at he
  have eq : H ε = fun z => ε • extend F (ε⁻¹ • (v-u)) z := by
    funext z
    simp [H,Prod.smul_mk,extend,smul_inv_smul₀ he.ne']
  rw [eq] at hs
  have k := Segment.unscale he hs
  rw [one_mul] at k
  exact Joint.append h (paths hf _).smooth k

theorem simulate (hf : OnPaths (fun z : X × U => F z.2 z.1)) {w : Word U}
    (hr : Run F x w y) (h : ((x,u),t) ∈ Joint (extend F) p) (v : U) :
    ((y,v),t+duration w) ∈ Joint (extend F) p := by
  induction hr generalizing u t with
  | nil => simpa [duration] using ramp hf h v
  | @cons x r y a d w hd k _ ih =>
    have hs : Segment (extend F 0) (x,a) d (r,a) := by
      obtain ⟨_,γ,hx,hz,hγ⟩ := k
      exact ⟨hd.le,fun s => (γ s,a),by simp [hx],by simp [hz],
        fun s he => (hγ s he).prodMk (hasDerivWithinAt_const s _ a)⟩
    simpa [duration,add_assoc] using ih (Joint.append (ramp hf h a) (paths hf _).smooth hs)

section Taylor
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem along_line {f : E → E} (df : Differentiable ℝ f) (z v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (z+s • v)) (fderiv ℝ f (z+t • v) v) t := by
  have h : HasDerivAt (fun s : ℝ => z+s • v) v t := by
    simpa using (((hasDerivAt_id' t).smul_const v).const_add z)
  exact (df _).hasFDerivAt.comp_hasDerivAt t h

private theorem quadratic {f : E → E} (df : ContDiff ℝ 2 f) {z v b c : E}
    (h : ∀ t : ℝ, f (z+t • v) = f z + t • b + t^2 • c) :
    f (z+v) = f z + fderiv ℝ f z v +
      (2:ℝ)⁻¹ • fderiv ℝ (fun y => fderiv ℝ f y v) z v := by
  have e (t : ℝ) : fderiv ℝ f (z+t • v) v = b + (2*t) • c := by
    apply (along_line (df.differentiable (by decide)) z v t).unique
    simp_rw [h]
    simpa [Pi.pow_apply] using!
      (((hasDerivAt_id' t).smul_const b).const_add (f z)).add
        (((hasDerivAt_id' t).pow 2).smul_const c)
  have hg : Differentiable ℝ (fun y => fderiv ℝ f y v) :=
    ((df.fderiv_right (m := 1) (by decide)).differentiable (by decide)).clm_apply
      (differentiable_const _)
  have e' : fderiv ℝ (fun y => fderiv ℝ f y v) z v = (2:ℝ) • c := by
    have g := along_line hg z v 0
    simp only [zero_smul,add_zero,e] at g
    exact g.unique (by simpa using
      ((((hasDerivAt_id' (0:ℝ)).const_mul 2).smul_const c).const_add b))
  have h0 : fderiv ℝ f z v = b := by simpa using e 0
  rw [e',h0,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  simpa using h 1
end Taylor

def vertical : U →L[ℝ] (X × U) × ℝ :=
  (ContinuousLinearMap.inl ℝ (X × U) ℝ).comp (ContinuousLinearMap.inr ℝ X U)

def project : (X × U) × ℝ →L[ℝ] X × ℝ :=
  ((ContinuousLinearMap.fst ℝ X U).comp (ContinuousLinearMap.fst ℝ (X × U) ℝ)).prod
    (ContinuousLinearMap.snd ℝ (X × U) ℝ)

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    {φ : D → (X × U) × ℝ} {a : D}

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ D] in
theorem fiber (ht : ∀ u, Tangent φ a (aug (extend F) u)) :
    ∀ᶠ b in 𝓝 a, ∀ d : U, Touch φ b (vertical d) := by
  let B := finBasis ℝ U
  have ht' : ∀ᶠ b in 𝓝 a, ∀ i, Touch φ b (vertical (B i)) := by
    apply eventually_all.mpr
    intro i
    filter_upwards [(ht (B i)).sub (ht 0)] with b hb
    change Touch φ b (((0:X),B i),0)
    simpa [aug,extend,Prod.mk_sub_mk] using hb
  filter_upwards [ht'] with b hb
  intro d
  change vertical d ∈ LinearMap.range (fderiv ℝ φ b).toLinearMap
  rw [← B.sum_repr d,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (hb i)

theorem noPatch (hf : OnPaths (fun z : X × U => F z.2 z.1))
    (hq : QuadInput F) (hn : NoPatch (aug F)) : NoPatch (aug (extend F)) := by
  intro D _ _ _ φ a hd hi ht
  let f := aug (extend F) 0
  have df : ContDiff ℝ 2 f := by
    obtain ⟨H,hH,h⟩ := (((paths hf 0).comp (OnPaths.fst (D := ℝ))).pair
      (OnPaths.const (1:ℝ)))
    let c : (X × U) × ℝ →L[ℝ] PathSpace ((X × U) × ℝ) := ContinuousLinearMap.const ℝ unitInterval
    let e : PathSpace ((X × U) × ℝ) →L[ℝ] (X × U) × ℝ := ContinuousMap.evalCLM ℝ 0
    have he : f = e ∘ H ∘ c := by funext x; exact (h (c x) 0).symm
    rw [he]
    exact e.contDiff.comp (hH.comp c.contDiff)
  have hg : Patch.Good univ φ a := ⟨hd,hi,Eventually.of_forall (fun _ => trivial)⟩
  apply hn.lift project hd hi
  filter_upwards [Patch.persistent hg,(ht 0).eventually_nhds,(fiber ht).eventually_nhds]
    with b hb h₀ hV
  constructor
  · rintro ⟨⟨x,u⟩,r⟩ he
    have hx : x = 0 := congrArg Prod.fst he
    have hr : r = 0 := congrArg Prod.snd he
    subst x r
    exact hV.self_of_nhds u
  · intro w
    let z := φ b
    let d := w-z.1.2
    let v : (X × U) × ℝ := vertical d
    have hs : Tangent φ b (fun _ => v) := hV.mono fun _ k => k d
    have h₁ := Tangent.partial (f := f) hb.1 hb.2.1 h₀ (df.differentiable (by decide)) hs
    have h₂ := Tangent.partial hb.1 hb.2.1 h₁
      (((df.fderiv_right (m := 1) (by decide)).differentiable (by decide)).clm_apply
        (differentiable_const v)) hs
    have hq' : ∃ r s, ∀ t : ℝ, f (z+t • v) = f z + t • r + t^2 • s := by
      obtain ⟨l,k,hk⟩ := hq z.1.1 z.1.2 d
      refine ⟨((l,0),0),((k,0),0),?_⟩
      intro t
      change aug (extend F) 0 (z+t • (((0:X),d),0)) = _
      simp [f,aug,extend,hk,Prod.mk_add_mk,Prod.smul_mk]
    obtain ⟨r,s,he⟩ := hq'
    have hv : Touch φ b (f (z+v)) := by
      rw [quadratic df he]
      exact (Touch.add h₀.self_of_nhds h₁.self_of_nhds).add
        (Touch.smul h₂.self_of_nhds (2:ℝ)⁻¹)
    refine ⟨_,hv,?_⟩
    change (F (z.1.2 + (w - z.1.2)) (z.1.1+0),(1:ℝ)) = (F w z.1.1,1)
    simp

/-- Appendix A.1, (A.2) in the degree regime of (3.4). -/
theorem prescribed (hf : OnPaths (fun z : X × U => F z.2 z.1))
    (hq : QuadInput F) (hn : NoPatch (aug F)) (hc : Prescribed F) :
    Prescribed (extend F) := by
  rintro ⟨x,u⟩ q T ht
  apply exact_arrival (paths hf) (noPatch hf hq hn) _ _ _ ht
  rintro ⟨y,v⟩ s hs
  obtain ⟨w,rfl,hw⟩ := hc x y s hs
  have h₀ : ((x,u),(0:ℝ)) ∈ Joint (extend F) (x,u) :=
    subset_closure (s := forward _ _) (Reach.refl _ _)
  simpa using simulate hf hw h₀ v

end GC.Integrator
