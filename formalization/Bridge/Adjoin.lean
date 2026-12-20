module

public import Bridge.Integrator

/-! Appendix A.1, independently controlled variables. One constant
correction w suffices for a whole word. The base input may switch. -/
@[expose] public section
noncomputable section
open Set Filter Module
open scoped Topology
namespace GC.Adjoin

variable {X Y U : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : U → X → X} {P : U → X → Y}
    {x z : X} {T : ℝ}

def field (F : U → X → X) (P : U → X → Y) (v : U × Y) (p : X × Y) :=
  (F v.1 p.1,P v.1 p.1 + v.2)

section Dynamics
variable [CompleteSpace Y]

theorem one {u : U} (h : Segment (F u) x T z) (hc : Continuous (P u)) :
    ∃ c : Y, ∀ y w : Y,
      Segment (field F P (u,w)) (x,y) T (z,y+c+T • w) := by
  obtain ⟨ht,γ,hx,hz,hγ⟩ := h
  let g := fun s => P u (γ (projIcc 0 T ht s))
  have hg : Continuous g :=
    hc.comp ((continuousOn_iff_continuous_domRestrict.mp hγ.cont).comp continuous_projIcc)
  let G := fun s => ∫ r in (0:ℝ)..s, g r
  have dG (s) : HasDerivAt G (g s) s :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 s)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  refine ⟨G T,fun y w => ⟨ht,fun s => (γ s,y+G s+s • w),by simp [hx,G],by simp [hz],?_⟩⟩
  intro s hs
  have d : HasDerivAt (fun t => y+G t+t • w) (P u (γ s)+w) s := by
    simpa [g,projIcc_of_mem ht hs] using!
      ((dG s).const_add y).add ((hasDerivAt_id' s).smul_const w)
  exact (hγ s hs).prodMk d.hasDerivWithinAt

theorem word {v : Word U} (h : Run F x v z) (hc : ∀ u, Continuous (P u)) :
    ∃ c : Y, ∀ y w : Y, Reach (field F P) (x,y) (duration v) (z,y+c+duration v • w) := by
  induction h with
  | nil =>
    exact ⟨0,fun y w => by simpa [duration] using Reach.refl (field F P) (_,y)⟩
  | @cons x b z u d l _ hs _ ih =>
    obtain ⟨c,hc'⟩ := one hs (hc u)
    obtain ⟨e,he⟩ := ih
    refine ⟨c+e,fun y w => ?_⟩
    have k := (Reach.single (hc' y w)).trans (he (y+c+d • w) w)
    rw [duration,add_smul,show y+(c+e)+(d • w+duration l • w) =
      y+c+d • w+e+duration l • w by abel]
    exact k

theorem prescribed (hc : ∀ u, Continuous (P u)) (h : Prescribed F) :
    Prescribed (field F P) := by
  rintro ⟨x,y⟩ ⟨z,b⟩ T ht
  obtain ⟨v,rfl,hv⟩ := h x z T ht
  obtain ⟨c,hw⟩ := word hv hc
  simpa [smul_inv_smul₀ ht.ne'] using hw y ((duration v)⁻¹ • (b-(y+c)))

end Dynamics

variable [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ U]

/-- The old field is affine in the old controls, as after (A.2).
No affinity is required of the auxiliary equation. -/
theorem noPatch (ha : ∀ x, ∃ L : U →ₗ[ℝ] X, ∀ u, F u x = F 0 x + L u)
    (hn : NoPatch (aug F)) (P : U → X → Y) : NoPatch (aug (field F P)) := by
  intro D _ _ _ φ a hd hi ht
  apply hn.lift Integrator.project hd hi
  let B := finBasis ℝ Y
  let C := finBasis ℝ U
  have hy : ∀ᶠ b in 𝓝 a, ∀ i, Touch φ b (Integrator.vertical (B i)) := by
    apply eventually_all.mpr
    intro i
    filter_upwards [(ht (0,B i)).sub (ht (0,0))] with b h
    change Touch φ b (((0:X),B i),0)
    simp [aug,field,Prod.mk_sub_mk] at h
    exact h
  have hu : ∀ᶠ b in 𝓝 a, ∀ j, Touch φ b (aug (field F P) (C j,0) (φ b)) :=
    eventually_all.mpr (fun j => ht (C j,0))
  filter_upwards [hy,hu,ht (0,0)] with b hv hB h₀
  let M := LinearMap.range (fderiv ℝ φ b).toLinearMap
  have vert (d : Y) : Touch φ b (((0:X),d),0) := by
    change Integrator.vertical d ∈ M
    rw [← B.sum_repr d,map_sum]
    apply M.sum_mem
    intro i _
    rw [map_smul]
    exact M.smul_mem _ (hv i)
  constructor
  · rintro ⟨⟨x,y⟩,r⟩ e
    have hx : x = 0 := congrArg Prod.fst e
    have hr : r = 0 := congrArg Prod.snd e
    subst x r
    exact vert y
  intro u
  let x := (φ b).1.1
  obtain ⟨L,hL⟩ := ha x
  have strip (w) (h : Touch φ b (aug (field F P) (w,0) (φ b))) :
      Touch φ b ((F w x,(0:Y)),1) := by
    simpa [x,aug,field,Prod.mk_sub_mk] using h.sub (vert (P w x))
  have hbase := strip _ h₀
  let A : U →ₗ[ℝ] (X × Y) × ℝ :=
    (LinearMap.inl ℝ (X × Y) ℝ).comp ((LinearMap.inl ℝ X Y).comp L)
  have hA (i) : A (C i) ∈ M := by
    change Touch φ b ((L (C i),0),0)
    have hh := (strip _ (hB i)).sub hbase
    rw [hL (C i)] at hh
    simpa [Prod.mk_sub_mk] using hh
  have hv' : A u ∈ M := by
    rw [← C.sum_repr u,map_sum]
    apply M.sum_mem
    intro i _
    rw [map_smul]
    exact M.smul_mem _ (hA i)
  refine ⟨((F u x,0),1),?_,rfl⟩
  rw [hL]
  simpa [Prod.mk_add_mk] using hbase.add (show Touch φ b ((L u,0),0) from hv')

end GC.Adjoin
