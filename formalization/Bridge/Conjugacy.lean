module

public import Bridge.Adjoin
public import Bridge.Integer

/-! Transport of all three dynamical properties used in the lower bound.
The state and control bijections act on entire words and on the augmented
tangent spaces. The negative direction uses continuous time-varying controls. -/
@[expose] public section
noncomputable section
open Set Filter Function
open scoped Topology
namespace GC

variable {X Y U V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace U] [TopologicalSpace V]
    {F : U → X → X} {G : V → Y → Y} {P : Prop}

structure Transfer (P : Prop) (F : U → X → X) : Prop where
  patch : NoPatch (aug F)
  yes : P → Prescribed F
  no : ¬P → Barrier F

namespace Transfer

theorem adjoin {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] {F : U → X → X}
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ U] [FiniteDimensional ℝ Y]
    (h : Transfer P F)
    (ha : ∀ x, ∃ L : U →ₗ[ℝ] X, ∀ u, F u x = F 0 x + L u)
    (H : U → X → Y) (hc : ∀ u, Continuous (H u)) :
    Transfer P (Adjoin.field F H) := by
  refine ⟨Adjoin.noPatch ha h.patch H,fun p => Adjoin.prescribed hc (h.yes p),?_⟩
  intro hp
  obtain ⟨S,⟨x,hx⟩,⟨y,hy⟩,hs⟩ := h.no hp
  refine ⟨{z | z.1 ∈ S},⟨(x,0),hx⟩,⟨(y,0),hy⟩,?_⟩
  intro T ht u γ hu hd
  exact hs T ht (fun t => (u t).1) (fun t => (γ t).1)
    hu.fst (fun t hm => deriv_fst (hd t hm))

private theorem cancel (c : Y ≃ X) (hc : ContDiff ℝ 2 c)
    (hd : ContDiff ℝ 2 c.symm) (x v : Y) :
    fderiv ℝ c.symm (c x) (fderiv ℝ c x v) = v := by
  have k := fderiv_comp x (hd.differentiable (by decide) (c x))
    (hc.differentiable (by decide) x)
  rw [show c.symm ∘ c = id from funext c.symm_apply_apply, fderiv_id] at k
  exact congrArg (fun L : Y →L[ℝ] Y => L v) k.symm

omit [TopologicalSpace U] [TopologicalSpace V] in
private theorem patch_map (c : Y ≃ X) (hc : ContDiff ℝ 2 c) (hd : ContDiff ℝ 2 c.symm)
    (r : V ≃ U) (he : ∀ v y, fderiv ℝ c y (G v y) = F (r v) (c y))
    (h : NoPatch (aug F)) : NoPatch (aug G) := by
  let d := c.prodCongr (Equiv.refl ℝ)
  have hd₁ : ContDiff ℝ 2 d := hc.prodMap contDiff_id
  have hd₂ : ContDiff ℝ 2 d.symm := hd.prodMap contDiff_id
  have hi (x) : Injective (fderiv ℝ d x) :=
    (show LeftInverse (fderiv ℝ d.symm (d x)) (fderiv ℝ d x) from cancel d hd₁ hd₂ x).injective
  have eq (v : V) (z : Y × ℝ) : fderiv ℝ d z (aug G v z) = aug F (r v) (d z) := by
    have hh := (hc.differentiable (by decide) z.1).hasFDerivAt.prodMap z
      (hasFDerivAt_id (𝕜 := ℝ) z.2)
    change fderiv ℝ (Prod.map c id) z _ = _
    rw [hh.fderiv]
    exact Prod.ext (he v z.1) rfl
  intro D _ _ _ φ a hφ hin ht
  have der (b) (hb : ContDiffAt ℝ 2 φ b) :
      fderiv ℝ (d ∘ φ) b = (fderiv ℝ d (φ b)).comp (fderiv ℝ φ b) :=
    fderiv_comp b (hd₁.differentiable (by decide) _) (hb.differentiableAt (by decide))
  have him : Injective (fderiv ℝ (d ∘ φ) a) := by
    rw [der _ hφ]
    exact (hi _).comp hin
  have tan (u : U) : Tangent (d ∘ φ) a (aug F u) := by
    obtain ⟨v,rfl⟩ := r.surjective u
    filter_upwards [hφ.eventually (by decide),ht v] with b hb hbt
    obtain ⟨w,hw⟩ := hbt
    refine ⟨w,?_⟩
    rw [der b hb,ContinuousLinearMap.comp_apply,hw,eq]
    rfl
  have hs := h D (d ∘ φ) a (hd₁.contDiffAt.comp a hφ) him tan
  intro z
  obtain ⟨w,hw⟩ := hs (fderiv ℝ d (φ a) z)
  rw [der _ hφ] at hw
  exact ⟨w,hi _ hw⟩

theorem change (h : Transfer P F) (c : Y ≃ X) (hc : ContDiff ℝ 2 c)
    (hd : ContDiff ℝ 2 c.symm) (r : V ≃ U) (hr : Continuous r)
    (he : ∀ v y, fderiv ℝ c y (G v y) = F (r v) (c y)) :
    Transfer P G := by
  refine ⟨patch_map c hc hd r he h.patch,?_,?_⟩
  · have inv (u x) : fderiv ℝ c.symm x (F u x) = G (r.symm u) (c.symm x) := by
      obtain ⟨v,rfl⟩ := r.surjective u
      obtain ⟨y,rfl⟩ := c.surjective x
      rw [← he, cancel c hc hd, c.symm_apply_apply,r.symm_apply_apply]
    have lift {x z : X} {w} (hw : Run F x w z) :
        Reach G (c.symm x) (duration w) (c.symm z) := by
      induction hw with
      | nil => exact Reach.refl _ _
      | @cons x y z u t w ht hs _ ih =>
        obtain ⟨_,γ,rfl,rfl,hγ⟩ := hs
        have hseg : Segment (G (r.symm u)) (c.symm (γ 0)) t (c.symm (γ t)) := by
          refine ⟨ht.le,c.symm ∘ γ,rfl,rfl,fun s hs => ?_⟩
          have k := (hd.differentiable (by decide) _).hasFDerivAt.comp_hasDerivWithinAt
            s (hγ s hs)
          rw [inv] at k
          exact k
        exact (Reach.single hseg).trans ih
    intro hp x y T ht
    obtain ⟨w,rfl,hw⟩ := h.yes hp (c x) (c y) T ht
    simpa using lift hw
  · intro hp
    obtain ⟨S,⟨x,hx⟩,⟨y,hy⟩,hs⟩ := h.no hp
    refine ⟨c ⁻¹' S,⟨c.symm x,by simpa⟩,⟨c.symm y,by simpa⟩,?_⟩
    intro T ht u γ hu hγ
    apply hs T ht (r ∘ u) (c ∘ γ) (hr.comp_continuousOn hu)
    intro t hmem
    have k := (hc.differentiable (by decide) _).hasFDerivAt.comp_hasDerivWithinAt
      t (hγ t hmem)
    rw [he] at k
    exact k

theorem linear (h : Transfer P F) (c : Y ≃L[ℝ] X) (r : V ≃ U) (hr : Continuous r)
    (he : ∀ v y, c (G v y) = F (r v) (c y)) : Transfer P G := by
  apply h.change c.toEquiv c.contDiff c.symm.contDiff r hr
  intro v y
  change fderiv ℝ c y _ = _
  rw [c.hasFDerivAt.fderiv]
  exact he v y

end Transfer
end GC
