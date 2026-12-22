module

public import Bridge.Tangent

/-! Passing (A.1) through a projection. On a patch of maximal projected
rank a linear slice parametrizes the projected tangent spaces. This avoids
assuming that any projected image is globally embedded. -/
@[expose] public section
noncomputable section
open Set Filter Function Module
open scoped Topology

namespace GC
variable {D E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    {U : Type*} {F : U → E → E} {φ : D → E} {a : D}

theorem NoPatch.projected (hn : NoPatch F) (hd : ContDiffAt ℝ 2 φ a)
    {P : D → Prop} (hh : ∀ᶠ b in 𝓝 a, P b ∧ ∀ u, Touch φ b (F u (φ b))) :
    ∃ b, P b ∧ Surjective (fderiv ℝ φ b) := by
  let S := {b | ContDiffAt ℝ 2 φ b ∧ P b ∧ ∀ u, Touch φ b (F u (φ b))}
  have ha : a ∈ interior S :=
    mem_interior_iff_mem_nhds.mpr ((hd.eventually (by decide)).and hh)
  let L := fun b => (fderiv ℝ φ b).toLinearMap
  let dim := fun b => finrank ℝ (LinearMap.range (L b))
  have hbound : BddAbove (dim '' interior S) := by
    refine ⟨finrank ℝ D,?_⟩
    rintro _ ⟨b,_,rfl⟩
    exact (L b).finrank_range_le
  obtain ⟨b,hb,he⟩ := Nat.sSup_mem (show (dim '' interior S).Nonempty from
    ⟨_,a,ha,rfl⟩) hbound
  have hmax (c) (h : c ∈ interior S) : dim c ≤ dim b :=
    he.symm ▸ le_csSup hbound (mem_image_of_mem dim h)
  have hb' := interior_subset hb
  let R := LinearMap.range (L b)
  obtain ⟨i,hi⟩ := (L b).rangeRestrict.exists_rightInverse_of_surjective
    (L b).range_rangeRestrict
  let I : R →L[ℝ] D := i.toContinuousLinearMap
  let j := fun w : R => b + I w
  let ψ := φ ∘ j
  have j0 : j 0 = b := by simp [j]
  have dj (w : R) : HasFDerivAt j I w := I.hasFDerivAt.const_add b
  have hψ : ContDiffAt ℝ 2 ψ 0 :=
    (show ContDiffAt ℝ 2 φ (j 0) by rw [j0]; exact hb'.1).comp _
      (by unfold j; fun_prop)
  have eq (w : R) (hw : j w ∈ interior S) :
      fderiv ℝ ψ w = (fderiv ℝ φ (j w)).comp I :=
    (((interior_subset hw).1.differentiableAt (by decide)).hasFDerivAt.comp _ (dj w)).fderiv
  have ei (w : R) : fderiv ℝ ψ 0 w = w.val := by
    rw [eq _ (by rwa [j0]),j0]
    exact congrArg Subtype.val (LinearMap.congr_fun hi w)
  have hI : Injective (fderiv ℝ ψ 0) := by
    intro u v huv
    exact Subtype.ext (by rwa [ei,ei] at huv)
  have hN : Patch.Good univ ψ 0 := ⟨hψ,hI,Eventually.of_forall (fun _ => trivial)⟩
  have ht (u : U) : Tangent ψ 0 (F u) := by
    have h₀ : ∀ᶠ w in 𝓝 0, j w ∈ interior S :=
      (dj 0).continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (by rwa [j0]))
    filter_upwards [h₀,Patch.persistent hN] with w hw hw'
    have er : LinearMap.range (fderiv ℝ ψ w).toLinearMap = LinearMap.range (L (j w)) := by
      apply Submodule.eq_of_le_of_finrank_le
      · rw [eq w hw]
        exact LinearMap.range_comp_le_range I.toLinearMap (L (j w))
      · rw [LinearMap.finrank_range_of_inj (f := (fderiv ℝ ψ w).toLinearMap) hw'.2.1]
        exact hmax _ hw
    change F u (φ (j w)) ∈ LinearMap.range (fderiv ℝ ψ w).toLinearMap
    rw [er]
    exact (interior_subset hw).2.2 u
  obtain hs := hn R ψ 0 hψ hI ht
  refine ⟨b,hb'.2.1,?_⟩
  intro y
  obtain ⟨w,h⟩ := hs y
  rw [ei] at h
  exact h ▸ w.property

theorem NoPatch.lift {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] (hn : NoPatch F) (π : Z →L[ℝ] E)
    {ψ : D → Z} (hd : ContDiffAt ℝ 2 ψ a) (hi : Injective (fderiv ℝ ψ a))
    (hh : ∀ᶠ b in 𝓝 a, (∀ z, π z = 0 → Touch ψ b z) ∧
      ∀ u, ∃ z, Touch ψ b z ∧ π z = F u (π (ψ b))) :
    Surjective (fderiv ℝ ψ a) := by
  let f := π ∘ ψ
  have hg : Patch.Good univ ψ a := ⟨hd,hi,Eventually.of_forall (fun _ => trivial)⟩
  have hp : ∀ᶠ b in 𝓝 a,
      ((∀ z, π z = 0 → Touch ψ b z) ∧ fderiv ℝ f b = π.comp (fderiv ℝ ψ b)) ∧
      ∀ u, Touch f b (F u (f b)) := by
    filter_upwards [hh,Patch.persistent hg] with b h hb
    have e : fderiv ℝ f b = π.comp (fderiv ℝ ψ b) :=
      (π.hasFDerivAt.comp b (hb.1.differentiableAt (by decide)).hasFDerivAt).fderiv
    refine ⟨⟨h.1,e⟩,fun u => ?_⟩
    obtain ⟨z,⟨v,rfl⟩,he⟩ := h.2 u
    exact ⟨v,by rw [e]; exact he⟩
  obtain ⟨b,⟨hk,he⟩,hs⟩ := hn.projected (π.contDiff.contDiffAt.comp _ hd) hp
  have sur : Surjective (fderiv ℝ ψ b) := by
    intro z
    obtain ⟨v,hv⟩ := hs (π z)
    rw [he] at hv
    obtain ⟨w,hw⟩ := hk (z - fderiv ℝ ψ b v) (by rw [map_sub]; exact sub_eq_zero.mpr hv.symm)
    exact ⟨w+v,by rw [map_add,hw,sub_add_cancel]⟩
  apply (LinearMap.range_eq_top (f := (fderiv ℝ ψ a).toLinearMap)).mp
  apply Submodule.eq_of_le_of_finrank_le le_top
  rw [LinearMap.finrank_range_of_inj (f := (fderiv ℝ ψ a).toLinearMap) hi,
    ← LinearMap.range_eq_top.mpr (show Surjective (fderiv ℝ ψ b).toLinearMap from sur)]
  exact LinearMap.finrank_range_le _

end GC
