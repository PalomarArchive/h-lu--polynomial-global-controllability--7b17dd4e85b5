module

public import Bridge.Projection

/-! Step 3 of A.3. Tangency of the clock-augmented single-input fields
implies tangency in every extra coordinate and for every projected input. -/
@[expose] public section
noncomputable section
open Set Filter Function
open scoped Topology
namespace GC
open Rotations
variable {D E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]

theorem Tangent.direction {φ : D → E} {a : D} {f g : E → E} {v : E}
    (h : Tangent φ a f) (hd : ContDiffAt ℝ 2 φ a) (hi : Injective (fderiv ℝ φ a))
    (df : Differentiable ℝ f) (hv : Tangent φ a (fun _ => v))
    (dg : ∀ z, HasDerivAt (fun t : ℝ => f (z+t • v)) (g z) 0) : Tangent φ a g := by
  have e : g = fun z => fderiv ℝ f z v := by
    funext z
    have h₁ : HasDerivAt (fun t : ℝ => z+t • v) v 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z)
    have h₂ := (df _).hasFDerivAt.comp_hasDerivAt 0 h₁
    exact (dg z).unique (by simpa [Function.comp_def] using h₂)
  rw [e]
  exact h.partial hd hi df hv

namespace Plant
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] (P : Plant X Y)

abbrev Clocked (X Y : Type) := State X Y × ℝ
def vertical (d : Y) (r : ℝ) : Clocked X Y := (((0,d),r),0)

def dAlpha (z : Clocked X Y) : Clocked X Y :=
  (((P.B z.1.1.1 (-P.c),P.Ω (z.1.1.2-z.1.2 • P.c) + z.1.2 • P.beta),0),0)

def dPlane (d : Y) (z : Clocked X Y) : Clocked X Y :=
  (((P.B z.1.1.1 d,z.1.2 • P.Ω d),0),0)

theorem d_alpha (z : Clocked X Y) :
    HasDerivAt (fun t : ℝ => aug P.folded 0 (z+t • vertical 0 1)) (P.dAlpha z) 0 := by
  obtain ⟨⟨⟨x,y⟩,a⟩,t⟩ := z
  have da := (hasDerivAt_id' (0:ℝ)).const_add a
  have dy := (da.smul_const P.c).const_sub y
  have dx := ((P.B x).hasFDerivAt.comp_hasDerivAt 0 dy).const_add (P.g x)
  have dz := da.smul (P.Ω.hasFDerivAt.comp_hasDerivAt 0 dy)
  simpa [aug,folded,coast,multi,vertical,dAlpha,Prod.smul_mk,Prod.mk_add_mk,
    Function.comp_def,Pi.smul_apply,beta,add_comm] using!
    ((dx.prodMk dz).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))).prodMk
      (hasDerivAt_const (0:ℝ) (1:ℝ))

theorem d_plane (d : Y) (z : Clocked X Y) :
    HasDerivAt (fun t : ℝ => aug P.folded 0 (z+t • vertical d 0)) (P.dPlane d z) 0 := by
  obtain ⟨⟨⟨x,y⟩,a⟩,t⟩ := z
  have dy := (((hasDerivAt_id' (0:ℝ)).smul_const d).const_add y).sub_const (a • P.c)
  have dx := ((P.B x).hasFDerivAt.comp_hasDerivAt 0 dy).const_add (P.g x)
  have dz := (P.Ω.hasFDerivAt.comp_hasDerivAt 0 dy).const_smul a
  simpa [aug,folded,coast,multi,vertical,dPlane,Prod.smul_mk,Prod.mk_add_mk,
    Function.comp_def,Pi.smul_apply] using!
    ((dx.prodMk dz).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))).prodMk
      (hasDerivAt_const (0:ℝ) (1:ℝ))

theorem d_alpha_alpha (z : Clocked X Y) :
    HasDerivAt (fun t : ℝ => P.dAlpha (z+t • vertical 0 1)) (vertical (P.beta+P.beta) 0) 0 := by
  obtain ⟨⟨⟨x,y⟩,a⟩,t⟩ := z
  have da := (hasDerivAt_id' (0:ℝ)).const_add a
  have dy := (da.smul_const P.c).const_sub y
  have dz := (P.Ω.hasFDerivAt.comp_hasDerivAt 0 dy).add (da.smul_const P.beta)
  simpa [vertical,dAlpha,Prod.smul_mk,Prod.mk_add_mk,Function.comp_def,Pi.add_apply,beta]
    using! (((hasDerivAt_const (0:ℝ) (P.B x (-P.c))).prodMk dz).prodMk
      (hasDerivAt_const (0:ℝ) (0:ℝ))).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))

theorem d_alpha_plane (d : Y) (z : Clocked X Y) :
    HasDerivAt (fun t : ℝ => P.dPlane d (z+t • vertical 0 1)) (vertical (P.Ω d) 0) 0 := by
  obtain ⟨⟨⟨x,y⟩,a⟩,t⟩ := z
  have dz := ((hasDerivAt_id' (0:ℝ)).const_add a).smul_const (P.Ω d)
  simpa [vertical,dPlane,Prod.smul_mk,Prod.mk_add_mk] using!
    (((hasDerivAt_const (0:ℝ) (P.B x d)).prodMk dz).prodMk
      (hasDerivAt_const (0:ℝ) (0:ℝ))).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))

theorem paths (hg : OnPaths P.g) (v : ℝ) : OnPaths (P.folded v) := by
  have hx : OnPaths (fun z : State X Y => z.1.1) := OnPaths.fst.comp OnPaths.fst
  have hy : OnPaths (fun z : State X Y => z.1.2) := OnPaths.snd.comp OnPaths.fst
  have ha : OnPaths (fun z : State X Y => z.2) := OnPaths.snd
  have hw := hy.sub (ha.smul (OnPaths.const P.c))
  have hB := (OnPaths.const P.b).add ((OnPaths.linear P.L).comp hx)
  exact (((hg.comp hx).add (hB.apply hw)).pair
    (ha.smul ((OnPaths.linear P.Ω).comp hw))).pair (OnPaths.const v)

variable {φ : D → Clocked X Y} {a : D}

theorem diff_aug : Differentiable ℝ (aug P.folded 0) :=
  ((P.smooth_folded 0).differentiable (by decide) |>.comp differentiable_fst).prodMk
    (differentiable_const _)

omit [FiniteDimensional ℝ D] in
theorem alpha_touch (h₀ : Tangent φ a (aug P.folded 0))
    (h₁ : Tangent φ a (aug P.folded 1)) :
    Tangent φ a (fun _ => vertical (0:Y) 1) := by
  filter_upwards [h₁.sub h₀] with b hb
  simpa [aug,folded,vertical,Prod.mk_sub_mk] using! hb

def axes (φ : D → Clocked X Y) (a : D) : Submodule ℝ Y where
  carrier := {d | Tangent φ a (fun _ => vertical d 0)}
  zero_mem' := Eventually.of_forall fun b => ⟨0, by rw [map_zero]; rfl⟩
  add_mem' := by
    intro d e hd he
    filter_upwards [hd,he] with b hb kb
    simpa [vertical,Prod.mk_add_mk] using hb.add kb
  smul_mem' := by
    intro c d hd
    filter_upwards [hd] with b hb
    simpa [vertical,Prod.smul_mk] using hb.smul c

theorem beta_axis (hd : ContDiffAt ℝ 2 φ a) (hi : Injective (fderiv ℝ φ a))
    (h₀ : Tangent φ a (aug P.folded 0)) (h₁ : Tangent φ a (aug P.folded 1)) :
    P.beta ∈ axes φ a := by
  have h := P.alpha_touch h₀ h₁
  have k := h₀.direction hd hi P.diff_aug h P.d_alpha
  have l : Tangent φ a (fun _ => vertical (P.beta+P.beta) 0) :=
    k.direction hd hi (by unfold dAlpha B; fun_prop) h P.d_alpha_alpha
  have he : (2:ℝ)⁻¹ • (P.beta + P.beta) = P.beta := by module
  rw [← he]
  exact (axes φ a).smul_mem _ l

theorem plane_touch (hd : ContDiffAt ℝ 2 φ a) (hi : Injective (fderiv ℝ φ a))
    (h₀ : Tangent φ a (aug P.folded 0)) (d : Y) (h : d ∈ axes φ a) :
    Tangent φ a (P.dPlane d) := h₀.direction hd hi P.diff_aug h (P.d_plane d)

theorem omega_axis (hd : ContDiffAt ℝ 2 φ a) (hi : Injective (fderiv ℝ φ a))
    (h₀ : Tangent φ a (aug P.folded 0)) (h₁ : Tangent φ a (aug P.folded 1))
    {d : Y} (h : d ∈ axes φ a) : P.Ω d ∈ axes φ a :=
  (P.plane_touch hd hi h₀ d h).direction hd hi (by unfold dPlane B; fun_prop)
    (P.alpha_touch h₀ h₁) (P.d_alpha_plane d)

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
def project : Clocked X Y →L[ℝ] X × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => (z.1.1.1,z.2)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }


theorem project_apply (z : Clocked X Y) : project z = (z.1.1.1,z.2) := rfl

theorem project_input (z : Clocked X Y) (u : Y) :
    project (aug P.folded 0 z + P.dPlane (u - (z.1.1.2 - z.1.2 • P.c)) z) =
      aug P.multi u (project z) := by
  simp [project_apply,aug,folded,coast,multi,dPlane,map_sub]

variable {m : ℕ} (Q : Plant X (Planes m))

/-- No patch of deficient dimension survives the fold. The two tested
amplitudes are 0 and 1. No direction in a hidden plane is dropped. -/
theorem fold_noPatch (hΩ : Q.Ω = omega m) (hc : Q.c = center m)
    (hn : NoPatch (aug Q.multi)) : NoPatch (aug Q.folded) := by
  intro D _ _ _ φ a hd hi ht
  have hg : Patch.Good univ φ a := ⟨hd,hi,Eventually.of_forall (fun _ => trivial)⟩
  apply hn.lift project hd hi
  filter_upwards [Patch.persistent hg,(ht 0).eventually_nhds,(ht 1).eventually_nhds]
    with b hb h₀ h₁
  have all_axes (d : Planes m) : d ∈ axes φ b := by
    apply total (axes φ b) _ _ d
    · simpa [beta,hΩ,hc,minus_omega_center] using Q.beta_axis hb.1 hb.2.1 h₀ h₁
    · rw [← hΩ]
      exact fun _ => Q.omega_axis hb.1 hb.2.1 h₀ h₁
  constructor
  · rintro ⟨⟨⟨x,y⟩,r⟩,s⟩ he
    have hx : x = 0 := congrArg Prod.fst he
    have hs : s = 0 := congrArg Prod.snd he
    subst x s
    have hy : Tangent φ b (fun _ => vertical y 0) := all_axes y
    simpa [vertical,Prod.smul_mk,Prod.mk_add_mk] using
      hy.self_of_nhds.add ((Q.alpha_touch h₀ h₁).self_of_nhds.smul r)
  · intro u
    let d := u - ((φ b).1.1.2 - (φ b).1.2 • Q.c)
    exact ⟨_,h₀.self_of_nhds.add (Q.plane_touch hb.1 hb.2.1 h₀ d
      (all_axes d)).self_of_nhds,Q.project_input _ _⟩

/-- A.3, all three steps. The premises concern the *old* multi-input
system and its coefficients. The conclusion is an actual finite scalar
control word with arbitrary endpoints and a prescribed positive duration. -/
theorem exact_fold (hΩ : Q.Ω = omega m) (hc : Q.c = center m)
    (hg : OnPaths Q.g) (hn : NoPatch (aug Q.multi)) (h : Prescribed Q.multi) :
    Prescribed Q.folded := by
  intro p q T ht
  exact exact_arrival (Q.paths hg) (Q.fold_noPatch hΩ hc hn) p q T ht
    (Q.joint_density hΩ hc h p)

end Plant
end GC
