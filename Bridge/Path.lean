module

public import Bridge.Flow
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Smooth local endpoint maps. The implicit equation is solved on
continuous curves on [0,1], with duration as a real parameter. -/
@[expose] public section
noncomputable section
open Set Filter Function
open scoped Topology
namespace GC
abbrev PathSpace (E : Type*) [TopologicalSpace E] := C(unitInterval, E)

variable {E D G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Smooth substitution on a Banach space of paths. -/
def OnPaths (f : E → D) : Prop :=
  ∃ H : PathSpace E → PathSpace D, ContDiff ℝ 2 H ∧ ∀ x t, H x t = f (x t)

namespace OnPaths
variable {f : E → D} {g : E → G}

theorem const (d : D) : OnPaths (fun _ : E => d) :=
  ⟨fun _ => ContinuousMap.const _ d, contDiff_const,fun _ _ => rfl⟩

theorem linear (L : E →L[ℝ] D) : OnPaths L :=
  ⟨L.compLeftContinuous ℝ _, ContinuousLinearMap.contDiff _,fun _ _ => rfl⟩

theorem id : OnPaths (fun x : E => x) := ⟨_root_.id,contDiff_id,fun _ _ => rfl⟩

theorem comp {h : D → G} (hh : OnPaths h) (hf : OnPaths f) : OnPaths (fun x => h (f x)) := by
  obtain ⟨H,dH,eH⟩ := hh
  obtain ⟨F,dF,eF⟩ := hf
  exact ⟨H ∘ F,dH.comp dF,by simp [eH,eF]⟩

theorem add {g : E → D} (hf : OnPaths f) (hg : OnPaths g) : OnPaths (fun x => f x + g x) := by
  obtain ⟨F,dF,eF⟩ := hf
  obtain ⟨G,dG,eG⟩ := hg
  exact ⟨F + G,dF.add dG,by simp [eF,eG]⟩

theorem neg (hf : OnPaths f) : OnPaths (fun x => -f x) := by
  obtain ⟨F,dF,eF⟩ := hf
  exact ⟨-F,dF.neg,by simp [eF]⟩

theorem sub {g : E → D} (hf : OnPaths f) (hg : OnPaths g) : OnPaths (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem pair (hf : OnPaths f) (hg : OnPaths g) : OnPaths (fun x => (f x,g x)) := by
  have h := ((linear (ContinuousLinearMap.inl ℝ D G)).comp hf).add
    ((linear (ContinuousLinearMap.inr ℝ D G)).comp hg)
  simpa [Prod.mk_add_mk] using h

theorem fst : OnPaths (fun z : E × D => z.1) := linear (ContinuousLinearMap.fst ℝ E D)
theorem snd : OnPaths (fun z : E × D => z.2) := linear (ContinuousLinearMap.snd ℝ E D)

theorem apply {L : E → D →L[ℝ] G} (hL : OnPaths L) (hf : OnPaths f) :
    OnPaths (fun x => L x (f x)) := by
  obtain ⟨F,dF,eF⟩ := hf
  obtain ⟨A,dA,eA⟩ := hL
  let B : PathSpace (D →L[ℝ] G) × PathSpace D → PathSpace G :=
    fun z => ⟨fun t => z.1 t (z.2 t),z.1.continuous.clm_apply z.2.continuous⟩
  have hb : IsBoundedBilinearMap ℝ B := by
    refine ⟨?_,?_,?_,?_,1,zero_lt_one,?_⟩
    · intros; ext; simp [B]
    · intros; ext; simp [B]
    · intros; ext; simp [B]
    · intros; ext; simp [B]
    intro a b
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg a) (norm_nonneg b))).mpr
    intro t
    exact ((a t).le_opNorm (b t)).trans
      (mul_le_mul (a.norm_coe_le_norm _) (b.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
  refine ⟨_,hb.contDiff.comp (dA.prodMk dF),?_⟩
  simp [B,eA,eF]

theorem smul {k : E → ℝ} (hk : OnPaths k) (hf : OnPaths f) : OnPaths (fun x => k x • f x) :=
  ((linear (ContinuousLinearMap.lsmul ℝ ℝ (E := D))).comp hk).apply hf

theorem quadratic (c : D) (L : E →L[ℝ] D) (Q : E →L[ℝ] E →L[ℝ] D) :
    OnPaths (fun x => c + L x + Q x x) := ((const c).add (linear L)).add ((linear Q).apply id)

end OnPaths

namespace Local
variable [CompleteSpace E]
def extend (u : PathSpace E) (s : ℝ) := u (projIcc 0 1 zero_le_one s)

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem cont (u : PathSpace E) : Continuous (extend u) :=
  u.continuous.comp continuous_projIcc

theorem primitive_deriv (u : PathSpace E) (t : ℝ) :
    HasDerivAt (fun s => ∫ r in (0:ℝ)..s, extend u r) (extend u t) t :=
  intervalIntegral.integral_hasDerivAt_right ((cont u).intervalIntegrable 0 t)
    (cont u).stronglyMeasurable.stronglyMeasurableAtFilter (cont u).continuousAt

def primitive : PathSpace E →L[ℝ] PathSpace E :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun t => ∫ r in (0:ℝ)..(t:ℝ), extend u r,
        (continuous_iff_continuousAt.mpr (fun t => (primitive_deriv u t).continuousAt)).comp
          continuous_subtype_val⟩
      map_add' := by
        intro u v
        ext1 t
        exact intervalIntegral.integral_add ((cont u).intervalIntegrable _ _)
          ((cont v).intervalIntegrable _ _)
      map_smul' := by
        intro c u
        ext1 t
        exact intervalIntegral.integral_smul c (extend u) }
    1 (by
      intro u
      rw [one_mul]
      apply (ContinuousMap.norm_le _ (norm_nonneg u)).mpr
      intro t
      change ‖∫ r in (0:ℝ)..(t:ℝ), extend u r‖ ≤ _
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := ‖u‖) (fun s _ => u.norm_coe_le_norm _)).trans ?_
      rw [sub_zero,abs_of_nonneg t.property.1]
      exact mul_le_of_le_one_right (norm_nonneg _) t.property.2)

theorem prim_const (x : E) :
    primitive (ContinuousMap.const unitInterval x) 1 = x := by
  change (∫ _ in (0:ℝ)..1, x) = _
  simp

/-- Invert a near-identity map on the Banach space. The subtraction of
K p only simplifies the derivative at the base point. -/
theorem implicit_arc (K : E → E) (hK : ContDiff ℝ 2 K) (p : E) :
    ∃ φ : E × ℝ → E, ContDiffAt ℝ 2 φ (p,0) ∧ φ (p,0) = p ∧
      ∀ᶠ z in 𝓝 (p,(0:ℝ)), φ z = z.1 + z.2 • K (φ z) := by
  let H : E × ℝ → E × ℝ := fun z => z - z.2 • (K z.1 - K p,(0:ℝ))
  let J : E × ℝ → E × ℝ := fun z => z + z.2 • (K p,(0:ℝ))
  let a : E × ℝ := (p,0)
  have dH : ContDiff ℝ 2 H := by unfold H; fun_prop
  have dJ : ContDiff ℝ 2 J := by unfold J; fun_prop
  have hJ : J a = H a := by simp [a,J,H]
  have D : HasFDerivAt H (ContinuousLinearEquiv.refl ℝ (E × ℝ) : _ →L[ℝ] _) a := by
    let g : E × ℝ → E × ℝ := fun z => (K z.1 - K p,0)
    have dg : Differentiable ℝ g := by
      have dk := hK.differentiable (by decide)
      unfold g
      fun_prop
    have d := (hasFDerivAt_id (𝕜 := ℝ) a).sub
      ((ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.smul (dg a).hasFDerivAt)
    have h : g a = 0 := by simp [g,a]
    simpa [h,show a.2 = 0 from rfl] using! d
  let A := dH.contDiffAt.localInverse D (by decide)
  have hA : ContDiffAt ℝ 2 A (J a) := by rw [hJ]; exact dH.contDiffAt.to_localInverse D _
  have hA0 : A (J a) = a := by rw [hJ]; exact dH.contDiffAt.localInverse_apply_image D _
  have hR : ∀ᶠ w in 𝓝 (J a), H (A w) = w := by
    rw [hJ]
    exact (dH.contDiffAt.hasStrictFDerivAt D (by decide)).eventually_right_inverse
  refine ⟨fun z => (A (J z)).1,(hA.comp a dJ.contDiffAt).fst,congrArg Prod.fst hA0,?_⟩
  filter_upwards [(dJ.continuous.tendsto a).eventually hR] with z hz
  have h₂ : (A (J z)).2 = z.2 := by simpa [H,J] using congrArg Prod.snd hz
  have h₁ := congrArg Prod.fst hz
  simp only [H,J,Prod.fst_add,Prod.fst_sub,Prod.smul_fst,h₂,smul_sub] at h₁
  exact by linear_combination (norm := abel) h₁

/-- A fixed point in path space supplies a whole physical piece, even when
the vector field is not complete. -/
theorem read_arc {f : E → E} {F : PathSpace E → PathSpace E}
    (eF : ∀ x t, F x t = f (x t)) {x : PathSpace E} {q : E} {d : ℝ} (hd : 0 < d)
    (h : x = ContinuousMap.const _ q + d • primitive (F x)) :
    Segment f q d (q + d • primitive (F x) 1) := by
  let y := fun s => q + d • ∫ r in (0:ℝ)..s, extend (F x) r
  have hx (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : x ⟨s,hs⟩ = y s :=
    congrArg (fun u : PathSpace E => u ⟨s,hs⟩) h
  have seg : Segment (fun z => d • f z) q 1 (y 1) := by
    refine ⟨zero_le_one,y,by simp [y],rfl,?_⟩
    intro s hs
    have e : extend (F x) s = f (y s) := by
      rw [extend,projIcc_of_mem _ hs,eF,hx _ hs]
    have h' := ((primitive_deriv (F x) s).const_smul d).const_add q
    rw [e] at h'
    exact h'.hasDerivWithinAt
  have k := Segment.unscale hd seg
  rw [one_mul] at k
  exact k

end Local

open Local in
/-- A smooth endpoint germ with values x + t • V(x,t), V(p,0) = f(p).
Only positive durations are asserted to be admissible. -/
theorem OnPaths.flow [CompleteSpace E] {f : E → E} (hf : OnPaths f) (p : E) :
    ∃ V : E × ℝ → E, ContDiffAt ℝ 2 V (p,0) ∧ V (p,0) = f p ∧
      ∀ᶠ z in 𝓝 (p,(0:ℝ)), 0 < z.2 → Segment f z.1 z.2 (z.1 + z.2 • V z) := by
  obtain ⟨F,dF,eF⟩ := hf
  let K := fun x => primitive (F x)
  have dK : ContDiff ℝ 2 K := (primitive (E := E)).contDiff.comp dF
  let c : E →L[ℝ] PathSpace E := ContinuousLinearMap.const ℝ unitInterval
  let j := fun z : E × ℝ => (c z.1,z.2)
  have dj : ContDiff ℝ 2 j := by unfold j; fun_prop
  obtain ⟨φ,hφ,h0,hfix⟩ := implicit_arc K dK (c p)
  have hφj : ContDiffAt ℝ 2 φ (j (p,0)) := hφ
  let L : PathSpace E →L[ℝ] E := ContinuousMap.evalCLM ℝ 1
  refine ⟨fun z => L (K (φ (j z))),
    L.contDiff.contDiffAt.comp _ (dK.contDiffAt.comp _ (hφj.comp (p,0) dj.contDiffAt)),?_,?_⟩
  · have he : F (c p) = ContinuousMap.const _ (f p) := by ext1 t; exact eF _ _
    change primitive (F (φ (c p,0))) 1 = f p
    rw [h0,he,prim_const]
  · filter_upwards [(dj.continuous.tendsto (p,0)).eventually hfix] with z hz
    exact fun hd => read_arc eF hd hz

end GC
