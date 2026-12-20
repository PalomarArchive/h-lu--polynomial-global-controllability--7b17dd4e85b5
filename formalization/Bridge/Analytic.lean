module

public import Bridge.Expansion

/-! Analytic substitution on continuous paths for arbitrary polynomial codes.
This strengthens the C² germ in Bridge.Path to all finite orders using the
analytic inverse theorem on the very same Banach space. -/
@[expose] public section
noncomputable section
open Set Filter Function
open scoped Topology ContDiff
namespace GC
variable {E D G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Smooth substitution on a Banach space of paths. -/
def APaths (f : E → D) : Prop :=
  ∃ H : PathSpace E → PathSpace D, ContDiff ℝ ω H ∧ ∀ x t, H x t = f (x t)

namespace APaths
variable {f : E → D} {g : E → G}

theorem const (d : D) : APaths (fun _ : E => d) :=
  ⟨fun _ => ContinuousMap.const _ d, contDiff_const,fun _ _ => rfl⟩

theorem linear (L : E →L[ℝ] D) : APaths L :=
  ⟨L.compLeftContinuous ℝ _, ContinuousLinearMap.contDiff _,fun _ _ => rfl⟩

theorem id : APaths (fun x : E => x) := ⟨_root_.id,contDiff_id,fun _ _ => rfl⟩

theorem comp {h : D → G} (hh : APaths h) (hf : APaths f) : APaths (fun x => h (f x)) := by
  obtain ⟨H,dH,eH⟩ := hh
  obtain ⟨F,dF,eF⟩ := hf
  exact ⟨H ∘ F,dH.comp dF,by simp [eH,eF]⟩

theorem add {g : E → D} (hf : APaths f) (hg : APaths g) : APaths (fun x => f x + g x) := by
  obtain ⟨F,dF,eF⟩ := hf
  obtain ⟨G,dG,eG⟩ := hg
  exact ⟨F + G,dF.add dG,by simp [eF,eG]⟩

theorem neg (hf : APaths f) : APaths (fun x => -f x) := by
  obtain ⟨F,dF,eF⟩ := hf
  exact ⟨-F,dF.neg,by simp [eF]⟩

theorem pair (hf : APaths f) (hg : APaths g) : APaths (fun x => (f x,g x)) := by
  have h := ((linear (ContinuousLinearMap.inl ℝ D G)).comp hf).add
    ((linear (ContinuousLinearMap.inr ℝ D G)).comp hg)
  simpa [Prod.mk_add_mk] using h

theorem fst : APaths (fun z : E × D => z.1) := linear (ContinuousLinearMap.fst ℝ E D)
theorem snd : APaths (fun z : E × D => z.2) := linear (ContinuousLinearMap.snd ℝ E D)

theorem apply {L : E → D →L[ℝ] G} (hL : APaths L) (hf : APaths f) :
    APaths (fun x => L x (f x)) := by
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

theorem smul {k : E → ℝ} (hk : APaths k) (hf : APaths f) : APaths (fun x => k x • f x) :=
  ((linear (ContinuousLinearMap.lsmul ℝ ℝ (E := D))).comp hk).apply hf

theorem weaken (h : APaths f) : OnPaths f := by
  obtain ⟨F,dF,hF⟩ := h
  exact ⟨_,dF.of_le le_top,hF⟩
end APaths

namespace Local
variable [CompleteSpace E]
/-- Invert a near-identity map on the Banach space. The subtraction of
K p only simplifies the derivative at the base point. -/
theorem analytic_arc (K : E → E) (hK : ContDiff ℝ ω K) (p : E) :
    ∃ φ : E × ℝ → E, ContDiffAt ℝ ω φ (p,0) ∧ φ (p,0) = p ∧
      ∀ᶠ z in 𝓝 (p,(0:ℝ)), φ z = z.1 + z.2 • K (φ z) := by
  let H : E × ℝ → E × ℝ := fun z => z - z.2 • (K z.1 - K p,(0:ℝ))
  let J : E × ℝ → E × ℝ := fun z => z + z.2 • (K p,(0:ℝ))
  let a : E × ℝ := (p,0)
  have dH : ContDiff ℝ ω H := by unfold H; fun_prop
  have dJ : ContDiff ℝ ω J := by unfold J; fun_prop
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
  have hA : ContDiffAt ℝ ω A (J a) := by rw [hJ]; exact dH.contDiffAt.to_localInverse D _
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

end Local

open Local in
/-- A smooth endpoint germ with values x + t • V(x,t), V(p,0) = f(p).
Only positive durations are asserted to be admissible. -/
theorem APaths.flow [CompleteSpace E] {f : E → E} (hf : APaths f) (p : E) :
    ∃ V : E × ℝ → E, ContDiffAt ℝ ω V (p,0) ∧ V (p,0) = f p ∧
      ∀ᶠ z in 𝓝 (p,(0:ℝ)), 0 < z.2 → Segment f z.1 z.2 (z.1 + z.2 • V z) := by
  obtain ⟨F,dF,eF⟩ := hf
  let K := fun x => primitive (F x)
  have dK : ContDiff ℝ ω K := (primitive (E := E)).contDiff.comp dF
  let c : E →L[ℝ] PathSpace E := ContinuousLinearMap.const ℝ unitInterval
  let j := fun z : E × ℝ => (c z.1,z.2)
  have dj : ContDiff ℝ ω j := by unfold j; fun_prop
  obtain ⟨φ,hφ,h0,hfix⟩ := analytic_arc K dK (c p)
  have hφj : ContDiffAt ℝ ω φ (j (p,0)) := hφ
  let L : PathSpace E →L[ℝ] E := ContinuousMap.evalCLM ℝ 1
  refine ⟨fun z => L (K (φ (j z))),
    L.contDiff.contDiffAt.comp _ (dK.contDiffAt.comp _ (hφj.comp (p,0) dj.contDiffAt)),?_,?_⟩
  · have he : F (c p) = ContinuousMap.const _ (f p) := by ext1 t; exact eF _ _
    change primitive (F (φ (c p,0))) 1 = f p
    rw [h0,he,prim_const]
  · filter_upwards [(dj.continuous.tendsto (p,0)).eventually hfix] with z hz
    exact fun hd => read_arc eF hd hz

namespace APaths
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type} [Fintype ι]
theorem components {f : E → ι → ℝ} (h : ∀ i, APaths (fun z => f z i)) : APaths f := by
  classical
  let L := fun i : ι => ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i
  have hd (s : Finset ι) : APaths (fun x => ∑ i ∈ s, L i (f x i)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (APaths.const (E := E) (0 : ι → ℝ))
    | @insert i s hi ih =>
      simpa [Finset.sum_insert hi] using ((APaths.linear (L i)).comp (h i)).add ih
  have e : f = fun x => ∑ i, L i (f x i) := by
    funext x j
    simp [L,Finset.sum_apply,Pi.single_apply]
  rw [e]
  exact hd _

theorem coord {f : E → ι → ℝ} (hf : APaths f) (i : ι) : APaths (fun x => f x i) :=
  (APaths.linear (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i)).comp hf

theorem mul {f g : E → ℝ} (hf : APaths f) (hg : APaths g) :
    APaths (fun x => f x * g x) := hf.smul hg

end APaths

namespace Target
variable {n : ℕ}
theorem factors_analytic (l : List ℕ) : APaths (fun x : Vec n => factors x l) := by
  induction l with
  | nil => simpa [factors] using (APaths.const (E := Vec n) (1:ℝ))
  | cons i l ih =>
    by_cases hi : i < n
    · simpa [factors,hi] using (APaths.id.coord (ι := Fin n) ⟨i,hi⟩).mul ih
    · simpa [factors,hi] using (APaths.const (E := Vec n) (0:ℝ))

theorem field_analytic (s : System) : APaths (fun z : Vec s.1 × Vec s.2.1 => field s z.2 z.1) := by
  apply APaths.components
  intro i
  unfold field
  generalize s.2.2.getD i.val [] = row
  induction row with
  | nil => simpa using (APaths.const (E := Vec s.1 × Vec s.2.1) (0:ℝ))
  | cons t l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (((APaths.const _).mul ((factors_analytic t.2.2.1).comp APaths.fst)).mul
      ((factors_analytic t.2.2.2).comp APaths.snd)).add ih

end Target
end GC
