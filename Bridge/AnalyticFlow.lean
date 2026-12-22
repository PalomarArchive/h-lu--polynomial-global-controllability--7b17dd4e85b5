module

public import Bridge.Analytic

/-! Analytic continuation along a given finite segment, also for the
autonomous system that freezes the control and the duration. -/
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace GC
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {f : E → E} {p q r : E} {T S : ℝ}

def AStable (f : E → E) (p : E) (T : ℝ) (q : E) : Prop :=
  ∃ φ : E → E, ContDiffAt ℝ ω φ p ∧ φ p = q ∧ ∀ᶠ z in 𝓝 p, Segment f z T (φ z)

theorem AStable.join (h : AStable f p T q) (k : AStable f q S r) :
    AStable f p (T+S) r := by
  obtain ⟨φ,hφ,rfl,h1⟩ := h
  obtain ⟨ψ,hψ,rfl,h2⟩ := k
  refine ⟨ψ ∘ φ,hψ.comp _ hφ,rfl,?_⟩
  filter_upwards [h1,hφ.continuousAt.tendsto.eventually h2] with z hz hz' using hz.join hz'

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ U]

private theorem analytic_small (hf : APaths f) (p : E) :
    ∃ ε > (0 : ℝ), ∃ V ∈ 𝓝 p, ∀ z ∈ V, ∀ d ∈ Icc 0 ε, ∀ y,
      Segment f z d y → AStable f z d y := by
  obtain ⟨V,dV,_,hs⟩ := hf.flow p
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp ((dV.eventually (by decide)).and hs)
  refine ⟨r/2,half_pos hr,ball p r,ball_mem_nhds p hr,?_⟩
  intro z hz d hd y hy
  rcases hd.1.eq_or_lt with he | hpos
  · subst d
    rw [hy.unique hf.weaken.smooth (Segment.zero f _)]
    exact ⟨id,contDiffAt_id,rfl,Eventually.of_forall (Segment.zero f)⟩
  have hmem (w : E) (hw : w ∈ ball p r) : (w,d) ∈ ball (p,(0:ℝ)) r := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hw,by simpa [Real.dist_eq, abs_of_pos hpos] using hd.2.trans_lt (half_lt_self hr)⟩
  have ha := (h (hmem z hz)).1.comp z (contDiffAt_id.prodMk contDiffAt_const)
  refine ⟨fun w => w + d • V (w,d), contDiffAt_id.add (contDiffAt_const.smul ha),?_,?_⟩
  · exact ((h (hmem z hz)).2 hpos).unique hf.weaken.smooth hy
  · exact eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw => (h (hmem w hw)).2 hpos

theorem Segment.astable (hf : APaths f) (h : Segment f p T q) : AStable f p T q := by
  obtain ⟨ht,x,rfl,rfl,hx⟩ := h
  have localStep (s : Icc 0 T) : ∃ V : Set (Icc 0 T), IsOpen V ∧ s ∈ V ∧
      ∀ a ∈ V, ∀ b ∈ V, a ≤ b → AStable f (x a) (b.val-a.val) (x b) := by
    obtain ⟨ε,hε,W,hW,H⟩ := analytic_small hf (x s)
    have hc := (continuousOn_iff_continuous_domRestrict.mp hx.cont).continuousAt (x := s)
    have ht' : ContinuousAt (fun z : Icc 0 T => z.val) s := continuous_subtype_val.continuousAt
    obtain ⟨V,hv,ho,hs⟩ := _root_.mem_nhds_iff.mp (inter_mem (hc.preimage_mem_nhds hW)
      (ht'.preimage_mem_nhds (Ioo_mem_nhds (a := s.val-ε/2) (b := s.val+ε/2)
        (by linarith) (by linarith))))
    refine ⟨V,ho,hs,?_⟩
    intro a ha b hb hab
    have ha' : s.val-ε/2 < a.val := (hv ha).2.1
    have hb' : b.val < s.val+ε/2 := (hv hb).2.2
    have hle : a.val ≤ b.val := hab
    exact H _ (hv ha).1 _ ⟨sub_nonneg.mpr hle, by linarith⟩ _
      ⟨sub_nonneg.mpr hle,_,by simp,by simp,hx.cut a.property.1 b.property.2⟩
  choose V ho hs hv using localStep
  obtain ⟨t,h0,hmono,⟨m,hm⟩,hc⟩ := exists_monotone_Icc_subset_open_cover_Icc ht ho
    (fun z _ => mem_iUnion.mpr ⟨z,hs z⟩)
  have allSteps (i : ℕ) : AStable f (x 0) (t i).val (x (t i)) := by
    induction i with
    | zero =>
      rw [h0]
      exact ⟨id,contDiffAt_id,rfl,Eventually.of_forall (Segment.zero f)⟩
    | succ i ih =>
      obtain ⟨s,hsub⟩ := hc i
      have hi := hmono (Nat.le_succ i)
      simpa using ih.join (hv s _ (hsub ⟨le_rfl,hi⟩) _ (hsub ⟨hi,le_rfl⟩) hi)
  simpa [hm m le_rfl] using allSteps m

def JointAnalytic (F : U → E → E) := APaths (fun z : E × U => F z.2 z.1)

variable {F : U → E → E}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ U] in
theorem JointAnalytic.fixed (hF : JointAnalytic F) (u : U) : ContDiff ℝ 1 (F u) :=
  (APaths.comp hF (APaths.id.pair (APaths.const u))).weaken.smooth

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ U] in
theorem JointAnalytic.neg (hF : JointAnalytic F) : JointAnalytic (back F) := APaths.neg hF

/-- Normalize one piece to [0,1]. The two constant coordinates are the
amplitude and the strictly positive physical length. -/
theorem JointAnalytic.piece (hF : JointAnalytic F) {u : U} (ht : 0 < T)
    (h : Segment (F u) p T q) :
    ∃ g : (U × ℝ) × E → E, ContDiffAt ℝ ω g ((u,T),p) ∧ g ((u,T),p) = q ∧
      ∀ᶠ a in 𝓝 ((u,T),p), 0 < a.1.2 ∧ Segment (F a.1.1) a.2 a.1.2 (g a) := by
  let G := fun a : (U × ℝ) × E => ((0 : U × ℝ),a.1.2 • F a.1.1 a.2)
  have hG : APaths G :=
    (APaths.const _).pair ((APaths.snd.comp APaths.fst).smul
      (APaths.comp hF (APaths.snd.pair (APaths.fst.comp APaths.fst))))
  have hus : Segment (fun z => T • F u z) p 1 q := by
    have hr : Segment (fun z => T⁻¹ • T • F u z) p T q := by
      simpa only [inv_smul_smul₀ ht.ne'] using h
    simpa only [mul_inv_cancel₀ ht.ne'] using Segment.unscale (inv_pos.mpr ht) hr
  obtain ⟨_,x,hp,hq,hx⟩ := hus
  have h₀ : Segment G ((u,T),p) 1 ((u,T),q) :=
    ⟨zero_le_one,fun t => ((u,T),x t),by simp [hp],by simp [hq],
      fun t hs => (hasDerivWithinAt_const t _ (u,T)).prodMk (hx t hs)⟩
  obtain ⟨φ,hφ,h0,hseg⟩ := h₀.astable hG
  refine ⟨fun a => (φ a).2,hφ.snd,congrArg Prod.snd h0,?_⟩
  filter_upwards [hseg,continuousAt_fst.snd.tendsto.eventually (lt_mem_nhds ht)] with a ha hd
  refine ⟨hd,?_⟩
  obtain ⟨_,y,hy,hw,dy⟩ := ha
  have hconst : EqOn (fun t => (y t).1) (fun _ => a.1) (Icc 0 1) :=
    Solves.unique (f := fun _ : U × ℝ => 0) contDiff_const
      (fun t h => deriv_fst (dy t h)) (fun t _ => hasDerivWithinAt_const t _ a.1)
      (congrArg Prod.fst hy)
  have hscaled : Segment (fun z => a.1.2 • F a.1.1 z) a.2 1 (φ a).2 := by
    refine ⟨zero_le_one,fun t => (y t).2,congrArg Prod.snd hy,congrArg Prod.snd hw,?_⟩
    intro t hs
    have d := deriv_snd (dy t hs)
    change HasDerivWithinAt _ ((y t).1.2 • F (y t).1.1 (y t).2) _ _ at d
    rw [show (y t).1 = a.1 from hconst hs] at d
    exact d
  simpa only [one_mul] using Segment.unscale (a := a.1.2) hd hscaled

end GC
