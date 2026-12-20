module

public import Bridge.Words
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Continuous dependence up to the *given* terminal time. A finite subdivision
of the reference trajectory allows a different Picard ball at every step. -/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology NNReal
namespace GC

variable {E D U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {f : E → E} {p q r : E} {T S : ℝ} {x y : ℝ → E}

theorem deriv_fst {z : ℝ → E × D} {v : E × D} {t : ℝ} {s : Set ℝ}
    (h : HasDerivWithinAt z v s t) : HasDerivWithinAt (fun t => (z t).1) v.1 s t :=
  (ContinuousLinearMap.fst ℝ E D).hasFDerivAt.comp_hasDerivWithinAt t h

theorem deriv_snd {z : ℝ → E × D} {v : E × D} {t : ℝ} {s : Set ℝ}
    (h : HasDerivWithinAt z v s t) : HasDerivWithinAt (fun t => (z t).2) v.2 s t :=
  (ContinuousLinearMap.snd ℝ E D).hasFDerivAt.comp_hasDerivWithinAt t h

theorem Solves.cont (h : Solves f T x) : ContinuousOn x (Icc 0 T) :=
  fun t ht => (h t ht).continuousWithinAt

theorem Solves.cut (h : Solves f T x) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) :
    Solves f (b-a) (fun t => x (t+a)) := by
  have hm : MapsTo (fun t => t+a) (Icc 0 (b-a)) (Icc 0 T) := by
    rintro s ⟨h₁,h₂⟩
    constructor <;> linarith
  intro t ht
  simpa [Function.comp_def] using (h _ (hm ht)).scomp t
    ((hasDerivAt_id' t).add_const a).hasDerivWithinAt hm

/-- Glue adjacent solutions of the same field. The derivatives at the join agree. -/
theorem Segment.join (h : Segment f p T q) (k : Segment f q S r) :
    Segment f p (T+S) r := by
  obtain ⟨ht,x,hp,hq,hx⟩ := h
  obtain ⟨hs,y,hq',hr,hy⟩ := k
  let z t := if t ≤ T then x t else y (t-T)
  have hz (t : ℝ) (h : t ≤ T) : z t = x t := ite_eq_left h
  have hw (t : ℝ) (h : T ≤ t) : z t = y (t-T) := by
    rcases h.eq_or_lt with he|hl
    · subst t
      simp [z,hq,hq']
    · exact ite_eq_right hl.not_ge
  have hm : MapsTo (fun t => t-T) (Icc T (T+S)) (Icc 0 S) := by
    rintro t ⟨h₁,h₂⟩
    constructor <;> linarith
  have hts : T ≤ T+S := by linarith
  refine ⟨add_nonneg ht hs,z,(hz _ ht).trans hp,by rw [hw _ hts, add_sub_cancel_left,hr],?_⟩
  have left (t) (h : t ∈ Icc 0 T) : HasDerivWithinAt z (f (z t)) (Icc 0 T) t := by
    rw [hz _ h.2]
    exact (hx _ h).congr (fun s hs' => hz s hs'.2) (hz _ h.2)
  have right (t) (h : t ∈ Icc T (T+S)) :
      HasDerivWithinAt z (f (z t)) (Icc T (T+S)) t := by
    rw [hw _ h.1]
    have d := (hy _ (hm h)).scomp (h := fun s => s-T) t ((hasDerivAt_id' t).sub_const T).hasDerivWithinAt hm
    rw [one_smul] at d
    exact d.congr (fun s hs' => hw s hs'.1) (hw _ h.1)
  intro t ht'
  rw [← Icc_union_Icc_eq_Icc ht hts]
  apply HasDerivWithinAt.union
  · by_cases h : t ∈ Icc 0 T
    · exact left _ h
    · rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
      exact .of_notMem_closure (by rwa [isClosed_Icc.closure_eq])
  · by_cases h : t ∈ Icc T (T+S)
    · exact right _ h
    · rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
      exact .of_notMem_closure (by rwa [isClosed_Icc.closure_eq])

variable [FiniteDimensional ℝ E]

theorem Solves.unique (hf : ContDiff ℝ 1 f) (hx : Solves f T x) (hy : Solves f T y)
    (h : x 0 = y 0) : EqOn x y (Icc 0 T) := by
  have hc := (isCompact_Icc.image_of_continuousOn hx.cont).union
    (isCompact_Icc.image_of_continuousOn hy.cont)
  obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall 0
  obtain ⟨K,hK⟩ := hf.contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_closedBall (0 : E) R) (isCompact_closedBall _ _)
  refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => f)
    (s := fun _ => closedBall 0 R) (fun _ _ => hK) hx.cont ?_ ?_ hy.cont ?_ ?_ h
  · exact fun t ht => (hx t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
  · exact fun t ht => hR (.inl ⟨t,Ico_subset_Icc_self ht,rfl⟩)
  · exact fun t ht => (hy t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
  · exact fun t ht => hR (.inr ⟨t,Ico_subset_Icc_self ht,rfl⟩)

theorem Segment.unique (hf : ContDiff ℝ 1 f) (h : Segment f p T q) (k : Segment f p T r) :
    q = r := by
  obtain ⟨ht,x,hp,rfl,hx⟩ := h
  obtain ⟨_,y,hp',rfl,hy⟩ := k
  exact Solves.unique hf hx hy (hp.trans hp'.symm) ⟨ht,le_rfl⟩

/-- A local choice of the terminal value at a *fixed* time. -/
def Stable (f : E → E) (p : E) (T : ℝ) (q : E) : Prop :=
  ∃ φ : E → E, Tendsto φ (𝓝 p) (𝓝 q) ∧ ∀ᶠ z in 𝓝 p, Segment f z T (φ z)

omit [FiniteDimensional ℝ E] in
theorem Stable.join (h : Stable f p T q) (k : Stable f q S r) : Stable f p (T+S) r := by
  obtain ⟨φ,hφ,h1⟩ := h
  obtain ⟨ψ,hψ,h2⟩ := k
  refine ⟨ψ ∘ φ,hψ.comp hφ,?_⟩
  filter_upwards [h1, hφ.eventually h2] with z hz hz' using hz.join hz'

private theorem small (hf : ContDiff ℝ 1 f) (p : E) :
    ∃ ε > (0 : ℝ), ∃ V ∈ 𝓝 p, ∀ z ∈ V, ∀ d ∈ Icc 0 ε, ∀ y,
      Segment f z d y → Stable f z d y := by
  obtain ⟨ε,hε,a,r,L,K,hr,H⟩ := IsPicardLindelof.of_contDiffAt_one (hf.contDiffAt (x := p))
  obtain ⟨φ,hφ,K',hK⟩ := (H 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  refine ⟨ε,hε,ball p r,ball_mem_nhds p hr,?_⟩
  intro z hz d hd y hy
  have sub : Icc 0 d ⊆ Icc (0-ε) (0+ε) := Icc_subset_Icc (by linarith) (by simpa using hd.2)
  have hseg (w) (hw : w ∈ closedBall p r) : Segment f w d (φ w d) :=
    ⟨hd.1, φ w,(hφ w hw).1,rfl,fun t ht => ((hφ w hw).2 _ (sub ht)).mono sub⟩
  have hmem := mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
  refine ⟨fun w => φ w d,?_,eventually_of_mem hmem hseg⟩
  rw [Segment.unique hf hy (hseg _ (ball_subset_closedBall hz))]
  exact (hK _ (sub ⟨hd.1,le_rfl⟩)).continuousOn.continuousAt hmem

/-- Picard–Lindelöf along an existing compact arc. No completeness of the vector field. -/
theorem Segment.stable (hf : ContDiff ℝ 1 f) (h : Segment f p T q) : Stable f p T q := by
  obtain ⟨ht,x,rfl,rfl,hx⟩ := h
  have localStep (s : Icc 0 T) : ∃ V : Set (Icc 0 T), IsOpen V ∧ s ∈ V ∧
      ∀ a ∈ V, ∀ b ∈ V, a ≤ b → Stable f (x a) (b.val-a.val) (x b) := by
    obtain ⟨ε,hε,W,hW,H⟩ := small hf (x s)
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
  have allSteps (i : ℕ) : Stable f (x 0) (t i).val (x (t i)) := by
    induction i with
    | zero =>
      rw [h0]
      exact ⟨id,tendsto_id,Eventually.of_forall (Segment.zero f)⟩
    | succ i ih =>
      obtain ⟨s,hsub⟩ := hc i
      have hi := hmono (Nat.le_succ i)
      simpa using ih.join (hv s _ (hsub ⟨le_rfl,hi⟩) _ (hsub ⟨hi,le_rfl⟩) hi)
  simpa [hm m le_rfl] using allSteps m

/-- Vary the parameter and initial point together. The last coordinate is
frozen by the augmented ODE, including for nonzero parameters. -/
theorem Segment.perturb {H : ℝ → E → E} (hH : ContDiff ℝ 1 (Function.uncurry H))
    (h : Segment (H 0) p T q) {z : ℝ → E} (hz : Tendsto z (𝓝[>] 0) (𝓝 p)) :
    ∃ w : ℝ → E, Tendsto w (𝓝[>] 0) (𝓝 q) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), Segment (H ε) (z ε) T (w ε) := by
  let G : ℝ × E → ℝ × E := fun a => (0,H a.1 a.2)
  have hG : ContDiff ℝ 1 G := contDiff_const.prodMk hH
  obtain ⟨ht,x,hp,hq,hx⟩ := h
  have h₀ : Segment G (0,p) T (0,q) :=
    ⟨ht,fun t => (0,x t),by simp [hp],by simp [hq],
      fun t hs => (hasDerivWithinAt_const t _ (0 : ℝ)).prodMk (hx t hs)⟩
  obtain ⟨φ,hφ,hseg⟩ := h₀.stable hG
  have hlim : Tendsto (fun ε => (ε,z ε)) (𝓝[>] 0) (𝓝 (0,p)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.prodMk_nhds hz
  refine ⟨fun ε => (φ (ε,z ε)).2,(hφ.comp hlim).snd_nhds,?_⟩
  filter_upwards [hlim.eventually hseg] with ε hε
  obtain ⟨_,y,hy,hw,dy⟩ := hε
  have hconst : EqOn (fun t => (y t).1) (fun _ => ε) (Icc 0 T) :=
    Solves.unique (f := fun _ : ℝ => 0) contDiff_const
      (fun t h => deriv_fst (dy t h)) (fun t _ => hasDerivWithinAt_const t _ ε)
      (congrArg Prod.fst hy)
  refine ⟨ht,fun t => (y t).2,congrArg Prod.snd hy,congrArg Prod.snd hw,?_⟩
  intro t hs
  have d := deriv_snd (dy t hs)
  change HasDerivWithinAt _ (H (y t).1 (y t).2) _ _ at d
  rw [show (y t).1 = ε from hconst hs] at d
  exact d

/-- A real constant piece can be appended at a point of the joint closure.
The approximating words may arrive at different times. -/
theorem Joint.append {F : U → E → E} {u : U} {t : ℝ}
    (h : (q,t) ∈ Joint F p) (hf : ContDiff ℝ 1 (F u)) (k : Segment (F u) q T r) :
    (r,t+T) ∈ Joint F p := by
  obtain ⟨φ,hφ,hseg⟩ := k.stable hf
  let ψ := fun a : E × ℝ => (φ a.1,a.2+T)
  have hψ : Tendsto ψ (𝓝 (q,t)) (𝓝 (r,t+T)) :=
    (hφ.comp (continuousAt_fst (p := (q,t))).tendsto).prodMk_nhds
      ((continuousAt_snd (p := (q,t))).add_const T).tendsto
  rw [Joint, _root_.mem_closure_iff_frequently] at h ⊢
  intro hn
  apply h
  filter_upwards [hψ.eventually hn, (continuousAt_fst (p := (q,t))).tendsto.eventually hseg]
    with a ha hb
  exact fun hreach => ha (Reach.trans hreach (Reach.single (u := u) hb))

end GC
