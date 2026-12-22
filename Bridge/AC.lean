module

public import Bridge.Flow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! Definition 1.1, finite piecewise constant controls. Link the word
semantics to a single absolutely continuous trajectory and the a.e. ODE. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal
namespace GC

variable {U E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : ℝ} {γ : ℝ → E} {F : U → E → E} {w : Word U} {u : ℝ → U}
    {p q : E}

/-- Values at the finitely many switches do not affect the a.e. equation. -/
def Plays (u : ℝ → U) (a : ℝ) : Word U → Prop
  | [] => True
  | (v,d) :: w => 0 < d ∧ (∀ t ∈ Ioo a (a+d), u t = v) ∧ Plays u (a+d) w

def AEFlow (F : U → E → E) (u : ℝ → U) (γ : ℝ → E) (a b : ℝ) :=
  ∀ᵐ t : ℝ, t ∈ Icc a b → HasDerivAt γ (F (u t) (γ t)) t

def Trajectory (F : U → E → E) (p : E) (T : ℝ) (q : E) :=
  ∃ (w : Word U) (u : ℝ → U) (γ : ℝ → E), duration w = T ∧ Plays u 0 w ∧
    γ 0 = p ∧ γ T = q ∧ AbsolutelyContinuousOnInterval γ 0 T ∧ AEFlow F u γ 0 T

theorem Plays.nonneg (h : Plays u a w) : 0 ≤ duration w := by
  induction w generalizing a with
  | nil => exact le_rfl
  | cons v w ih => exact add_nonneg h.1.le (ih h.2.2)

theorem Plays.congr {v : ℝ → U} (h : Plays u a w) (e : ∀ t > a, v t = u t) : Plays v a w := by
  induction w generalizing a with
  | nil => trivial
  | cons z w ih =>
    exact ⟨h.1,fun t ht => (e _ ht.1).trans (h.2.1 _ ht),
      ih h.2.2 (fun t ht => e _ (lt_trans (lt_add_of_pos_right _ h.1) ht))⟩

private theorem except (a : ℝ) : ∀ᵐ t : ℝ, t ≠ a := by
  rw [ae_iff]
  simp

omit [NormedSpace ℝ E] in
private theorem glue_lip {K L : ℝ≥0} (ha : a ≤ b) (hb : b ≤ c)
    (h : LipschitzOnWith K γ (Icc a b)) (k : LipschitzOnWith L γ (Icc b c)) :
    LipschitzOnWith (max K L) γ (Icc a c) := by
  have h₁ := (h.weaken (le_max_left K L)).dist_le_mul
  have h₂ := (k.weaken (le_max_right K L)).dist_le_mul
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm,dist_comm x]
    exact this y hy x hx (le_of_not_ge hxy)
  rcases le_total b x with hbx|hxb
  · exact h₂ _ ⟨hbx,hx.2⟩ _ ⟨hbx.trans hxy,hy.2⟩
  rcases le_total y b with hyb|hby
  · exact h₁ _ ⟨hx.1,hxb⟩ _ ⟨hy.1,hyb⟩
  have e : dist x b + dist b y = dist x y := by
    rw [Real.dist_eq,Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hxb),
      abs_of_nonpos (sub_nonpos.mpr hby),abs_of_nonpos (sub_nonpos.mpr hxy)]
    ring
  apply (dist_triangle _ (γ b) _).trans
  rw [← e,mul_add]
  exact add_le_add (h₁ _ ⟨hx.1,hxb⟩ _ ⟨ha,le_rfl⟩) (h₂ _ ⟨le_rfl,hb⟩ _ ⟨hby,hy.2⟩)

private theorem arc_lip {g : ℝ → E} (ha : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (h : ∀ t ∈ Icc a b, HasDerivWithinAt γ (g t) (Icc a b) t) :
    ∃ L, LipschitzOnWith L γ (Icc a b) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine ⟨⟨M,(norm_nonneg _).trans (hM a ⟨le_rfl,ha⟩)⟩,
    (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le h ?_⟩
  exact fun t ht => NNReal.coe_le_coe.mp (hM t ht)

private theorem extend_word [Nonempty U] (hc : ∀ v, Continuous (F v)) (hw : Run F p w q)
    (a : ℝ) : ∃ (u : ℝ → U) (γ : ℝ → E) (K : ℝ≥0), Plays u a w ∧ γ a = p ∧
      γ (a+duration w) = q ∧ LipschitzOnWith K γ (Icc a (a+duration w)) ∧
      AEFlow F u γ a (a+duration w) := by
  induction hw generalizing a with
  | nil p =>
    refine ⟨fun _ => Classical.arbitrary U,fun _ => p,0,trivial,rfl,rfl,
      (LipschitzWith.const p).lipschitzOnWith,?_⟩
    filter_upwards [except a] with t ht using by simp [duration,ht]
  | @cons p r q v d w hd k _ ih =>
    obtain ⟨u,y,L,hu,hy,hq,hL,dy⟩ := ih (a+d)
    obtain ⟨_,x,hp,hr,dx⟩ := k
    let z := fun t => if t ≤ a+d then x (t-a) else y t
    let c := fun t => if t < a+d then v else u t
    have ha : a ≤ a+d := by linarith
    have hb : a+d ≤ a+d+duration w := le_add_of_nonneg_right hu.nonneg
    have he (t) (ht : a+d ≤ t) : z t = y t := by
      rcases ht.eq_or_lt with rfl|hl
      · simp [z,hr,hy]
      exact ite_eq_right hl.not_ge
    have hm : MapsTo (fun t => t-a) (Icc a (a+d)) (Icc 0 d) := by
      rintro t ⟨h₁,h₂⟩
      constructor <;> linarith
    have hz (t) (ht : t ∈ Icc a (a+d)) :
        HasDerivWithinAt z (F v (z t)) (Icc a (a+d)) t := by
      have h := (dx _ (hm ht)).scomp (h := fun t => t-a) t
        ((hasDerivAt_id' t).sub_const a).hasDerivWithinAt hm
      rw [one_smul] at h
      rw [show z t = x (t-a) from ite_eq_left ht.2]
      exact h.congr (fun s hs => ite_eq_left hs.2) (ite_eq_left ht.2)
    obtain ⟨K,hK⟩ := arc_lip ha ((hc v).comp_continuousOn (HasDerivWithinAt.continuousOn hz)) hz
    simp only [duration,← add_assoc]
    refine ⟨c,z,max K L,⟨hd,fun t ht => ite_eq_left ht.2,hu.congr ?_⟩,
      by simp [z,ha,hp],(he _ hb).trans hq,glue_lip ha hb hK ?_,?_⟩
    · exact fun t ht => ite_eq_right ht.not_gt
    · apply LipschitzOnWith.of_dist_le_mul
      intro s hs t ht
      rw [he s hs.1,he t ht.1]
      exact hL.dist_le_mul _ hs _ ht
    · filter_upwards [except a,except (a+d),dy] with t ht ht' hdy
      intro h
      rcases lt_or_gt_of_ne ht' with hl|hr'
      · rw [show c t = v from ite_eq_left hl]
        exact (hz t ⟨h.1,hl.le⟩).hasDerivAt (Icc_mem_nhds (h.1.lt_of_ne ht.symm) hl)
      · rw [show c t = u t from ite_eq_right hr'.not_gt,he _ hr'.le]
        apply (hdy ⟨hr'.le,h.2⟩).congr_of_eventuallyEq
        filter_upwards [lt_mem_nhds hr'] with s hs using he _ (le_of_lt hs)

theorem Reach.trajectory [Nonempty U] (hc : ∀ u, Continuous (F u)) (h : Reach F p b q) :
    Trajectory F p b q := by
  obtain ⟨w,rfl,hw⟩ := h
  obtain ⟨u,x,K,hu,hp,hq,hl,hd⟩ := extend_word hc hw 0
  rw [zero_add] at hq hl hd
  exact ⟨w,u,x,rfl,hu,hp,hq,by
    rw [← uIcc_of_le hu.nonneg] at hl
    exact hl.absolutelyContinuousOnInterval,hd⟩

variable [CompleteSpace E]

/-- A continuous right hand side upgrades an absolutely continuous
solution of an a.e. equation to a classical solution on the piece. -/
theorem classical_rhs {v : ℝ → E} (hc : ContinuousOn v (Icc a b)) (ha : a ≤ b)
    (hac : AbsolutelyContinuousOnInterval γ a b)
    (h : ∀ᵐ t : ℝ, t ∈ Ioo a b → HasDerivAt γ (v t) t) :
    ∀ t ∈ Icc a b, HasDerivWithinAt γ (v t) (Icc a b) t := by
  let g := fun s => v (projIcc a b ha s)
  have hg : Continuous g :=
    (continuousOn_iff_continuous_domRestrict.mp hc).comp continuous_projIcc
  have he (t) (ht : t ∈ Icc a b) : g t = v t := by simp [g,projIcc_of_mem ha ht]
  let G := fun t => ∫ s in a..t, g s
  have dG (t) : HasDerivAt G (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable a t)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  obtain ⟨K,hK⟩ := arc_lip ha hg.continuousOn (fun t _ => (dG t).hasDerivWithinAt)
  rw [← uIcc_of_le ha] at hK
  have hac' := hac.sub hK.absolutelyContinuousOnInterval
  have hzero : ∀ᵐ t : ℝ, t ∈ uIcc a b → HasDerivAt (γ - G) 0 t := by
    rw [uIcc_of_le ha]
    filter_upwards [h,except a,except b] with t ht ha' hb'
    intro ht'
    have hy := (ht ⟨ht'.1.lt_of_ne ha'.symm,ht'.2.lt_of_ne hb'⟩).sub (dG t)
    rwa [he t ht',sub_self] at hy
  obtain ⟨C,hC⟩ := hac'.const_of_ae_hasDerivAt_zero hzero
  rw [uIcc_of_le ha] at hC
  have eq (s) (hs : s ∈ Icc a b) : γ s = C + G s := sub_eq_iff_eq_add.mp (hC s hs)
  intro t ht
  rw [← he _ ht]
  exact (dG t).const_add C |>.hasDerivWithinAt.congr eq (eq _ ht)

theorem classical_piece {f : E → E} (hf : Continuous f) (ha : a ≤ b)
    (hac : AbsolutelyContinuousOnInterval γ a b)
    (h : ∀ᵐ t : ℝ, t ∈ Ioo a b → HasDerivAt γ (f (γ t)) t) :
    ∀ t ∈ Icc a b, HasDerivWithinAt γ (f (γ t)) (Icc a b) t := by
  have hc : ContinuousOn γ (Icc a b) := by simpa [uIcc_of_le ha] using hac.continuousOn
  exact classical_rhs (hf.comp_continuousOn hc) ha hac h

theorem Plays.run (hc : ∀ v, Continuous (F v)) (h : Plays u a w)
    (hac : AbsolutelyContinuousOnInterval γ a (a+duration w))
    (hd : AEFlow F u γ a (a+duration w)) :
    Run F (γ a) w (γ (a+duration w)) := by
  induction w generalizing a with
  | nil => simpa [duration] using Run.nil (F := F) (γ a)
  | cons z w ih =>
    obtain ⟨v,d⟩ := z
    obtain ⟨hd',hv,hw⟩ := h
    have ha : a ≤ a+d := by linarith
    have hb : a+d ≤ a+d+duration w := le_add_of_nonneg_right hw.nonneg
    simp only [duration,← add_assoc] at hac hd ⊢
    have h₁ : AbsolutelyContinuousOnInterval γ a (a+d) :=
      hac.mono (by rw [uIcc_of_le ha,uIcc_of_le (ha.trans hb)]; exact Icc_subset_Icc_right hb)
    have h₂ : AbsolutelyContinuousOnInterval γ (a+d) (a+d+duration w) :=
      hac.mono (by rw [uIcc_of_le hb,uIcc_of_le (ha.trans hb)]; exact Icc_subset_Icc_left ha)
    have hseg := classical_piece (hc v) ha h₁ (by
      filter_upwards [hd] with s hs
      intro hh
      rw [← hv _ hh]
      exact hs ⟨hh.1.le,hh.2.le.trans hb⟩)
    have hm : MapsTo (fun s => a+s) (Icc 0 d) (Icc a (a+d)) :=
      fun _ hs => ⟨le_add_of_nonneg_right hs.1,add_le_add_right hs.2 _⟩
    refine .cons hd' ⟨hd'.le,fun s => γ (a+s),by simp,rfl,?_⟩ (ih hw h₂ ?_)
    · intro s hs
      simpa [Function.comp_def] using (hseg _ (hm hs)).scomp (h := fun t => a+t) s
        ((hasDerivAt_id' s).const_add a).hasDerivWithinAt hm
    · filter_upwards [hd] with s hs ht using hs ⟨ha.trans ht.1,ht.2⟩

theorem reach_iff_trajectory [Nonempty U] (hc : ∀ v, Continuous (F v)) :
    Reach F p b q ↔ Trajectory F p b q := by
  refine ⟨Reach.trajectory hc,?_⟩
  rintro ⟨w,u,γ,rfl,hu,rfl,rfl,hac,hd⟩
  refine ⟨w,rfl,?_⟩
  have hr := hu.run hc (γ := γ) (by simpa using hac) (by simpa using hd)
  simpa using hr

end GC
