module

public import Bridge.Fold

/-! Existence for the affine limiting motion of X in (A.9).
A uniform time step comes from the Lipschitz constant. The radius of each
Picard ball may depend on the current initial value. -/

@[expose] public section
noncomputable section
open Set Metric
open scoped NNReal
namespace GC
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace X]

private theorem short_arc {T : ℝ} (hT : 0 ≤ T) (F : ℝ → X → X) (K : ℝ≥0)
    (lip : ∀ t ∈ Icc 0 T, LipschitzWith K (F t))
    (cont : ∀ x, ContinuousOn (fun t => F t x) (Icc 0 T))
    (hs : (K + 1 : ℝ) * T ≤ 1) (p : X) :
    ∃ x : ℝ → X, x 0 = p ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt x (F t (x t)) (Icc 0 T) t := by
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn (cont p)
  have ha : 0 ≤ A := (norm_nonneg _).trans (hA 0 ⟨le_rfl,hT⟩)
  let a : ℝ≥0 := ⟨A,ha⟩
  have h : IsPicardLindelof F (⟨0,le_rfl,hT⟩ : Icc 0 T) p a 0 ((K+1)*a) K := by
    refine ⟨fun t ht => (lip t ht).lipschitzOnWith, fun x _ => cont x, ?_, ?_⟩
    · intro t ht x hx
      have hk := (lip t ht).dist_le_mul x p
      rw [dist_eq_norm] at hk
      simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one]
      calc
        ‖F t x‖ ≤ ‖F t x - F t p‖ + ‖F t p‖ := norm_le_norm_sub_add _ _
        _ ≤ K * (a : ℝ) + (a : ℝ) := add_le_add
          (hk.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) K.coe_nonneg)) (hA t ht)
        _ = _ := by ring
    · simp only [sub_zero,NNReal.coe_zero,max_eq_left hT,NNReal.coe_mul,NNReal.coe_add,
        NNReal.coe_one]
      calc
        _ = (K + 1 : ℝ) * T * a := by ring
        _ ≤ 1 * (a : ℝ) := mul_le_mul_of_nonneg_right hs ha
        _ = _ := by ring
  exact h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- A globally Lipschitz first equation along the given second trajectory
cannot escape before the second trajectory ends. -/
theorem Segment.skew {g : Y → Y} {y z : Y} {T : ℝ} (hy : Segment g y T z)
    (F : Y → X → X) (hc : ∀ x, Continuous (fun y => F y x))
    (K : ℝ≥0)
    (hpath : ∀ s v, 0 ≤ s → s ≤ T → Segment g y s v → LipschitzWith K (F v))
    (p : X) :
    ∃ q, Segment (fun u : X × Y => (F u.2 u.1, g u.2)) (p,y) T (q,z) := by
  obtain ⟨ht,u,rfl,rfl,hu⟩ := hy
  let H := fun v : X × Y => (F v.2 v.1,g v.2)
  have hK : 0 < (K+1 : ℝ) := by positivity
  have step (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
      (hs : (K+1 : ℝ)*(b-a) ≤ 1) (w : X) :
      ∃ v, Segment H (w,u a) (b-a) (v,u b) := by
    have hcut := hu.cut ha hb
    have hk (s) (h : s ∈ Icc 0 (b-a)) : LipschitzWith K (F (u (s+a))) := by
      have h0 : 0 ≤ s+a := add_nonneg h.1 ha
      have h1 : s+a ≤ T := by linarith [h.2]
      exact hpath _ _ h0 h1 ⟨h0,u,rfl,rfl,
        fun t ht' => (hu t (Icc_subset_Icc_right h1 ht')).mono (Icc_subset_Icc_right h1)⟩
    obtain ⟨x,hx,dx⟩ := short_arc (sub_nonneg.mpr hab) (fun s => F (u (s+a))) K hk
      (fun x => (hc x).comp_continuousOn hcut.cont) hs w
    exact ⟨x (b-a), sub_nonneg.mpr hab, fun t => (x t,u (t+a)),by simp [hx],by simp,
      fun t h => (dx t h).prodMk (hcut t h)⟩
  have reach (n : ℕ) (b : ℝ) (h0 : 0 ≤ b) (hb : b ≤ T) (hn : (K+1 : ℝ)*b ≤ n) :
      ∃ q, Segment H (p,u 0) b (q,u b) := by
    induction n generalizing b with
    | zero =>
      have he : b = 0 := by
        by_contra! ne
        exact (not_lt_of_ge (show (K+1 : ℝ)*b ≤ 0 by simpa using hn))
          (mul_pos hK (lt_of_le_of_ne h0 (Ne.symm ne)))
      subst b
      exact ⟨p,Segment.zero _ _⟩
    | succ n ih =>
      let a := max 0 (b - 1 / (K+1 : ℝ))
      have ha : 0 ≤ a := le_max_left _ _
      have hab : a ≤ b := max_le h0 (sub_le_self _ (by positivity))
      have h₁ : (K+1 : ℝ)*a ≤ n := by
        rw [mul_max_of_nonneg _ _ hK.le, mul_zero, mul_sub, mul_one_div,
          div_self hK.ne']
        push_cast at hn
        exact max_le (by positivity) (by linarith)
      have h₂ : (K+1 : ℝ)*(b-a) ≤ 1 := by
        rw [mul_comm, ← le_div_iff₀ hK]
        exact sub_le_comm.mp (le_max_right _ _)
      obtain ⟨w,hw⟩ := ih a ha (hab.trans hb) h₁
      obtain ⟨v,hv⟩ := step a b ha hab hb h₂ w
      exact ⟨v,by simpa using hw.join hv⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((K+1 : ℝ)*T)
  exact reach n T ht le_rfl hn.le

namespace Plant
variable [FiniteDimensional ℝ Y] (P : Plant X Y)

/-- (A.9) in the state (X,w_R), with ε = 1/R, α = k R. -/
def spin (k ε : ℝ) (s : X × Y) : X × Y :=
  (ε • P.g s.1 + P.B s.1 s.2, k • P.Ω s.2)

theorem spin_exists {T : ℝ} {y z : Y} (hy : Segment P.Ω y T z) (x : X) :
    ∃ w, Segment (P.spin 1 0) (x,y) T (w,z) := by
  obtain ⟨ht,u,rfl,rfl,hu⟩ := hy
  have hc := P.L.flip.continuous.comp_continuousOn hu.cont
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let K : ℝ≥0 := ⟨M,(norm_nonneg _).trans (hM 0 ⟨le_rfl,ht⟩)⟩
  have hLip (s : ℝ) (v : Y) (hs : 0 ≤ s) (hs' : s ≤ T) (hv : Segment P.Ω (u 0) s v) :
      LipschitzWith K (fun a => P.B a v) := by
    have e : v = u s := Segment.unique P.Ω.contDiff hv
      ⟨hs,u,rfl,rfl,fun t ht' =>
        (hu t (Icc_subset_Icc_right hs' ht')).mono (Icc_subset_Icc_right hs')⟩
    subst v
    have hl : LipschitzWith K (P.L.flip (u s)) :=
      (P.L.flip (u s)).lipschitzWith.weaken (show ‖P.L.flip (u s)‖₊ ≤ K from
        NNReal.coe_le_coe.mp (hM s ⟨hs,hs'⟩))
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa [B,dist_add_left] using hl.dist_le_mul a b
  have hseg : Segment P.Ω (u 0) T (u T) := ⟨ht,u,rfl,rfl,hu⟩
  unfold spin
  simpa using hseg.skew (fun v a => P.B a v) (fun a => (P.B a).continuous) K hLip x

end Plant
end GC
