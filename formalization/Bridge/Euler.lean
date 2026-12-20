module

public import Bridge.Integer
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Section 4.3. The finite-escape check for explicit Euler. The
coordinatewise projection is used only to construct a solution. We prove
that it is the identity along this whole solution. -/
@[expose] public section
noncomputable section
open Set Metric Real
open scoped NNReal
namespace GC.Euler

variable {n : ℕ} {R B h s : ℝ} {K : ℝ≥0} {f : Vec n → Vec n} {x y : Vec n}

def clip (hr : 0 ≤ R) (x : Vec n) : Vec n :=
  fun i => (projIcc (-R) R (by linarith) (x i)).val

theorem clip_mem (hr : 0 ≤ R) (x : Vec n) : clip hr x ∈ closedBall (0 : Vec n) R := by
  rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg hr]
  intro i
  rw [Real.norm_eq_abs,abs_le]
  exact (projIcc (-R) R (by linarith) (x i)).property

theorem clip_eq (hr : 0 ≤ R) (hx : ‖x‖ ≤ R) : clip hr x = x := by
  funext i
  have hi := (norm_le_pi_norm x i).trans hx
  rw [Real.norm_eq_abs,abs_le] at hi
  simp [clip,projIcc_of_mem _ hi]

theorem extension (hr : 0 ≤ R) (hl : LipschitzOnWith K f (closedBall 0 R)) :
    LipschitzWith K (f ∘ clip hr) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  refine (hl.dist_le_mul _ (clip_mem hr u) _ (clip_mem hr v)).trans
    (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
  rw [dist_pi_le_iff dist_nonneg]
  intro i
  have h₁ := (LipschitzWith.projIcc (show -R ≤ R by linarith)).dist_le_mul (u i) (v i)
  rw [NNReal.coe_one,one_mul] at h₁
  exact h₁.trans (dist_le_pi_dist _ _ _)

theorem whole_arc (hl : LipschitzWith K f) (hh : 0 ≤ h) (x : Vec n) :
    ∃ γ, γ 0 = x ∧ Solves f h γ := by
  have hy : Segment (fun _ : ℝ => 0) 0 h 0 := ⟨hh,fun _ => 0,rfl,rfl,
    fun t _ => hasDerivWithinAt_const _ _ _⟩
  obtain ⟨_,_,γ,hx,_,hγ⟩ := hy.skew (fun _ => f) (fun _ => continuous_const)
    K (fun _ _ _ _ _ => hl) x
  exact ⟨fun t => (γ t).1,congrArg Prod.fst hx,fun t ht => deriv_fst (hγ t ht)⟩

def err (B h : ℝ) (K : ℝ≥0) (t : ℝ) := B*h*(exp (K*t)-1)

theorem err_mono (hb : 0 ≤ B) (hh : 0 ≤ h) (K : ℝ≥0) : Monotone (err B h K) :=
  fun _ _ e => mul_le_mul_of_nonneg_left
    (sub_le_sub_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left e K.coe_nonneg)) 1)
    (mul_nonneg hb hh)

theorem gronwall_step (hk : 0 < K) (B h s t : ℝ) :
    gronwallBound (err B h K s) K (0 + K*(B*h)) (t-0) = err B h K (s+t) := by
  have hp := NNReal.coe_pos.mpr hk
  simp only [gronwallBound_of_K_ne_0 hp.ne',err,mul_add (K:ℝ) s t,Real.exp_add,
    zero_add,sub_zero]
  field_simp
  ring

/-- The error bound starts with the accumulated error at the preceding
vertex. Only the two vertex bounds are used to constrain the interpolant. -/
theorem step (hr : 1 < R) (hb : 0 ≤ B) (hk : 0 < K) (hh : 0 < h)
    (hl : LipschitzOnWith K f (closedBall 0 R))
    (hB : ∀ z ∈ closedBall (0 : Vec n) R, ‖f z‖ ≤ B)
    (hy : ‖y‖ ≤ R-1) (hy' : ‖y + h • f y‖ ≤ R-1)
    (hxy : dist x y ≤ err B h K s) (he : err B h K (s+h) < 1) :
    ∃ z, Segment f x h z ∧ dist z (y + h • f y) ≤ err B h K (s+h) := by
  have hR : 0 ≤ R := by linarith
  let v := f ∘ clip hR
  have hv : LipschitzWith K v := extension hR hl
  obtain ⟨γ,hx,hγ⟩ := whole_arc hv hh.le x
  let w (t : ℝ) := y + t • f y
  have dw (t) : HasDerivAt w (f y) t := by
    simpa [w] using (((hasDerivAt_id' t).smul_const (f y)).const_add y)
  have tube (t) (ht : t ∈ Icc 0 h) : ‖w t‖ ≤ R-1 := by
    have e : w t = (1 - t/h) • y + (t/h) • (y + h • f y) := by
      rw [smul_add,← mul_smul,div_mul_cancel₀ _ hh.ne']
      unfold w
      module
    rw [e,← mem_closedBall_zero_iff]
    exact (convex_closedBall _ _) (mem_closedBall_zero_iff.mpr hy)
      (mem_closedBall_zero_iff.mpr hy') (sub_nonneg.mpr ((div_le_one hh).mpr ht.2))
      (div_nonneg ht.1 hh.le) (by ring)
  have hBy := hB y (mem_closedBall_zero_iff.mpr (by linarith))
  have resid (t) (ht : t ∈ Ico 0 h) : dist (f y) (v (w t)) ≤ K*(B*h) := by
    have e : v y = f y := congrArg f (clip_eq hR (by linarith))
    refine (show dist (f y) (v (w t)) ≤ (K:ℝ) * dist y (w t) by
      rw [← e]; exact hv.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    rw [show w t = y + t • f y from rfl, dist_self_add_right, norm_smul,Real.norm_eq_abs,
      abs_of_nonneg ht.1,mul_comm]
    exact mul_le_mul hBy ht.2.le ht.1 hb
  have bound (t) (ht : t ∈ Icc 0 h) : dist (γ t) (w t) ≤ err B h K (s+t) := by
    rw [← gronwall_step hk]
    refine dist_le_of_approx_trajectories_ODE (v := fun _ => v)
      (f' := fun r => v (γ r)) (g' := fun _ => f y) (fun _ => hv)
      hγ.cont ?_ (by simp) (fun r _ => (dw r).continuousAt.continuousWithinAt)
      (fun r _ => (dw r).hasDerivWithinAt) resid (by simpa [hx,w] using hxy) _ ht
    exact fun r h' => (hγ _ (Ico_subset_Icc_self h')).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE h'.2) (Icc_subset_Icc_left h'.1))
  refine ⟨γ h,⟨hh.le,γ,hx,rfl,?_⟩,bound h ⟨hh.le,le_rfl⟩⟩
  intro t ht
  have hx' : ‖γ t‖ ≤ R := by
    have e := (bound t ht).trans ((err_mono hb hh.le K) (add_le_add_right ht.2 s))
    rw [dist_eq_norm] at e
    linarith [tube t ht,norm_le_norm_sub_add (γ t) (w t)]
  simpa only [v,Function.comp_apply,clip_eq hR hx'] using hγ t ht

variable {U : Type*} {F : U → Vec n → Vec n} {T : ℝ} {l : ℕ}

/-- A prefix of a checked Euler computation. For one normalized piece
with physical duration d take N successive steps with that same (u,d).
The index T accumulates *physical* time, while l counts the steps. -/
inductive Checked (F : U → Vec n → Vec n) (R B : ℝ) (K : ℝ≥0) (h : ℝ) (x : Vec n) :
    ℕ → ℝ → Vec n → Prop
  | zero : ‖x‖ ≤ R-1 → Checked F R B K h x 0 0 x
  | snoc {l : ℕ} {T : ℝ} {y : Vec n} (u : U) (d : ℝ) :
      Checked F R B K h x l T y → 0 < d →
      LipschitzOnWith K (fun z => d • F u z) (closedBall 0 R) →
      (∀ z ∈ closedBall (0 : Vec n) R, ‖d • F u z‖ ≤ B) →
      ‖y + h • d • F u y‖ ≤ R-1 →
      Checked F R B K h x (l+1) (T+h*d) (y+h • d • F u y)

theorem Checked.vertex (c : Checked F R B K h x l T y) : ‖y‖ ≤ R-1 := by
  cases c with
  | zero h => exact h
  | snoc _ _ _ _ _ _ h => exact h

theorem Checked.sound (c : Checked F R B K h x l T y)
    (hr : 1 < R) (hb : 0 ≤ B) (hk : 0 < K) (hh : 0 < h)
    (he : err B h K (l*h) < 1) :
    ∃ z, Reach F x T z ∧ dist z y ≤ err B h K (l*h) := by
  induction c with
  | zero _ => exact ⟨x,Reach.refl F x,by simp [err]⟩
  | @snoc l T y u d c hd hl hB hy ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at he ⊢
    obtain ⟨z,hz,ez⟩ := ih (lt_of_le_of_lt
      (err_mono hb hh.le K (le_add_of_nonneg_right hh.le)) he)
    obtain ⟨w,hw,ew⟩ := step hr hb hk hh hl hB c.vertex hy ez he
    exact ⟨w,hz.trans (Reach.single (Segment.unscale hd hw)),ew⟩

/-- (4.3)–(4.4) at kN, with the paper's rational majorant. -/
theorem checked_endpoint {k N L : ℕ}
    (c : Checked F R B (L : ℝ≥0) (1/N) x (k*N) T y)
    (hr : 1 < R) (hb : 0 < B) (hL : 0 < L) (hN : 0 < N)
    (he : B*3^(k*L)/(N:ℝ) < 1) :
    ∃ z, Reach F x T z ∧ dist z y < B*3^(k*L)/(N:ℝ) := by
  have hn : 0 < (N:ℝ) := by positivity
  have h₁ : exp ((L:ℝ)*((k*N:ℕ)*(1/(N:ℝ)))) ≤ (3:ℝ)^(k*L) := by
    have e : (L:ℝ)*((k*N:ℕ)*(1/(N:ℝ))) = ((k*L : ℕ):ℝ)*1 := by
      push_cast
      field_simp
    rw [e,exp_nat_mul]
    exact pow_le_pow_left₀ (exp_nonneg 1) exp_one_lt_three.le _
  have hh : err B (1/N) L ((k*N:ℕ)*(1/(N:ℝ))) < B*3^(k*L)/(N:ℝ) := by
    unfold err
    rw [NNReal.coe_natCast]
    calc
      _ < B*(1/(N:ℝ))*3^(k*L) :=
        mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = _ := by ring
  obtain ⟨z,hz,hd⟩ := c.sound hr hb.le (by exact_mod_cast hL) (by positivity) (hh.trans he)
  exact ⟨z,hz,hd.trans_lt hh⟩

end GC.Euler
