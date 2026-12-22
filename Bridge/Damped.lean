module

public import Bridge.Forcing
public import Bridge.Obstruction

/-! Construction 3.2, with (3.5) proved by differentiating the pairing.
The obstruction works for every absolutely continuous solution. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace GC.Test
variable {d ℓ : ℕ}
abbrev State (d : ℕ) := (Point d × Planar d) × ℝ
abbrev Input (d : ℕ) := (Point d × Planar d) × ℝ × Point d

def planarField (z : Planar d) (u : Point d) (v : Planar d) (b : ℝ) : Planar d :=
  fun p => -z p + (if p.2 then -u p.1 * z (p.1,false) + b^2 else u p.1 * z (p.1,true)) + v p

def heightField (A : Family d ℓ) (r : Fin (d+1)) (x : Point d) (h : ℝ)
    (v : Planar d) (b : ℝ) (Y : Point d) :=
  -h + x r ^ 2 * W (x 0) - loss A x b Y - 1 - ((d:ℝ)+1) * b^2 -
    (∑ i : Fin (d+1), v (i,true)) - 4 * size x * ∑ i, v i ^ 2

def damped (A : Family d ℓ) (r : Fin (d+1)) (w : Input d) (p : State d) : State d :=
  ((w.1.1,planarField p.1.2 w.1.1 w.1.2 w.2.1),
    heightField A r p.1.1 p.2 w.1.2 w.2.1 w.2.2)

def pairAt (p : State d) (i : Fin (d+1)) : ℝ :=
  p.1.2 (i,true) * cos (p.1.1 i) + p.1.2 (i,false) * sin (p.1.1 i)

def V (p : State d) := p.2 + ∑ i, pairAt p i

def change (p : State d) (w : Input d) (i : Fin (d+1)) :=
  -pairAt p i + w.2.1^2 * cos (p.1.1 i) +
    (w.1.2 (i,true) * cos (p.1.1 i) + w.1.2 (i,false) * sin (p.1.1 i))

variable {A : Family d ℓ} {r : Fin (d+1)} {p : ℝ → State d} {w : Input d} {t T : ℝ}

theorem pairing (h : HasDerivAt p (damped A r w (p t)) t) (i : Fin (d+1)) :
    HasDerivAt (fun s => pairAt (p s) i) (change (p t) w i) t := by
  have hp := deriv_fst (hasDerivWithinAt_univ.mpr h)
  have hx := hasDerivAt_pi.mp (hasDerivWithinAt_univ.mp (deriv_fst hp)) i
  have hz := hasDerivAt_pi.mp (hasDerivWithinAt_univ.mp (deriv_snd hp))
  convert ((hz (i,true)).mul hx.cos).add ((hz (i,false)).mul hx.sin) using 1
  · rfl
  simp [change,pairAt,damped,planarField]
  ring

theorem rate (A : Family d ℓ) (r : Fin (d+1)) (w : Input d) (z : State d) :
    (damped A r w z).2 + (∑ i, change z w i) =
    forcing A r z.1.1 w.2.1 w.2.2 w.1.2 - V z := by
  have e (i : Fin (d+1)) : change z w i =
      -pairAt z i + w.2.1^2 - w.2.1^2 / 2 * chord (z.1.1 i) +
      w.1.2 (i,true) + (w.1.2 (i,true) * dev z.1.1 (i,true) +
        w.1.2 (i,false) * dev z.1.1 (i,false)) := by
    have eq : chord (z.1.1 i) = 2 - 2 * cos (z.1.1 i) := by
      unfold chord
      linarith [sin_sq_add_cos_sq (z.1.1 i)]
    rw [eq]
    simp only [change,dev,ite_true,Bool.false_eq_true,ite_false]
    ring
  simp only [damped,heightField,e,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_neg_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one,← Finset.mul_sum,forcing,cost,V,errorSq]
  rw [Fintype.sum_prod_type (f := fun i => w.1.2 i * dev z.1.1 i)]
  simp only [Fintype.sum_bool,Finset.sum_add_distrib]
  ring

theorem V_deriv (h : HasDerivAt p (damped A r w (p t)) t) :
    HasDerivAt (V ∘ p) (forcing A r (p t).1.1 w.2.1 w.2.2 w.1.2 - V (p t)) t := by
  rw [← rate]
  exact (hasDerivWithinAt_univ.mp (deriv_snd (hasDerivWithinAt_univ.mpr h))).add
    (HasDerivAt.fun_sum (fun i _ => pairing h i))

theorem V_ac (hp : AbsolutelyContinuousOnInterval p 0 T) (H : ℝ) :
    AbsolutelyContinuousOnInterval (fun t => exp t * (V (p t) - H)) 0 T := by
  obtain ⟨C,hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hp.continuousOn
  have hv : ContDiff ℝ 1 (fun z : State d => V z - H) := by unfold V pairAt; fun_prop
  obtain ⟨_,h₁⟩ := hv.contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_closedBall (0 : State d) C) (isCompact_closedBall ..)
  obtain ⟨_,h₂⟩ := (contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_uIcc (0:ℝ) T) isCompact_uIcc
  exact h₂.absolutelyContinuousOnInterval.mul (h₁.comp_absolutelyContinuousOnInterval
    (show MapsTo p (uIcc 0 T) _ from fun t ht => mem_closedBall_zero_iff.mpr (hC t ht)) hp)

theorem damping (h : ¬ Unbounded A r) :
    ∃ B : ℕ, ∀ T ≥ 0, ∀ u p, AbsolutelyContinuousOnInterval p 0 T →
      AEFlow (damped A r) u p 0 T →
      exp T * (V (p T) - ceiling B) ≤ V (p 0) - ceiling B := by
  obtain ⟨B,hB⟩ := bounded h
  refine ⟨B,fun T ht u p hp he => ?_⟩
  let H := ceiling B
  let f := fun t => exp t * (V (p t) - H)
  have hh : (∫ s in (0:ℝ)..T, deriv f s) ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht]
    apply integral_nonpos_of_ae
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    filter_upwards [he] with s hs hmem
    have hd := V_deriv (hs (Ioc_subset_Icc_self hmem))
    have hds := (hasDerivAt_exp s).mul (hd.sub_const H)
    change deriv f s ≤ 0
    rw [show deriv f s = _ from hds.deriv]
    simp only [Function.comp_apply]
    have hb := hB (p s).1.1 (u s).2.1 (u s).2.2 (u s).1.2
    unfold H
    nlinarith [mul_nonneg (exp_pos s).le (sub_nonneg.mpr hb)]
  have eq : (∫ s in (0:ℝ)..T, deriv f s) = f T - f 0 := (V_ac hp H).integral_deriv_eq_sub
  rw [eq] at hh
  simpa [f,H] using sub_nonpos.mp hh

theorem obstruction (h : ¬ Unbounded A r) :
    ∃ x y, ∀ T ≥ 0, ¬AnyTransfer (damped A r) x T y := by
  obtain ⟨B,hB⟩ := damping h
  refine ⟨((0,0),ceiling B),((0,0),ceiling B+1),fun T ht => ?_⟩
  rintro ⟨u,p,h₀,hT,hac,he⟩
  have e := hB T ht u p hac he
  rw [h₀,hT] at e
  simp [V,pairAt] at e
  linarith [exp_pos T]

/-- Necessity in Proposition 3.4, for both conventions in Definition 1.1. -/
theorem necessary : (Global (damped A r) ∨ Prescribed (damped A r)) → Unbounded A r := by
  intro hp
  by_contra hn
  obtain ⟨x,y,he⟩ := obstruction hn
  obtain ⟨T,ht,ha⟩ := (hp.elim id Prescribed.global) x y
  have hc (w : Input d) : Continuous (damped A r w) := by
    unfold damped
    refine Continuous.prodMk (continuous_const.prodMk (continuous_pi fun i => ?_)) ?_
    · unfold planarField
      split_ifs <;> fun_prop
    unfold heightField W loss R size form
    fun_prop
  obtain ⟨_,u,p,_,_,hu⟩ := ha.trajectory hc
  exact he T ht ⟨u,p,hu⟩

/-- A barrier in the precise continuous-input form used by the fold. -/
theorem barrier (h : ¬ Unbounded A r) : Barrier (damped A r) := by
  obtain ⟨B,hB⟩ := bounded h
  let H := ceiling B
  refine ⟨{p | V p ≤ H},⟨((0,0),H),by simp [V,pairAt]⟩,
    ⟨((0,0),H+1),by simp [V,pairAt]⟩,?_⟩
  intro T ht u p _ hd hp
  let f := fun t => exp t * (V (p t) - H)
  let g := fun t => exp t *
    (forcing A r (p t).1.1 (u t).2.1 (u t).2.2 (u t).1.2 - H)
  have hc : ContinuousOn p (Icc 0 T) := fun s hs => (hd s hs).continuousWithinAt
  have ha : AntitoneOn f (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Icc ..)
    · have hv : Continuous (V (d := d)) := by unfold V pairAt; fun_prop
      exact continuous_exp.continuousOn.mul ((hv.comp_continuousOn hc).sub continuousOn_const)
    · intro t hmem
      have hh := V_deriv ((hd t (interior_subset hmem)).hasDerivAt (mem_interior_iff_mem_nhds.mp hmem))
      have h₁ := (hasDerivAt_exp t).mul (hh.sub_const H)
      convert h₁.hasDerivWithinAt using 1
      · rfl
      unfold g
      simp only [Function.comp_apply]
      ring
    · intro t _
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr (hB ..))
  have hle := ha (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  change V (p 0) ≤ H at hp
  change V (p T) ≤ H
  apply sub_nonpos.mp
  exact nonpos_of_mul_nonpos_right
    (hle.trans (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr hp))) (exp_pos T)

/-- At b = 0 the change Y = 0 to Y = 1 gives a nonzero pure height
direction for every state. The remaining spatial directions and clock
then follow by varying u, v and taking one field. -/
theorem noPatch (A : Family d ℓ) (r : Fin (d+1)) : NoPatch (aug (damped A r)) := by
  intro D _ _ _ φ a _ _ ht
  let q := φ a
  let F := fun u v Y => aug (damped A r) ((u,v),0,Y) q
  have touch (u v Y) : Touch φ a (F u v Y) := (ht ((u,v),0,Y)).self_of_nhds
  have h₀ := touch 0 0 0
  have hc : 0 < (F 0 0 0).1.2 - (F 0 0 1).1.2 := by
    have hY : 0 < loss A q.1.1.1 0 1 - loss A q.1.1.1 0 0 := by
      have hs : 0 ≤ ∑ j, form A j q.1.1.1 1 ^ 2 := by positivity
      have hz (j) : form A j q.1.1.1 0 = 0 := by simp [form]
      simp [loss,size,hz]
      linarith
    simp only [F,aug,damped,heightField]
    linarith
  let c := (F 0 0 0).1.2 - (F 0 0 1).1.2
  have vert (s : ℝ) : Touch φ a (((0,0),s),0) := by
    have hd : Touch φ a (((0,0),c),0) := by
      simpa [F,aug,damped,c,Prod.mk_sub_mk] using! (h₀.sub (touch 0 0 1))
    have hc' : c ≠ 0 := hc.ne'
    simpa [Prod.smul_mk,smul_eq_mul,div_mul_cancel₀ _ hc'] using hd.smul (s/c)
  have strip (u v) : Touch φ a (((u,planarField q.1.1.2 u v 0),0),1) := by
    simpa [F,aug,damped,Prod.mk_sub_mk] using (touch u v 0).sub (vert (F u v 0).1.2)
  have spatial (u : Point d) (z : Planar d) : Touch φ a (((u,z),0),0) := by
    let v := z - (planarField q.1.1.2 u 0 0 - planarField q.1.1.2 0 0 0)
    have ev : planarField q.1.1.2 u v 0 - planarField q.1.1.2 0 0 0 = z := by
      funext i
      simp [planarField,v]
    simpa [Prod.mk_sub_mk,ev] using (strip u v).sub (strip 0 0)
  have clock : Touch φ a (((0,0),0),1) := by
    simpa [Prod.mk_sub_mk] using! (strip 0 0).sub (spatial 0 (planarField q.1.1.2 0 0 0))
  rintro ⟨⟨⟨x,z⟩,s⟩,t⟩
  simpa [Prod.mk_add_mk,Prod.smul_mk] using! ((spatial x z).add (vert s)).add (clock.smul t)

end GC.Test
