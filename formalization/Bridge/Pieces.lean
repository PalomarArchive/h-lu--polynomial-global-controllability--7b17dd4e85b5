module

public import Bridge.Damped

/-! Existence for complete constant pieces in (3.4), including reversing
the last segment. A uniform comparison for the two fast moves uses only
a compact segment in x space. -/
@[expose] public section
noncomputable section
open Real Set
namespace GC.Test
variable {d ℓ : ℕ} {T : ℝ} {A : Family d ℓ} {r : Fin (d+1)}

abbrev Fiber (d : ℕ) := Planar d × ℝ

def fiber (A : Family d ℓ) (r : Fin (d+1)) (w : Input d)
    (x : Point d) (y : Fiber d) : Fiber d :=
  (planarField y.1 w.1.1 w.1.2 w.2.1, heightField A r x y.2 w.1.2 w.2.1 w.2.2)

def linearPart (u : Point d) : Fiber d →L[ℝ] Fiber d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => (planarField y.1 u 0 0,-y.2)
      map_add' := by
        intro y z
        apply Prod.ext
        · funext i
          simp [planarField]
          split_ifs <;> ring
        · simp [add_comm]
      map_smul' := by
        intro a y
        apply Prod.ext
        · funext i
          simp [planarField]
          split_ifs <;> ring
        · simp }

theorem fiber_affine (A : Family d ℓ) (r : Fin (d+1)) (w : Input d)
    (x : Point d) (y : Fiber d) :
    fiber A r w x y = linearPart w.1.1 y + fiber A r w x 0 := by
  change _ = (planarField y.1 w.1.1 0 0,-y.2) + _
  apply Prod.ext
  · funext i
    simp [fiber,planarField]
    split_ifs <;> ring
  · simp [fiber,heightField]
    ring

theorem piece (A : Family d ℓ) (r : Fin (d+1)) (p : State d) (w : Input d) (a : ℝ)
    (ht : 0 ≤ T) :
    ∃ q, Segment (fun z => a • damped A r w z) p T q ∧
      q.1.1 = p.1.1 + T • a • w.1.1 := by
  let F := fun (x : Point d) (y : Fiber d) => a • fiber A r w x y
  have hc (y : Fiber d) : Continuous (fun x => F x y) := by
    unfold F fiber heightField W loss R size form
    fun_prop
  let L := a • linearPart w.1.1
  have hl (x : Point d) : LipschitzWith ‖L‖₊ (F x) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    simpa [F,fiber_affine A r w x y,fiber_affine A r w x z,smul_add,L] using
      L.lipschitzWith.dist_le_mul y z
  obtain ⟨b,_,γ,h₀,hT,hγ⟩ := (Plant.line (a • w.1.1) p.1.1 ht).skew F hc ‖L‖₊
    (fun _ x _ _ _ => hl x) (p.1.2,p.2)
  let e := fun z : Fiber d × Point d => ((z.2,z.1.1),z.1.2)
  refine ⟨e (γ T),⟨ht,e ∘ γ,by simp [e,h₀],rfl,?_⟩,by simp [e,hT]⟩
  intro t hm
  exact ((deriv_snd (hγ t hm)).prodMk (deriv_fst (deriv_fst (hγ t hm)))).prodMk
    (deriv_snd (deriv_fst (hγ t hm)))

theorem last_piece (A : Family d ℓ) (r : Fin (d+1)) (q : State d) (ht : 0 < T) :
    ∃ p w, p.1.1 = 0 ∧ Segment (damped A r w) p T q := by
  let w : Input d := ((T⁻¹ • q.1.1,0),0,0)
  obtain ⟨p,hp,e⟩ := piece A r q w (-1) ht.le
  exact ⟨p,w,by simp [e,w,smul_inv_smul₀ ht.ne'],by simpa using hp.reverse⟩

def evolve (t x b : ℝ) := exp (-t) * x + (1-exp (-t)) * b

theorem evolve_cont : Continuous (fun a : ℝ × ℝ × ℝ => evolve a.1 a.2.1 a.2.2) := by
  unfold evolve
  fun_prop

theorem evolve_mono (t b : ℝ) : Monotone (fun x => evolve t x b) :=
  fun _ _ h => add_le_add_left (mul_le_mul_of_nonneg_left h (exp_pos _).le) _

/-- Lower comparison on an actual classical piece. Its x coordinate is
the straight line, even when the other variables are unbounded across pieces. -/
theorem compare {w : Input d} {p q : State d} {b : ℝ}
    (h : Segment (damped A r w) p T q)
    (hf : ∀ t ∈ Icc 0 T,
      b ≤ forcing A r (p.1.1 + t • w.1.1) w.2.1 w.2.2 w.1.2) :
    evolve T (V p) b ≤ V q := by
  obtain ⟨ht,γ,rfl,rfl,hγ⟩ := h
  have hx : EqOn (fun t => (γ t).1.1) (fun t => (γ 0).1.1 + t • w.1.1) (Icc 0 T) := by
    apply Solves.unique (f := fun _ => w.1.1) contDiff_const
    · intro t hm
      have hh := deriv_fst (deriv_fst (hγ t hm))
      exact hh
    · intro t _
      simpa using (((hasDerivAt_id' t).smul_const w.1.1).const_add
        (γ 0).1.1).hasDerivWithinAt (s := Icc 0 T)
    · simp
  let f := fun t => exp t * (V (γ t) - b)
  let g := fun t => exp t * (forcing A r (γ t).1.1 w.2.1 w.2.2 w.1.2 - b)
  have ha : MonotoneOn f (Icc 0 T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc ..)
    · have hv : Continuous (V (d := d)) := by unfold V pairAt; fun_prop
      exact continuous_exp.continuousOn.mul ((hv.comp_continuousOn hγ.cont).sub continuousOn_const)
    · intro t hmem
      have hh := V_deriv ((hγ t (interior_subset hmem)).hasDerivAt (mem_interior_iff_mem_nhds.mp hmem))
      have h₁ := (hasDerivAt_exp t).mul (hh.sub_const b)
      convert h₁.hasDerivWithinAt using 1
      · rfl
      unfold g
      simp only [Function.comp_apply]
      ring
    · intro t hm
      have ht' := interior_subset hm
      exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr (by
        rw [show (γ t).1.1 = _ from hx ht']
        exact hf t ht'))
  have he := ha (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  simp only [f,exp_zero,one_mul] at he
  have hh := mul_le_mul_of_nonneg_left he (exp_pos (-T)).le
  rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul] at hh
  unfold evolve
  linarith

/-- The bound is chosen before the duration and is independent of the
initial z and h. The control u can be arbitrarily large. -/
theorem moving (A : Family d ℓ) (r : Fin (d+1)) (x y : Point d) :
    ∃ b : ℝ, ∀ T > 0, ∀ p : State d, p.1.1 = x →
    ∃ q w, Segment (damped A r w) p T q ∧ q.1.1 = y ∧ evolve T (V p) b ≤ V q := by
  let f := fun t : ℝ => forcing A r (x + t • (y-x)) 0 0 0
  have hf : Continuous f := by
    unfold f forcing W loss R form errorSq chord cost dev size
    simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero]
    fun_prop
  obtain ⟨s,_,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hf.continuousOn
  refine ⟨f s,fun T ht p hp => ?_⟩
  let w : Input d := ((T⁻¹ • (y-x),0),0,0)
  obtain ⟨q,hq,e⟩ := piece A r p w 1 ht.le
  simp only [one_smul] at hq e
  refine ⟨q,w,hq,by simp [e,w,hp,smul_inv_smul₀ ht.ne'],compare hq ?_⟩
  intro t hm
  have hl := hmin (show t/T ∈ Icc (0:ℝ) 1 from ⟨div_nonneg hm.1 ht.le,(div_le_one ht).mpr hm.2⟩)
  simpa [f,w,hp,div_eq_mul_inv,smul_smul] using hl

end GC.Test
