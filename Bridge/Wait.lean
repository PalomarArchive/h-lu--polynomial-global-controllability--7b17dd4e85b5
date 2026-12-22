module

public import Bridge.Pieces

/-! Wait at an integer solution and reset the planar coordinates and the
height simultaneously at x = 0. All controls in each piece are constant. -/
@[expose] public section
noncomputable section
open Real Set Finset
namespace GC.Test
variable {d ℓ : ℕ} {T : ℝ} {A : Family d ℓ} {r : Fin (d+1)}

theorem gain_eq {k : Fin (d+1) → ℤ} (hk : solution A k) (r : Fin (d+1))
    (b : ℝ) (hb : b = (K A + 1) * R (period ∘ k)^2) :
    forcing A r (period ∘ k) b (b • (period ∘ k)) 0 =
      (k r : ℝ)^2 * ((2*π)^2 * W (2*π)) - 1 := by
  let x := period ∘ k
  have hj (j) : form A j x (b • x) = 0 := by
    have e : form A j x (b • x) =
        (↑(∑ i, ∑ l, A j i l * (k i * k l)) : ℝ) * (b * (2*π)^2) := by
      unfold form
      push_cast
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun l _ => ?_
      simp only [x,Function.comp_apply,period,Pi.smul_apply,smul_eq_mul]
      ring
    rw [e,hk.2]
    simp
  have hl : loss A x b (b • x) = 0 := by
    unfold loss
    simp [hj,size,show b - (K A + 1) * R x ^ 2 = 0 from sub_eq_zero.mpr hb]
  have hc : errorSq x = 0 := by
    apply sum_eq_zero
    intro i _
    have hcos : cos (x i) = 1 := cos_int_mul_two_pi (k i)
    unfold chord
    nlinarith [sin_sq_add_cos_sq (x i)]
  have hv : cost x 0 = 0 := by simp [cost]
  have hx : x 0 = 2*π := by simp [x,period,hk.1]
  change forcing A r x b (b • x) 0 = _
  unfold forcing
  rw [hl,hc,hv,hx]
  simp only [x,Function.comp_apply,period]
  ring

theorem gain (h : Unbounded A r) (M : ℝ) :
    ∃ x b, M < forcing A r x b (b • x) 0 := by
  let c := (2*π)^2 * W (2*π)
  have hc : 0 < c := by
    unfold c W
    exact mul_pos (by positivity) (mul_pos (by linarith [pi_gt_three]) (by linarith [pi_lt_d2]))
  obtain ⟨B,hB⟩ := exists_nat_gt ((M+1)/c)
  obtain ⟨k,hk,hr⟩ := h B
  refine ⟨period ∘ k,(K A + 1) * R (period ∘ k)^2,?_⟩
  rw [gain_eq hk r _ rfl]
  have hh : (B:ℝ) < |(k r:ℝ)| := by exact_mod_cast hr
  have ho : (1:ℝ) ≤ |(k r:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |k r| by omega)
  have hsq : (B:ℝ) < (k r:ℝ)^2 := by nlinarith [sq_abs (k r:ℝ)]
  change M < (k r:ℝ)^2 * c - 1
  linarith [(div_lt_iff₀ hc).mp (hB.trans hsq)]

theorem wait_piece (A : Family d ℓ) (r : Fin (d+1)) (p : State d)
    (b : ℝ) (ht : 0 < T) :
    ∃ q w, Segment (damped A r w) p T q ∧ q.1.1 = p.1.1 ∧
      evolve T (V p) (forcing A r p.1.1 b (b • p.1.1) 0) ≤ V q := by
  let w : Input d := ((0,0),b,b • p.1.1)
  obtain ⟨q,hq,e⟩ := piece A r p w 1 ht.le
  simp only [one_smul] at hq
  exact ⟨q,w,hq,by simp [e,w],compare hq (by simp [w])⟩

def floorRate (A : Family d ℓ) := -(K A + 1)^2 - 1

theorem reset_rate (A : Family d ℓ) (r : Fin (d+1)) (h : ℝ) (v : Planar d) (a : ℝ) :
    heightField A r 0 h v 0 (Pi.single 0 a) =
      -h + (floorRate A - a^2 - ∑ i : Fin (d+1), v (i,true)) := by
  have he : size (Pi.single (0 : Fin (d+1)) a) = a^2 := by
    simp [size,Pi.single_apply,ite_pow]
  have h₀ : size (0 : Point d) = 0 := by simp [size]
  have hf (j) : form A j 0 (Pi.single 0 a) = 0 := by simp [form]
  simp only [heightField,floorRate,loss,R_sq,h₀,hf,Pi.zero_apply,zero_mul,sub_zero,he]
  simp
  ring

section Relaxation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def relax (x y : E) (t : ℝ) := exp (-t) • x + (1-exp (-t)) • y

@[simp] theorem relax_start (x y : E) : relax x y 0 = x := by simp [relax]

theorem relax_deriv (x y : E) (t : ℝ) :
    HasDerivAt (relax x y) (-relax x y t + y) t := by
  have h := (hasDerivAt_id' t).fun_neg.exp
  convert (h.smul_const x).fun_add ((h.const_sub (1:ℝ)).smul_const y) using 1
  · rfl
  unfold relax
  module

theorem coeff_pos (ht : 0 < T) : 0 < 1 - exp (-T) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))

theorem relax_end (x z : E) (ht : 0 < T) :
    relax x ((1-exp (-T))⁻¹ • (z-exp (-T) • x)) T = z := by
  rw [relax,smul_inv_smul₀ (coeff_pos ht).ne',add_sub_cancel]

end Relaxation

def firstSum (z : Planar d) : ℝ := ∑ i : Fin (d+1), z (i,true)

theorem V_zero (z : Planar d) (h : ℝ) : V ((0,z),h) = h + firstSum z := by
  simp [V,pairAt,firstSum]

theorem reset_path (A : Family d ℓ) (r : Fin (d+1)) (z v : Planar d) (h a : ℝ) (ht : 0 < T) :
    Segment (damped A r ((0,v),0,Pi.single 0 a)) ((0,z),h) T
      ((0,relax z v T),relax h (floorRate A - a^2 - firstSum v) T) := by
  let f := floorRate A - a^2 - firstSum v
  refine ⟨ht.le,fun t => ((0,relax z v t),relax h f t),by simp,rfl,?_⟩
  intro t _
  have hz (y : Planar d) : planarField y 0 v 0 = -y + v := by
    funext i
    simp [planarField]
  simp only [damped,hz,reset_rate]
  exact ((hasDerivWithinAt_const t _ _).prodMk (relax_deriv z v t).hasDerivWithinAt).prodMk
    (relax_deriv h f t).hasDerivWithinAt

theorem reset_piece (A : Family d ℓ) (r : Fin (d+1)) {p q : State d}
    (hp : p.1.1 = 0) (hq : q.1.1 = 0) (ht : 0 < T)
    (hv : V q ≤ evolve T (V p) (floorRate A)) :
    ∃ w, Segment (damped A r w) p T q := by
  obtain ⟨⟨x,z⟩,h⟩ := p
  obtain ⟨⟨y,Z⟩,H⟩ := q
  change x = 0 at hp
  change y = 0 at hq
  subst x y
  let v := (1-exp (-T))⁻¹ • (Z-exp (-T) • z)
  have ez : relax z v T = Z := relax_end z Z ht
  have es : firstSum Z = exp (-T) * firstSum z + (1-exp (-T)) * firstSum v := by
    conv_lhs => rw [← ez]
    simp [firstSum,relax,sum_add_distrib,mul_sum]
  rw [V_zero,V_zero] at hv
  let a := √((evolve T (h + firstSum z) (floorRate A) - (H + firstSum Z)) / (1-exp (-T)))
  have ha : a^2 * (1-exp (-T)) = evolve T (h + firstSum z) (floorRate A) - (H + firstSum Z) := by
    unfold a
    rw [sq_sqrt (div_nonneg (sub_nonneg.mpr hv) (coeff_pos ht).le),div_mul_cancel₀ _ (coeff_pos ht).ne']
  have eh : relax h (floorRate A - a^2 - firstSum v) T = H := by
    unfold evolve at ha
    simp only [relax,smul_eq_mul]
    linarith
  have hs := reset_path A r z v h a ht
  rw [ez,eh] at hs
  exact ⟨_,hs⟩

end GC.Test
