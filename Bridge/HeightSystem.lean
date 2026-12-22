module

public import Bridge.HeightDeriv
public import Bridge.Conjugacy

/-! The system (A.6) on its product of real coordinate spaces. The
auxiliary equations are independent of the two height coordinates.
This lets us compose the two triangular changes after adjoining both
blocks, without changing any of their equations. -/
@[expose] public section
noncomputable section
namespace GC.Test.Height
variable {d ℓ : ℕ}

abbrev Ext (d : ℕ) := State d × Input d
abbrev Space (d ℓ : ℕ) := (Ext d × Rho ℓ) × Zeta d
abbrev Control (d ℓ : ℕ) := (Input d × Rho ℓ) × Zeta d

variable (A : Family d ℓ) (r : Fin (d+1))

def first (_ : Input d) (z : Ext d) : Rho ℓ := left A r z.1.1.1 z.2
def second (v : Input d × Rho ℓ) (z : Ext d × Rho ℓ) : Zeta d :=
  cubic A r z.1.1.1.1 z.1.2 z.2 v.1 v.2

def aux := Adjoin.field (Adjoin.field (Integrator.extend (damped A r)) (first A r)) (second A r)

def system (v : Control d ℓ) (z : Space d ℓ) : Space d ℓ :=
  let x := z.1.1.1.1.1
  let w := z.1.1.2
  (((((w.1.1,planarField z.1.1.1.1.2 w.1.1 w.1.2 w.2.1),
    newHeight A r x z.1.1.1.2 w z.2 v.1.1 v.2),v.1.1),
    left A r x w + v.1.2), cubic A r x w z.1.2 v.1.1 v.1.2 + v.2)

def offset (z : Space d ℓ) :=
  let x := z.1.1.1.1.1
  let w := z.1.1.2
  rhoDot z.1.2 (right A x w.2.2) + zetaDot z.2 (x,w.1.1)

def put (z : Space d ℓ) (h : ℝ) : Space d ℓ :=
  ((((z.1.1.1.1,h),z.1.1.2),z.1.2),z.2)

/-- Map h₂ to H. The inverse is defined on all states. -/
def shear : Space d ℓ ≃ Space d ℓ where
  toFun z := put z (z.1.1.1.2 + offset A z)
  invFun z := put z (z.1.1.1.2 - offset A z)
  left_inv z := by simp [put,offset]
  right_inv z := by simp [put,offset]

theorem offset_smooth : ContDiff ℝ 2 (offset A) := by
  unfold offset rhoDot right zetaDot dot size form
  fun_prop

theorem shear_smooth : ContDiff ℝ 2 (shear A) := by
  change ContDiff ℝ 2 (fun z : Space d ℓ => put z (z.1.1.1.2 + offset A z))
  unfold put
  have h := offset_smooth A
  fun_prop

theorem inverse_smooth : ContDiff ℝ 2 (shear A).symm := by
  change ContDiff ℝ 2 (fun z : Space d ℓ => put z (z.1.1.1.2 - offset A z))
  unfold put
  have h := offset_smooth A
  fun_prop

theorem first_cont (u : Input d) : Continuous (first A r u) := by
  unfold first left size form
  fun_prop

theorem second_cont (v : Input d × Rho ℓ) : Continuous (second A r v) := by
  unfold second cubic row
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    split_ifs <;> fun_prop
  · fun_prop

theorem aux_transfer : Transfer (Unbounded A r) (aux A r) := by
  obtain ⟨ht,hp,hb⟩ := extended A r
  have h : Transfer (Unbounded A r) (Integrator.extend (damped A r)) := ⟨ht,hp,hb⟩
  have a (x : Ext d) : ∃ L : Input d →ₗ[ℝ] Ext d, ∀ u,
      Integrator.extend (damped A r) u x = Integrator.extend (damped A r) 0 x + L u :=
    ⟨LinearMap.inr ℝ _ _, fun u => by simp [Integrator.extend,Prod.mk_add_mk]⟩
  have k := h.adjoin a _ (first_cont A r)
  refine k.adjoin ?_ _ (second_cont A r)
  intro z
  refine ⟨(LinearMap.inr ℝ (State d) (Input d)).prodMap (LinearMap.id : Rho ℓ →ₗ[ℝ] Rho ℓ),?_⟩
  intro u
  simp [Adjoin.field,Integrator.extend,first,Prod.mk_add_mk]

theorem along {z : ℝ → Space d ℓ} {t : ℝ} {v : Control d ℓ}
    (hz : HasDerivAt z (system A r v (z t)) t) :
    HasDerivAt (shear A ∘ z) (aux A r v (shear A (z t))) t := by
  have hx := fst (fst (fst (fst (fst hz))))
  have hw := snd (fst (fst hz))
  have hr := rho_deriv (snd (fst hz)) (right_deriv A hx (snd (snd hw)))
  have hs := zeta_deriv (snd hz) (hx.prodMk (fst (fst hw)))
  have hh := (snd (fst (fst (fst hz)))).add (hr.add hs)
  have hc := ((((fst (fst (fst (fst hz)))).prodMk hh).prodMk hw).prodMk
    (snd (fst hz))).prodMk (snd hz)
  convert hc using 1
  · rfl
  · have he := identity A r (z t).1.1.1.1.1 (z t).1.1.1.2 (z t).1.1.2
      (z t).1.2 (z t).2 v.1.1 v.1.2 v.2
    simp only [← add_assoc] at he
    simp only [aux,Adjoin.field,Integrator.extend,damped,system,shear,Equiv.coe_fn_mk,put,
      offset,first,second,← add_assoc,he]

theorem conjugate (v : Control d ℓ) (z : Space d ℓ) :
    fderiv ℝ (shear A) z (system A r v z) = aux A r v (shear A z) := by
  let γ : ℝ → Space d ℓ := fun s => z + s • system A r v z
  have e : γ 0 = z := by simp [γ]
  have h : HasDerivAt γ (system A r v z) 0 := by
    simpa [γ] using! ((hasDerivAt_id' (0:ℝ)).smul_const (system A r v z)).const_add z
  have d := ((shear_smooth A).differentiable (by decide) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 h
  have k := along A r (z := γ) (v := v) (t := 0) (by rwa [e])
  simpa only [e] using d.unique k

theorem transfer : Transfer (Unbounded A r) (system A r) :=
  (aux_transfer A r).change (shear A) (shear_smooth A) (inverse_smooth A)
    (Equiv.refl _) continuous_id (conjugate A r)

end GC.Test.Height
