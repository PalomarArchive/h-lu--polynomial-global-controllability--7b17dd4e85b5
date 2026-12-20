module

public import Bridge.Wait

/-! Proposition 3.4. Use the exact exponential comparison on the moving
pieces. The lower bound for the fourth height is continuous at γ = 0
after the integer solution has been fixed. Only γ > 0 is realized. -/
@[expose] public section
noncomputable section
open Real Filter Set
open scoped Topology
namespace GC.Test
variable {d ℓ : ℕ} {T : ℝ} {A : Family d ℓ} {r : Fin (d+1)}

theorem overshoot (h : Unbounded A r) {c : ℝ} (hc : 0 < c) (v goal : ℝ) :
    ∃ x b, goal < evolve (2*c) (evolve c v (forcing A r x b (b • x) 0)) (floorRate A) := by
  let base := evolve (2*c) (evolve c v 0) (floorRate A)
  let coeff := exp (-(2*c)) * (1-exp (-c))
  have hp : 0 < coeff := mul_pos (exp_pos _) (coeff_pos hc)
  obtain ⟨x,b,hg⟩ := gain h ((goal - base) / coeff)
  refine ⟨x,b,?_⟩
  have he := (div_lt_iff₀ hp).mp hg
  unfold base evolve coeff at he
  unfold evolve
  linarith

/-- Exact lower comparison in place of the coarser bound (3.11). The
two moving segments may have different uniform lower bounds. -/
theorem choose_duration {c v G target H : ℝ} (hc : 0 < c)
    (h : target < evolve (2*c) (evolve c v G) H) (a b : ℝ) :
    ∃ γ : ℝ, 0 < γ ∧ γ < c ∧
      target < evolve (2*c-2*γ) (evolve γ (evolve c (evolve γ v a) G) b) H := by
  let f := fun s => evolve (2*c-2*s) (evolve s (evolve c (evolve s v a) G) b) H
  have hf : Continuous f := by unfold f evolve; fun_prop
  have h₀ : target < f 0 := by simpa [f,evolve] using h
  have hv : ∀ᶠ t in 𝓝[>] (0:ℝ), target < f t :=
    (hf.continuousWithinAt (x := 0) (s := Ioi 0)).eventually (lt_mem_nhds h₀)
  have h₁ : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have h₂ : ∀ᶠ t in 𝓝[>] (0:ℝ), t < c := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hc)
  obtain ⟨γ,hγ,hpos,hu⟩ := (hv.and (h₁.and h₂)).exists
  exact ⟨γ,hpos,hu,hγ⟩

theorem five (h : Unbounded A r) (p q : State d) (ht : 0 < T) :
    ∃ w : Word (Input d), w.length = 5 ∧ duration w = T ∧ Run (damped A r) p w q := by
  let c := T/4
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨p₄,w₅,e₄,h₅⟩ := last_piece A r q hc
  obtain ⟨x,b,hbig⟩ := overshoot h hc (V p) (V p₄)
  obtain ⟨a₁,m₁⟩ := moving A r p.1.1 x
  obtain ⟨a₃,m₃⟩ := moving A r x 0
  obtain ⟨γ,hγ,hu,hg⟩ := choose_duration hc hbig a₁ a₃
  let s := 2*c-2*γ
  have hs : 0 < s := by unfold s; linarith
  obtain ⟨p₁,w₁,h₁,e₁,v₁⟩ := m₁ γ hγ p rfl
  obtain ⟨p₂,w₂,h₂,e₂,v₂⟩ := wait_piece A r p₁ b hc
  rw [e₁] at e₂ v₂
  obtain ⟨p₃,w₃,h₃,e₃,v₃⟩ := m₃ γ hγ p₂ e₂
  have hv : V p₄ ≤ evolve s (V p₃) (floorRate A) := by
    have k₂ := (evolve_mono c _ v₁).trans v₂
    have k₃ := (evolve_mono γ _ k₂).trans v₃
    exact hg.le.trans (evolve_mono s _ k₃)
  obtain ⟨w₄,h₄⟩ := reset_piece A r e₃ e₄ hs hv
  refine ⟨[(w₁,γ),(w₂,c),(w₃,γ),(w₄,s),(w₅,c)],rfl,?_,
    .cons hγ h₁ (.cons hc h₂ (.cons hγ h₃ (.cons hs h₄ (.cons hc h₅ (.nil _)))))⟩
  simp only [duration,s,c]
  ring

theorem prescribed (h : Unbounded A r) : Prescribed (damped A r) := by
  intro p q T ht
  obtain ⟨w,_,he,hr⟩ := five h p q ht
  exact ⟨w,he,hr⟩

/-- The same integer projection characterizes both time conventions. -/
theorem proposition_3_4 (A : Family d ℓ) (r : Fin (d+1)) :
    (Global (damped A r) ↔ Unbounded A r) ∧
    (Prescribed (damped A r) ↔ Unbounded A r) :=
  ⟨⟨fun h => necessary (.inl h),fun h => (prescribed h).global⟩,
   ⟨fun h => necessary (.inr h),prescribed⟩⟩

end GC.Test
