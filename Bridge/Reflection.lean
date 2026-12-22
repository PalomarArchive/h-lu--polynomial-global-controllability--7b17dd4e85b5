module

public import Bridge.Skew
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Reflection in (A.10). Work at finite ε > 0 with exact second
coordinates, allowing intermediate y of order ε⁻¹. Only the last row
is split in two, so each rotation is a half turn. -/

@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology
namespace GC.Plant

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (P : Plant X Y)
    {x z : X} {u v y : Y} {T k ε t a : ℝ} {p : State X Y}

def HalfTurn (k T : ℝ) := ∀ y, Segment (fun v => k • P.Ω v) y T (-y)

theorem twice (h : P.HalfTurn 1 π) : P.HalfTurn 2 (π/2) := by
  intro y
  have h' : Segment (fun v => (2:ℝ)⁻¹ • (2:ℝ) • P.Ω v) y π (-y) := by
    simpa using h y
  simpa [div_eq_mul_inv] using Segment.unscale (f := fun v => (2:ℝ) • P.Ω v)
    (by norm_num : (0:ℝ) < 2⁻¹) h'

theorem negative (h : P.HalfTurn 1 π) : P.HalfTurn (-1) π := by
  intro y
  simpa using (h (-y)).reverse

/-- Reverse the limiting X path exactly. The coefficient B is evaluated at
the evolving state, so treating its values as commuting matrices is unnecessary. -/
theorem retrace (h : Segment (P.spin 1 0) (x,u) T (z,v)) :
    Segment (P.spin (-1) 0) (z,-v) T (x,-u) := by
  obtain ⟨ht,w,hz,hx,hw⟩ := h.reverse
  refine ⟨ht,fun s => ((w s).1,-(w s).2),by simp [hz],by simp [hx],?_⟩
  intro s hs
  simpa [spin] using (deriv_fst (hw s hs)).prodMk (deriv_snd (hw s hs)).neg

/-- Return from (X,w_R) to the original variables and physical duration. -/
theorem physical (he : 0 < ε) (h : Segment (P.spin k ε) (x,u) T (z,v)) :
    Segment (P.coast (ε⁻¹*k)) (x,ε⁻¹ • (u + k • P.c)) (T*ε)
      (z,ε⁻¹ • (v + k • P.c)) := by
  obtain ⟨ht,w,hx,hz,hw⟩ := h
  refine Segment.unscale he ⟨ht,fun s => ((w s).1,ε⁻¹ • ((w s).2 + k • P.c)),
    by simp [hx],by simp [hz],?_⟩
  intro s hs
  have d := (deriv_fst (hw s hs)).prodMk
    (((deriv_snd (hw s hs)).add_const (k • P.c)).const_smul ε⁻¹)
  simpa [spin,coast,multi,Prod.smul_mk,smul_add,mul_smul,map_smul,
    smul_inv_smul₀ he.ne',smul_comm k ε⁻¹] using d

/-- At a row boundary the true y is exactly y₀ + R d. This keeps the
O(1) term when the leading terms cancel. -/
def Boundary (p : State X Y) (t a : ℝ) (x : X) (y₀ d : Y) :=
  ∃ (b : ℝ → X) (τ : ℝ → ℝ), Tendsto b (𝓝[>] 0) (𝓝 x) ∧
    Tendsto τ (𝓝[>] 0) (𝓝 t) ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), P.At p (τ ε) (b ε,y₀ + ε⁻¹ • d) a

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

omit [FiniteDimensional ℝ X] in
private theorem y_end (hturn : P.HalfTurn k T)
    (h : Segment (P.spin k ε) (x,u) T (z,v)) : v = -u := by
  obtain ⟨ht,w,hx,hz,hw⟩ := h
  exact Segment.unique (f := fun v => k • P.Ω v) (by fun_prop)
    ⟨ht,fun s => (w s).2,congrArg Prod.snd hx,congrArg Prod.snd hz,
      fun s hs => deriv_snd (hw _ hs)⟩ (hturn u)

theorem row {d d' : Y} (h : P.Boundary p t a x y d) (hturn : P.HalfTurn k T)
    (hin : d = u + k • P.c) (hout : d' = -u + k • P.c)
    (hlim : Segment (P.spin k 0) (x,u) T (z,-u)) :
    P.Boundary p t a z (-y) d' := by
  obtain ⟨b,τ,hb,hτ,h⟩ := h
  have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hstart : Tendsto (fun ε => (b ε,ε • y + u)) (𝓝[>] 0) (𝓝 (x,u)) := by
    refine hb.prodMk_nhds ?_
    simpa using (hi.smul (tendsto_const_nhds (x := y))).add_const u
  have hH : ContDiff ℝ 1 (Function.uncurry (P.spin k)) := by
    have hg := P.smooth
    unfold Function.uncurry spin B
    fun_prop
  obtain ⟨w,hw,hseg⟩ := Segment.perturb hH hlim hstart
  refine ⟨fun ε => (w ε).1,fun ε => τ ε + T*ε, hw.fst_nhds,?_,?_⟩
  · simpa using hτ.add (hi.const_mul T)
  filter_upwards [h,hseg,self_mem_nhdsWithin] with ε ha hs he
  change 0 < ε at he
  have heq : (w ε).2 = -(ε • y + u) := P.y_end hturn hs
  have hp := P.physical (k := k) (z := (w ε).1) (v := (w ε).2) he hs
  rw [heq] at hp
  have hin' : ε⁻¹ • (ε • y + u + k • P.c) = y + ε⁻¹ • d := by
    rw [hin,add_assoc,smul_add,inv_smul_smul₀ he.ne']
  have hout' : ε⁻¹ • (-(ε • y + u) + k • P.c) = -y + ε⁻¹ • d' := by
    rw [hout,neg_add,add_assoc,smul_add,smul_neg,inv_smul_smul₀ he.ne']
  rw [hin',hout'] at hp
  exact P.reset (P.advance (P.reset ha _) hp) a

/-- All four rows of (A.10), with both halves of the last row made explicit. -/
theorem reflection (hturn : P.HalfTurn 1 π) (h : P.At p t (x,y) a) :
    P.At p t (x,-y) a := by
  have h0 : P.Boundary p t a x y 0 :=
    ⟨fun _ => x,fun _ => t,tendsto_const_nhds,tendsto_const_nhds,
      Eventually.of_forall fun _ => by simpa using h⟩
  have half (v : Y) : Segment P.Ω v π (-v) := by simpa using hturn v
  obtain ⟨x₁,h₁⟩ := P.spin_exists (half (-P.c)) x
  obtain ⟨x₃,h₃⟩ := P.spin_exists (half P.c) x₁
  have h₂ : Segment (P.spin 2 0) (x₁,0) (π/2) (x₁, -(0:Y)) := by
    refine ⟨by positivity,fun _ => (x₁,0),rfl,by simp,?_⟩
    intro s _
    simpa [spin] using! hasDerivWithinAt_const s (Icc 0 (π/2)) (x₁,(0:Y))
  have r₁ := P.row (d' := (2:ℝ) • P.c) h0 hturn (by module) (by module) h₁
  have r₂ := P.row (d' := (2:ℝ) • P.c) r₁ (P.twice hturn) (by module) (by module) h₂
  have r₃ := P.row (d' := 0) r₂ hturn (by module) (by module) h₃
  have h₄ : Segment (P.spin (-1) 0) (x₃,P.c) π (x₁,-P.c) := by
    simpa using P.retrace h₃
  have h₅ : Segment (P.spin (-1) 0) (x₁,-P.c) π (x,- -P.c) := by
    simpa using P.retrace h₁
  have r₄ := P.row (d' := (-2:ℝ) • P.c) r₃ (P.negative hturn) (by module) (by module) h₄
  have r₅ := P.row (d' := 0) r₄ (P.negative hturn) (by module) (by module) h₅
  obtain ⟨b,τ,hb,hτ,hbτ⟩ := r₅
  apply isClosed_closure.mem_of_tendsto
    (((hb.prodMk_nhds (tendsto_const_nhds (x := -y))).prodMk_nhds
      (tendsto_const_nhds (x := a))).prodMk_nhds hτ)
  filter_upwards [hbτ] with ε he using by simpa [At,Joint] using he

theorem beta_mem (hturn : P.HalfTurn 1 π) : P.beta ∈ P.directions := by
  intro p t x y a h r
  rcases le_total 0 r with hr|hr
  · exact P.positive h hr
  · simpa [add_comm] using P.reflection hturn (P.positive (P.reflection hturn h) (neg_nonneg.mpr hr))

end GC.Plant
