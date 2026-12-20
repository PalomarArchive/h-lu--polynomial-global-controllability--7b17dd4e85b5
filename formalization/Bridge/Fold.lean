module

public import Bridge.Flow
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! (A.6) to (A.8). The projection C is absorbed into the affine input
coefficient B. For the multi-input field every y is an input. For the folded
field y and α are states and the sole input is a real number. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace GC

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

abbrev State (X Y : Type*) := (X × Y) × ℝ

structure Plant (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  g : X → X
  smooth : ContDiff ℝ 1 g
  b : Y →L[ℝ] X
  L : X →L[ℝ] Y →L[ℝ] X
  Ω : Y →L[ℝ] Y
  c : Y

namespace Plant
variable (P : Plant X Y)

def B (x : X) : Y →L[ℝ] X := P.b + P.L x
def multi (y : Y) (x : X) := P.g x + P.B x y

def coast (a : ℝ) (s : X × Y) : X × Y :=
  (P.multi (s.2 - a • P.c) s.1, a • P.Ω (s.2 - a • P.c))

def folded (u : ℝ) (s : State X Y) : State X Y :=
  (P.coast s.2 s.1, u)

def beta := -P.Ω P.c

theorem smooth_folded (u : ℝ) : ContDiff ℝ 1 (P.folded u) := by
  have hg := P.smooth
  unfold folded coast multi B
  fun_prop

/-- Membership includes the physical clock and the entire initial and terminal state. -/
def At (p : State X Y) (t : ℝ) (s : X × Y) (a : ℝ) :=
  ((s,a),t) ∈ Joint P.folded p

/-- Utility for zero-time effects. The limiting field exists at parameter zero.
Only strictly positive parameter values need realize physical transfers. -/
theorem line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v p : E) {T : ℝ} (hT : 0 ≤ T) : Segment (fun _ => v) p T (p + T • v) := by
  refine ⟨hT,fun t => p + t • v,by simp,rfl,?_⟩
  intro t _
  simpa using (((hasDerivAt_id' t).smul_const v).const_add p).hasDerivWithinAt
    (s := Icc 0 T)

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {p : State X Y} {a t T : ℝ} {s z : X × Y}

/-- Step 1, first paragraph. The ramp has duration ε and amplitude (a'−a)/ε. -/
theorem reset (h : P.At p t s a) (a' : ℝ) : P.At p t s a' := by
  let H : ℝ → State X Y → State X Y :=
    fun ε q => (ε • P.coast q.2 q.1,a'-a)
  have hH : ContDiff ℝ 1 (Function.uncurry H) := by
    have hg := P.smooth
    unfold Function.uncurry H coast multi B
    fun_prop
  have h0 : Segment (H 0) (s,a) 1 (s,a') := by
    have he : H 0 = fun _ => (0,a'-a) := by funext q; simp [H]
    rw [he]
    simpa [Prod.mk_add_mk] using line ((0 : X × Y),a'-a) (s,a) zero_le_one
  obtain ⟨w,hw,hseg⟩ := Segment.perturb hH h0 (z := fun _ => (s,a)) tendsto_const_nhds
  have hc : Tendsto (fun ε : ℝ => t+ε) (𝓝[>] 0) (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t) |>.add
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (tendsto_id (α := ℝ) (x := 𝓝 0))))
  apply isClosed_closure.mem_of_tendsto (hw.prodMk_nhds hc)
  filter_upwards [hseg, self_mem_nhdsWithin] with ε hε he
  change 0 < ε at he
  have hs : H ε = fun q => ε • P.folded ((a'-a)/ε) q := by
    funext q
    simp [H,folded,Prod.smul_mk,smul_eq_mul]
    field_simp
  rw [hs] at hε
  have hreal := Segment.unscale he hε
  rw [one_mul] at hreal
  exact Joint.append h (P.smooth_folded _) hreal

theorem advance (h : P.At p t s a) (k : Segment (P.coast a) s T z) :
    P.At p (t+T) z a := by
  obtain ⟨hT,x,hp,hq,hx⟩ := k
  exact Joint.append h (P.smooth_folded 0)
    ⟨hT,fun u => (x u,a),by simp [hp],by simp [hq],
      fun u hu => (hx u hu).prodMk (hasDerivWithinAt_const u _ a)⟩

def Free (d : Y) : Prop :=
  ∀ ⦃p t x y a⦄, P.At p t (x,y) a → ∀ r : ℝ, P.At p t (x,y + r • d) a

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem Free_zero : P.Free 0 := by
  intro p t x y a h r
  simpa using h

/-- Translate before the physical flow and subtract the same offset afterwards.
Both operations take place inside the joint closure for *fixed* ε. -/
theorem shifted (h : P.At p t s a) (b : ℝ) (d : Y) (hd : P.Free d) (r : ℝ)
    (k : Segment (fun q : X × Y => P.coast b (q + (0,r • d))) s T z) :
    P.At p (t+T) z a := by
  have hs : P.At p t (s + (0,r • d)) b := by
    obtain ⟨x,y⟩ := s
    simpa [Prod.mk_add_mk] using hd (P.reset h b) r
  have hz : Segment (P.coast b) (s + (0,r • d)) T (z + (0,r • d)) := by
    obtain ⟨hT,x,hp,hq,hx⟩ := k
    exact ⟨hT,fun u => x u + (0,r • d),by simp [hp],by simp [hq],
      fun u hu => (hx u hu).add_const _⟩
  have ha := P.reset (P.advance hs hz) a
  simpa [Prod.mk_add_mk,add_assoc] using hd ha (-r)

/-- Passage to a limiting field by joint continuous dependence. No uniform
global existence hypothesis is imposed on the perturbed quadratic fields. -/
theorem fast (h : P.At p t s a) (d : Y) (hd : P.Free d) (offset : ℝ → ℝ)
    (clock : ℝ → ℝ) (hc : Tendsto clock (𝓝[>] 0) (𝓝 0))
    (hp : ∀ ε > 0, 0 < clock ε) (H : ℝ → X × Y → X × Y)
    (hH : ContDiff ℝ 1 (Function.uncurry H))
    (he : ∀ ε > 0, ∀ q, H ε q = clock ε • P.coast ε⁻¹ (q + (0,offset ε • d)))
    (k : Segment (H 0) s T z) : P.At p t z a := by
  obtain ⟨w,hw,hseg⟩ := Segment.perturb hH k (z := fun _ => s) tendsto_const_nhds
  have hl : Tendsto (fun ε => t + T * clock ε) (𝓝[>] 0) (𝓝 t) := by
    simpa using (hc.const_mul T).const_add t
  apply isClosed_closure.mem_of_tendsto ((hw.prodMk_nhds (tendsto_const_nhds (x := a))).prodMk_nhds hl)
  filter_upwards [hseg,self_mem_nhdsWithin] with ε hε hpos
  change 0 < ε at hpos
  rw [funext (he ε hpos)] at hε
  exact P.shifted h ε⁻¹ d hd (offset ε) (Segment.unscale (hp _ hpos) hε)


/-- Positive translations in the distinguished direction, Step 1. -/
theorem positive (h : P.At p t s a) (hT : 0 ≤ T) :
    P.At p t (s.1,s.2 + T • P.beta) a := by
  let H : ℝ → X × Y → X × Y := fun ε q =>
    (ε • (ε • (P.g q.1 + P.B q.1 q.2)) - ε • P.B q.1 P.c,
     ε • P.Ω q.2 - P.Ω P.c)
  have hl : Tendsto (fun ε : ℝ => ε * ε) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using hi.mul hi
  apply P.fast (T := T) h 0 P.Free_zero (fun _ => 0) _ hl (fun ε he => mul_pos he he) H
  · have hg := P.smooth
    unfold H Function.uncurry B
    fun_prop
  · intro ε he q
    obtain ⟨x,y⟩ := q
    simp [H,coast,multi,Prod.smul_mk,Prod.mk_add_mk,map_sub,
      map_smul, mul_smul,smul_sub,smul_add,smul_inv_smul₀ he.ne']
    abel
  · have h0 : H 0 = fun _ => ((0 : X),P.beta) := by funext q; simp [H,beta]
    rw [h0]
    obtain ⟨x,y⟩ := s
    simpa [Prod.smul_mk,Prod.mk_add_mk] using line ((0 : X),P.beta) (x,y) hT

/-- The ε³ flow conjugated by a translation of size ε⁻² (Step 2). -/
theorem omega_positive {d : Y} (hd : P.Free d) (h : P.At p t s a) (hT : 0 ≤ T) :
    P.At p t (s.1,s.2 + T • P.Ω d) a := by
  let H : ℝ → X × Y → X × Y := fun ε q =>
    (ε • (ε • (ε • (P.g q.1 + P.B q.1 q.2))) + ε • P.B q.1 d -
      ε • (ε • P.B q.1 P.c),
     ε • (ε • P.Ω q.2) + P.Ω d - ε • P.Ω P.c)
  have hl : Tendsto (fun ε : ℝ => ε * (ε * ε)) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using hi.mul (hi.mul hi)
  apply P.fast (T := T) h d hd (fun ε => ε⁻¹ * ε⁻¹) _ hl
    (fun ε he => mul_pos he (mul_pos he he)) H
  · have hg := P.smooth
    unfold H Function.uncurry B
    fun_prop
  · intro ε he q
    obtain ⟨x,y⟩ := q
    simp [H,coast,multi,Prod.smul_mk,Prod.mk_add_mk,map_sub,map_add,
      map_smul, mul_smul,smul_sub,smul_add,smul_inv_smul₀ he.ne',add_assoc]
    abel
  · have h0 : H 0 = fun _ => ((0 : X),P.Ω d) := by funext q; simp [H]
    rw [h0]
    obtain ⟨x,y⟩ := s
    simpa [Prod.smul_mk,Prod.mk_add_mk] using line ((0 : X),P.Ω d) (x,y) hT

/-- Available directions form an Ω-invariant real vector subspace. -/
def directions : Submodule ℝ Y where
  carrier := {d | P.Free d}
  zero_mem' := P.Free_zero
  add_mem' := by
    intro d e hd he p t x y a h r
    simpa [smul_add,add_assoc] using he (hd h r) r
  smul_mem' := by
    intro b d hd p t x y a h r
    simpa [mul_smul] using hd h (r*b)

theorem omega_mem {d : Y} (hd : d ∈ P.directions) : P.Ω d ∈ P.directions := by
  intro p t x y a h r
  rcases le_total 0 r with hr|hr
  · exact P.omega_positive hd h hr
  · simpa using P.omega_positive (P.directions.neg_mem hd) h (neg_nonneg.mpr hr)

end Plant
end GC
