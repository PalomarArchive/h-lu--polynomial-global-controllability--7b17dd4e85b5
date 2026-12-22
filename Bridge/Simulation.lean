module

public import Bridge.Rotations
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! Simulation of whole words in the joint closure of space-time endpoints. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology
namespace GC
open Rotations

variable {T : ℝ}

namespace Plant
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] {m : ℕ} (P : Plant X (Planes m))

theorem all_directions (hΩ : P.Ω = omega m) (hc : P.c = center m) (y : Planes m) :
    P.Free y := by
  have turn : P.HalfTurn 1 π := by
    intro v
    simpa [hΩ] using half v
  apply total P.directions _ _ y
  · simpa [beta,hΩ,hc,minus_omega_center] using P.beta_mem turn
  · rw [← hΩ]
    exact fun _ h => P.omega_mem h

theorem set_aux (hΩ : P.Ω = omega m) (hc : P.c = center m)
    {p : State X (Planes m)} {x : X} {y : Planes m} {t a : ℝ}
    (h : P.At p t (x,y) a) (v : Planes m) (b : ℝ) : P.At p t (x,v) b := by
  simpa using P.all_directions hΩ hc (v-y) (P.reset h b) 1

/-- Step 2, last paragraph. Each old control piece is run with α = 0 and
scalar input 0. All switches are operations in a *joint closure*. -/
theorem simulate (hΩ : P.Ω = omega m) (hc : P.c = center m)
    {w : Word (Planes m)} {x z : X} (run : Run P.multi x w z)
    {p : State X (Planes m)} {y : Planes m} {t a : ℝ}
    (h : P.At p t (x,y) a) (v : Planes m) (b : ℝ) :
    P.At p (t + duration w) (z,v) b := by
  induction run generalizing t y a with
  | nil => simpa [duration] using P.set_aux hΩ hc h v b
  | @cons x r z u d w _ k _ ih =>
    have piece : Segment (P.coast 0) (x,u) d (r,u) := by
      obtain ⟨hd,γ,hx,hr,hγ⟩ := k
      refine ⟨hd,fun s => (γ s,u),by simp [hx],by simp [hr],?_⟩
      intro s hs
      simpa [coast] using (hγ s hs).prodMk (hasDerivWithinAt_const s (Icc 0 d) u)
    simpa [duration,add_assoc] using ih (P.advance (P.set_aux hΩ hc h u 0) piece)

/-- (A.8) preserves the old transfer in joint closure, for *arbitrary*
initial and terminal values of all added coordinates. -/
theorem lift_reach (hΩ : P.Ω = omega m) (hc : P.c = center m)
    (p q : State X (Planes m)) (h : Reach P.multi p.1.1 T q.1.1) :
    (q,T) ∈ Joint P.folded p := by
  obtain ⟨w,rfl,hr⟩ := h
  have init : P.At p 0 p.1 p.2 := subset_closure (s := forward P.folded p) (Reach.refl _ _)
  simpa [At] using P.simulate hΩ hc hr init q.1.2 q.2

theorem joint_density (hΩ : P.Ω = omega m) (hc : P.c = center m)
    (h : Prescribed P.multi) (p q : State X (Planes m)) (T : ℝ) (ht : 0 < T) :
    (q,T) ∈ Joint P.folded p :=
  P.lift_reach hΩ hc p q (h _ _ _ ht)

end Plant
end GC
