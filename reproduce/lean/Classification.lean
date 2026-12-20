/-
The signed construction, Section 3. Standard Lean only.

At one state and control let x₀,x₁ be the displayed coordinates, m = R,
X = ‖x‖², N = ‖v‖², Y = χ², E = the sum of residual squares,
I = ⟨v,U-E_vector⟩, eta = 1/(100 L m), and F = dV/dt + V.
The abstract hypotheses in signed_barrier isolate the analytic inputs,
the interpretation of the rows, and the bound on actual integer zeros.
These statements do not assert the existence of such data or trajectories.
-/
import Algebra

namespace ReachabilityAudit
open Lean.Grind Std
open Lean.Grind.OrderedRing

section Signed
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Strictly positive forcing gives a window and absolute error bounds. -/
theorem signed_window (x₀ x₁ F E b X Y I N m : R)
    (hx : x₁^2 ≤ m^2) (hn : 0 ≤ N) (hy : 0 ≤ Y)
    (hch : Y ≤ X) (hcs : I^2 ≤ Y*N) (he : 0 ≤ E)
    (hF : 2*F = 2*(x₁^2*((x₀-6)*(7-x₀))-E-1+I-4*X*N)-b^2*Y)
    (hf : 0 < F) :
    (6 < x₀ ∧ x₀ < 7) ∧ 4*F ≤ x₁^2 ∧ 4*E < m^2 ∧ 2*b^2*Y < m^2 := by
  have hc := control_cost X N Y I hn hch hcs
  have ht := sq_nonneg (a := x₁)
  have hd := mul_nonneg (sq_nonneg (a := b)) hy
  have hu := mul_nonneg ht (sq_nonneg (a := 2*x₀-13))
  have hw : 0 < (x₀-6)*(7-x₀) := by
    by_cases h : 0 < (x₀-6)*(7-x₀)
    · exact h
    · have := mul_nonneg ht (show 0 ≤ -(x₀-6)*(7-x₀) by grind)
      grind
  have h₁ := sq_nonneg (a := x₀-6)
  have h₂ := sq_nonneg (a := 7-x₀)
  grind

/-- The high-gain input b must dominate K m². -/
theorem signed_gain (b E L m : R) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (hE : 4*E < m^2) (hres : (b-(100*L+1)*m^2)^2 ≤ E) :
    0 < b ∧ 100*L*m^2 ≤ b := by
  have h₁ := mul_nonneg (show 0 ≤ m by grind) (show 0 ≤ m-1 by grind)
  have h₂ := mul_nonneg (show 0 ≤ L-1 by grind) (sq_nonneg (a := m))
  have h₃ := from_square (2*(b-(100*L+1)*m^2)) m (by grind) (by grind)
  unfold boundedBy at h₃
  grind

/-- Scale the errors by b, using the exact relation defining eta. -/
theorem signed_scale (E b L m eta Y : R) (hm : 1 ≤ m) (hb : 0 < b)
    (ht : 0 ≤ eta) (hprod : 100*L*m*eta = 1)
    (hg : 100*L*m^2 ≤ b) (hE : 4*E < m^2) (hY : 2*b^2*Y < m^2) :
    E < b^2*eta^2 ∧ Y < 2*eta^2 := by
  have h₁ := mul_le_mul_of_nonneg_right hg ht
  have h₂ : 100*L*m^2*eta = m := by
    have := congrArg (fun t => m*t) hprod
    grind
  have h₃ : m ≤ b*eta := by grind
  have h₄ := mul_nonneg (show 0 ≤ b*eta-m by grind) (show 0 ≤ b*eta+m by grind)
  have h₅ := sq_nonneg (a := m)
  constructor
  · grind
  · apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left
      (sq_pos (show b ≠ 0 by grind))).mp
    grind

/-- Convert the bound on the rounded signed coordinate to the barrier. -/
theorem signed_height (x r B eta F : R) (ht : 4*eta ≤ 1)
    (hd : boundedBy (r-x) (4*eta)) (hr : boundedBy r (7*B))
    (hf : 4*F ≤ x^2) : 4*F ≤ (7*B+1)^2 := by
  unfold boundedBy at *
  have := mul_nonneg (show 0 ≤ 7*B+1-x by grind) (show 0 ≤ 7*B+1+x by grind)
  grind

/-- If F is positive, the candidate row values are zero. Each row is a
finite list of arbitrary length. In an entry the scaled coordinate is
Y_j / b, and z j is the candidate integer value of P_j(k). -/
theorem signed_recovery {κ : Type} (rows : κ → List (Entry R)) (z : κ → R)
    (x₀ x₁ rounded₀ rounded₁ period m L eta b E X Y I N F : R)
    (hm : 1 ≤ m) (ht : 0 ≤ eta) (hL : 1 ≤ L) (hp : 1 ≤ period^2)
    (hprod : 100*L*m*eta = 1) (hx : x₁^2 ≤ m^2)
    (hn : 0 ≤ N) (hy : 0 ≤ Y) (hch : Y ≤ X) (hcs : I^2 ≤ Y*N)
    (he : 0 ≤ E) (hres : (b-(100*L+1)*m^2)^2 ≤ E)
    (hF : 2*F = 2*(x₁^2*((x₀-6)*(7-x₀))-E-1+I-4*X*N)-b^2*Y)
    (hd₀ : (rounded₀-x₀)^2 ≤ 4*Y) (hd₁ : (rounded₁-x₁)^2 ≤ 4*Y)
    (hmult : rounded₀ ≤ 0 ∨ rounded₀ = period ∨ 12 ≤ rounded₀)
    (hmat : ∀ j, ∀ e ∈ rows j, Entry.tests e b E Y m)
    (hw : ∀ j, rowSum Entry.weight (rows j) ≤ L)
    (hr : ∀ j, b^2*(rowSum Entry.residual (rows j))^2 ≤ E)
    (hdiscrete : ∀ j, z j ≤ -1 ∨ z j = 0 ∨ 1 ≤ z j)
    (hvalue : rounded₀ = period → ∀ j, rowSum Entry.rounded (rows j) = period^2*z j)
    (hf : 0 < F) :
    (∀ j, z j = 0) ∧ 4*F ≤ x₁^2 ∧ boundedBy (rounded₁-x₁) (4*eta) ∧ 4*eta < 1 := by
  obtain ⟨hw₀, hf₁, he₁, hy₁⟩ :=
    signed_window x₀ x₁ F E b X Y I N m hx hn hy hch hcs he hF hf
  obtain ⟨hb, hg⟩ := signed_gain b E L m hm hL he₁ hres
  obtain ⟨he₂, hy₂⟩ := signed_scale E b L m eta Y hm hb ht hprod hg he₁ hy₁
  have h₁ := mul_le_mul_of_nonneg_right hm ht
  have h₂ := mul_le_mul_of_nonneg_right hL (mul_nonneg (show 0 ≤ m by grind) ht)
  have hsmall : 4*eta < 1 := by grind
  have hd := rounded_distance _ Y eta ht hy₂ hd₀
  have hp₀ := direct_period x₀ rounded₀ period eta (by grind) hd (le_of_lt hsmall) hmult
  refine ⟨?_, hf₁, rounded_distance _ Y eta ht hy₂ hd₁, hsmall⟩
  intro j
  exact rounded_row_zero (rows j) m eta L (period^2) (z j) hm ht hL hp hprod
    (fun e hj => entry_good e b E Y m eta (hmat j e hj) hb ht he₂ hy₂)
    (hw j) (normalized_bound _ b E eta hb ht he₂ (hr j)) (hdiscrete j) (hvalue hp₀ j)

/-- The barrier conclusion from the recovery implication. When there
are no solutions, the same implication gives F ≤ 0. -/
theorem signed_barrier {κ : Type} (z : κ → R) (x r eta F B : R)
    (hrecover : 0 < F →
      (∀ j, z j = 0) ∧ 4*F ≤ x^2 ∧ boundedBy (r-x) (4*eta) ∧ 4*eta < 1)
    (hbound : (∀ j, z j = 0) → boundedBy r (7*B)) :
    4*F ≤ (7*B+1)^2 ∧ (¬(∀ j, z j = 0) → F ≤ 0) := by
  by_cases hp : 0 < F
  · obtain ⟨hz, hf, hd, ht⟩ := hrecover hp
    exact ⟨signed_height x r B eta F (le_of_lt ht) hd (hbound hz) hf,
      fun h => False.elim (h hz)⟩
  · have := sq_nonneg (a := 7*B+1)
    grind

/-- Algebra of the overshoot estimate for the first four pieces.
a = exp(-c), r = exp(-(2c-γ)), s = exp(-(2c-2γ)).
The two travel contributions together are at least -2γC. -/
theorem signed_overshoot (a r s A G γ C W V₀ V₄ : R)
    (ha : a < 1) (hr : a^2 ≤ r) (hs : 0 ≤ s) (hg : 0 < G)
    (hw : -2*γ*C ≤ W)
    (hV : V₄ = a^3*V₀ + r*(1-a)*G - (1-s)*(A^2+1) + W) :
    a^3*V₀ + a^2*(1-a)*G - (A^2+1) - 2*γ*C ≤ V₄ := by
  have := mul_nonneg (show 0 ≤ r-a^2 by grind)
    (mul_nonneg (show 0 ≤ 1-a by grind) (le_of_lt hg))
  have h := mul_nonneg hs (sq_nonneg (a := A))
  grind

/-- In a half-turn the linear part is -I, and in a full turn it is I.
d = Rc. This is a scalar component of the four exact y endpoints. -/
theorem signed_turns (y d y₁ y₂ y₃ y₄ : R)
    (h₁ : y₁ = d-(y-d)) (h₂ : y₂ = 2*d-(y₁-2*d))
    (h₃ : y₃ = d-(y₂-d)) (h₄ : y₄ = -d+(y₃+d)) :
    y₁ = -y+2*d ∧ y₂ = y+2*d ∧ y₃ = -y ∧ y₄ = -y := by
  grind

end Signed
end ReachabilityAudit
