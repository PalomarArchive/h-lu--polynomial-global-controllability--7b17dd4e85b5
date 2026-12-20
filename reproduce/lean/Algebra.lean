/-
Selected identities and bounds in proof/main.tex and proof/short-zh.tex,
including the matrix rounding estimate for lists of unrestricted length.
Only Lean's standard library is used. These lemmas do not formalize ODE
existence, controllability, computability, or the DPRM theorem.
-/
import Std

namespace ReachabilityAudit
open Lean.Grind Std
open Lean.Grind.OrderedRing

section Identity
variable {R : Type} [CommRing R]

/-- A certificate for M*T ≤ b² when M ≥ 1 and 2*x ≤ M. -/
theorem gain_identity (x M b : R) :
    2*(b^2-M*(x-(b-M)^2)) =
    (2*b-M)^2 + 2*(M-1)*(M-b)^2 + M*(M-2*x) := by
  grind

/-- A rotating vector (r,t) paired with the planar state (x,y).
c is damping (zero or one) and B is the forcing in the first direction. -/
theorem rotating_pair (x y r t u v w c B : R) :
    (-c*x-u*y+B+v)*r + x*(-u*t) + (-c*y+u*x+w)*t + y*(u*r)
       + c*(x*r+y*t) = B*r + v*r + w*t := by
  grind

/-- Convert each pairing with e₀ to the deficit in the squared chord. -/
theorem chord_identity (r t : R) (h : r^2+t^2 = 1) :
    2*(r-1) = -((r-1)^2 + t^2) := by
  grind

/-- Lower-degree contributions of the period and sign residuals. -/
theorem residual_split (S D y t : R) :
    -(S+D)^2-(y-t^2)^2 =
    -S^2-t^4-2*S*D-D^2-y^2+2*y*t^2 := by
  grind

/-- The degree-lowering coordinate change H=h+yQ. The symbols f and D
denote all untouched forcing terms and the derivative of Q. -/
theorem substitution (h y P Q v D f : R) :
    (-h+f-((y+v)*Q+y*D)) + (P+v)*Q+y*D =
    -(h+y*Q)+f+P*Q := by
  grind

/-- Odd half-turns followed by one full turn. The centred starting
values in the last three intervals are also recorded. -/
theorem four_turns (y c m y₁ y₂ y₃ y₄ : R)
    (h₁ : y₁ = -y+2*m*c) (h₂ : y₂ = -y₁+4*m*c)
    (h₃ : y₃ = -y₂+2*m*c) (h₄ : y₄ = y₃) :
    y₄ = -y ∧ y₁-2*m*c = -y ∧ y₂-m*c = y+m*c ∧ y₃+m*c = -y+m*c := by
  grind

/-- The index pairing p=2^e(2N+1)-1 is affine in N for fixed e.
A quadratic after substitution of this affine expression. -/
theorem affine_pair (a b c m N : R) :
    a*(m*(2*N+1)-1)^2+b*(m*(2*N+1)-1)+c =
    4*a*m^2*N^2 + (4*a*m*(m-1)+2*b*m)*N +
    a*(m-1)^2+b*(m-1)+c := by
  grind

end Identity

section Bounds
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem gain_bound (x b M T : R)
    (hm : 1 ≤ M) (hx : 2*x ≤ M) (he : T = x - (b-M)^2) :
    M*T ≤ b^2 := by
  have h₀ : 0 ≤ M := by grind
  have h₁ : 0 ≤ M-2*x := by grind
  have h₂ := mul_nonneg h₀ h₁
  have h₃ := mul_nonneg (show 0 ≤ M-1 by grind) (sq_nonneg (a := M-b))
  have h₄ := sq_nonneg (a := 2*b-M)
  have h₅ := gain_identity x M b
  rw [he]
  grind

theorem gain_pos (x b M T : R)
    (hm : 1 ≤ M) (hx : 2*x ≤ M) (he : T = x - (b-M)^2)
    (ht : 0 < T) : 0 < b ∧ T ≤ x := by
  have h₀ := sq_nonneg (a := b-M)
  have h₁ := sq_nonneg (a := b)
  have h₂ := mul_nonneg (show 0 ≤ M by grind) (show 0 ≤ M-1 by grind)
  by_cases hb : 0 < b
  · grind
  · have h₃ := mul_nonneg (show 0 ≤ M by grind) (show 0 ≤ -b by grind)
    grind

/-- X = ‖x‖², N = ‖v‖², Y = ‖U-E‖², I = ⟨v,U-E⟩.
The hypotheses are the chord upper bound and Cauchy-Schwarz. -/
theorem control_cost (X N Y I : R) (hn : 0 ≤ N) (hch : Y ≤ X) (hcs : I^2 ≤ Y*N) :
    16*(I - 4*X*N) ≤ 1 := by
  have h₁ := mul_le_mul_of_nonneg_right hch hn
  have h₂ := sq_nonneg (a := 8*I-1)
  grind

/-- For the classification proof F is dV/dt+V. If F is positive,
b is positive and the residuals and angle errors lie within the stated bounds. -/
theorem small_errors (F eps x T E b Y X N I M c : R)
    (he : 0 < eps) (hm : 1 ≤ M) (hx : 2*x ≤ M) (ht : T = x-(b-M)^2)
    (hn : 0 ≤ N) (hy : 0 ≤ Y) (hch : Y ≤ X) (hcs : I^2 ≤ Y*N)
    (herr : 0 ≤ E) (hs : M*c = eps)
    (hF : 2*F = 2*(eps*T-E-1+I-4*X*N)-b^2*Y) (hu : 0 < F) :
    0 < b ∧ E < b^2*c ∧ Y < 2*c ∧ F ≤ eps*x := by
  have hl := control_cost X N Y I hn hch hcs
  have h₁ := mul_nonneg (sq_nonneg (a := b)) hy
  have h₂ : 0 < T := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left he).mp
    grind
  obtain ⟨hb, htx⟩ := gain_pos x b M T hm hx ht h₂
  have h₃ := mul_le_mul_of_nonneg_left htx (le_of_lt he)
  have h₄ := gain_bound x b M T hm hx ht
  have h₅ : eps*T ≤ b^2*c := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (show 0 < M by grind)).mp
    have h₆ := mul_le_mul_of_nonneg_left h₄ (le_of_lt he)
    have h₇ : M*(b^2*c) = b^2*eps := by rw [← hs]; grind
    grind
  have h₆ : Y < 2*c := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left (sq_pos (show b ≠ 0 by grind))).mp
    grind
  grind

/-- Nonnegativity survives rounding. Here u is a normalized square,
x is the original state and z is the rounded lattice coordinate. -/
theorem signed_coordinate (x y z u eta : R)
    (hu : 0 ≤ u) (hx : y-eta ≤ x) (hy : u-eta ≤ y)
    (hz : x-6*eta ≤ z) (he : 8*eta < 1)
    (hd : z ≤ -1 ∨ 0 ≤ z) : 0 ≤ z := by
  grind

/-- Rounding the period, with t = λ₀² / b. -/
theorem slack_window (x t : R) (hn : 0 ≤ t) (h : -1 < (x-6)*(7-x)-t) :
    5 < x ∧ x < 8 := by
  constructor
  · by_cases hl : 5 < x
    · exact hl
    · have := sq_nonneg (a := 5-x)
      grind
  · by_cases hr : x < 8
    · exact hr
    · have := sq_nonneg (a := x-8)
      grind

/-- Any integer residual has absolute value at least one if nonzero. -/
theorem integer_residual (z scale : R) (hs : 1 ≤ scale)
    (hz : z ≤ -1 ∨ z = 0 ∨ 1 ≤ z)
    (hlo : -1 < scale*z) (hhi : scale*z < 1) : z = 0 := by
  have hpos : 0 ≤ scale := by grind
  cases hz with
  | inl h =>
    have := mul_le_mul_of_nonneg_left h hpos
    grind
  | inr h =>
    cases h with
    | inl zero => exact zero
    | inr positive =>
      have := mul_le_mul_of_nonneg_left positive hpos
      grind

/-- A two-sided bound, written without a separate absolute-value type class. -/
def boundedBy (x b : R) := -b ≤ x ∧ x ≤ b

theorem product_bound (x y a b : R) (hx : boundedBy x a) (hy : boundedBy y b) :
    boundedBy (x*y) (a*b) := by
  unfold boundedBy at *
  have h₀ : 0 ≤ a := by grind
  have h₁ : 0 ≤ b := by grind
  have h₂ := mul_le_mul_of_nonneg_right hx.1 h₁
  have h₃ := mul_le_mul_of_nonneg_right hx.2 h₁
  by_cases hs : 0 ≤ x
  · have h₄ := mul_le_mul_of_nonneg_left hy.1 hs
    have h₅ := mul_le_mul_of_nonneg_left hy.2 hs
    grind
  · have h₄ := mul_le_mul_of_nonneg_left hy.1 (show 0 ≤ -x by grind)
    have h₅ := mul_le_mul_of_nonneg_left hy.2 (show 0 ≤ -x by grind)
    grind

/-- One matrix entry in the comparison Q(x̂) - R/b.
The old product is x_i*(Y_j/b), the rounded product is x̂_i*x̂_j. -/
structure Entry (R : Type) where
  coeff : R
  weight : R
  xi : R
  xj : R
  yjScaled : R
  roundedI : R
  roundedJ : R

def Entry.good (u : Entry R) (m eta : R) : Prop :=
  boundedBy u.coeff u.weight ∧ boundedBy u.xi m ∧ boundedBy u.xj m ∧
  boundedBy (u.roundedI-u.xi) (6*eta) ∧ boundedBy (u.roundedJ-u.xj) (6*eta) ∧
  boundedBy (u.xj-u.yjScaled) eta

def Entry.residual (u : Entry R) := u.coeff * (u.xi*u.yjScaled)
def Entry.rounded (u : Entry R) := u.coeff * (u.roundedI*u.roundedJ)

theorem entry_bound (e : Entry R) (m eta : R)
    (hs : 6*eta ≤ m) (he : e.good m eta) :
    boundedBy (e.rounded-e.residual) (e.weight*(19*m*eta)) := by
  obtain ⟨ha, hxi, hxj, hd, ht, hy⟩ := he
  have h₁ : boundedBy e.roundedJ (2*m) := by
    unfold boundedBy at *
    grind
  have h₂ : boundedBy (e.roundedJ - e.yjScaled) (7*eta) := by
    unfold boundedBy at *
    grind
  have h₃ := product_bound _ _ _ _ hd h₁
  have h₄ := product_bound _ _ _ _ hxi h₂
  have h₅ : boundedBy (e.roundedI*e.roundedJ - e.xi*e.yjScaled) (19*m*eta) := by
    unfold boundedBy at *
    grind
  have h₆ := product_bound _ _ _ _ ha h₅
  unfold Entry.residual Entry.rounded
  unfold boundedBy at *
  grind

def rowSum (f : Entry R → R) : List (Entry R) → R
  | [] => 0
  | a :: t => f a + rowSum f t

theorem row_bound (row : List (Entry R)) (m eta : R)
    (hs : 6*eta ≤ m) (h : ∀ e ∈ row, Entry.good e m eta) :
    boundedBy (rowSum Entry.rounded row - rowSum Entry.residual row)
              (rowSum Entry.weight row * (19*m*eta)) := by
  induction row with
  | nil =>
    unfold boundedBy
    simp only [rowSum]
    grind
  | cons a tail ih =>
    have h₁ := entry_bound a m eta hs (h a (by simp))
    have h₂ := ih (fun e hm => h e (by simp [hm]))
    simp only [rowSum]
    unfold boundedBy at *
    grind

/-- Here m = √M, scale = τ², z = P_j(k) and 100*L*m*η = 1.
No bound on the number of entries is used. -/
theorem rounded_row_zero (row : List (Entry R)) (m eta L scale z : R)
    (hm : 1 ≤ m) (ht : 0 ≤ eta) (hL : 1 ≤ L) (hscale : 1 ≤ scale)
    (hprod : 100*L*m*eta = 1)
    (hgood : ∀ e ∈ row, Entry.good e m eta)
    (hw : rowSum Entry.weight row ≤ L)
    (hr : boundedBy (rowSum Entry.residual row) eta)
    (hz : z ≤ -1 ∨ z = 0 ∨ 1 ≤ z) (hid : rowSum Entry.rounded row = scale*z) :
    z = 0 := by
  have hp : 0 ≤ m := by grind
  have h₁ := mul_le_mul_of_nonneg_right hm ht
  have h₂ := mul_le_mul_of_nonneg_right hL (mul_nonneg hp ht)
  have hh : 6*eta ≤ m := by grind
  have h₃ := row_bound row m eta hh hgood
  have h₄ : 0 ≤ 19*m*eta := mul_nonneg (mul_nonneg (by grind) hp) ht
  have h₅ := mul_le_mul_of_nonneg_right hw h₄
  unfold boundedBy at *
  apply integer_residual z scale hscale hz
  · grind
  · grind

/-- In a box the displacement T includes the polynomial change of
height as well as the inner product with the rotating unit vectors. -/
theorem separated_boxes (L T X V : R)
    (hL : 1 ≤ L) (hb : 1-L ≤ T) (ht : T ≤ L-1)
    (hv : V = L*(X-2) + T) :
    (X ≤ 1 → V ≤ -1) ∧ (7 ≤ X → 5 ≤ V) := by
  have nn : 0 ≤ L := by grind
  constructor
  · intro hx
    have := mul_le_mul_of_nonneg_left hx nn
    grind
  · intro hx
    have := mul_le_mul_of_nonneg_left hx nn
    grind

/-- The fourth interval steers any component of z and the height V.
Here d = exp(-r) and w = λ₀⁴, with w ≥ 0. -/
theorem reset_interval (z₃ z₄ d V₀ V₄ : R)
    (hd : d < 1) (hg : V₄ < V₀) :
    ∃ v w : R, 0 < w ∧ d*z₃ + (1-d)*v = z₄ ∧ V₀ - (1-d)*w = V₄ := by
  let v := (z₄-d*z₃)/(1-d)
  let w := (V₀-V₄)/(1-d)
  have hv : v*(1-d) = z₄-d*z₃ := Field.div_mul_cancel (by grind)
  have hw : w*(1-d) = V₀-V₄ := Field.div_mul_cancel (by grind)
  refine ⟨v,w,?_,by grind,by grind⟩
  apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left (show 0 < 1-d by grind)).mp
  grind

end Bounds

/-- Only the initial segment length is projected, irrespective of the number
of witnesses for each segment. -/
theorem segment_equivalence (halts : Nat → Prop) (hasWitness : Nat → Prop)
    (h : ∀ n, hasWitness n ↔ ∀ j, j ≤ n → halts j) :
    (∀ j, halts j) ↔ (∀ b : Nat, ∃ n, b < n ∧ hasWitness n) := by
  constructor
  · intro hall b
    exact ⟨b+1, by omega, (h (b+1)).mpr (fun j _ => hall j)⟩
  · intro unbounded j
    obtain ⟨n, hj, hw⟩ := unbounded j
    exact (h n).mp hw j (Nat.le_of_lt hj)

/- The two-page argument (proof/short-zh.tex). All sums below have
arbitrary finite length. A real analysis input, such as the chord
estimate, is made explicit in the hypotheses where needed. -/
section Direct

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- The direct proof. E = ∑ Q_j(x)², Y is the full squared chord.
If the rate exceeds -1/4 then 5 < x₀ < 8, E < 9/16 and M Y < 2. -/
theorem direct_window (x M X N I E Y dV : R)
    (hm : 1 ≤ M) (he : 0 ≤ E) (hn : 0 ≤ N) (hy : 0 ≤ Y)
    (hchord : Y ≤ X) (hcs : I^2 ≤ Y*N)
    (hv : 2*dV = 2*((x-6)*(7-x)-E+I-4*X*N)-M*Y)
    (hup : -1 < 4*dV) :
    5 < x ∧ x < 8 ∧ 16*E < 9 ∧ M*Y < 2 := by
  have hc := control_cost X N Y I hn hchord hcs
  have h₁ := mul_nonneg (show 0 ≤ M by grind) hy
  have h₂ := sq_nonneg (a := 2*x-13)
  have h₃ := slack_window x 0 (by grind) (by grind)
  grind

/-- For an angular error d, the bound d² ≤ 4‖U-E‖² is a
consequence of the chord estimate. Here η = 1/√M. -/
theorem direct_distance (d Y M eta : R)
    (hm : 1 ≤ M) (he : 0 ≤ eta) (hscale : M*eta^2 = 1)
    (hy : M*Y < 2) (hd : d^2 ≤ 4*Y) :
    boundedBy d (4*eta) := by
  have hp : 0 < M := by grind
  have h₁ := mul_le_mul_of_nonneg_left hd (le_of_lt hp)
  have h₂ : d^2 < 16*eta^2 := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left hp).mp
    grind
  unfold boundedBy
  constructor
  · by_cases ht : d < -(4*eta)
    · have := mul_pos (show 0 < -d-4*eta by grind) (show 0 < 4*eta-d by grind)
      grind
    · grind
  · by_cases ht : 4*eta < d
    · have := mul_pos (show 0 < d-4*eta by grind) (show 0 < d+4*eta by grind)
      grind
    · grind

/-- For x₀ the nearest multiple of the period is the period itself.
A nonpositive multiple is ≤ 0, a double or higher multiple ≥ 12. -/
theorem direct_period (x rounded period eta : R)
    (hw : 5 < x ∧ x < 8) (hb : boundedBy (rounded-x) (4*eta))
    (he : 4*eta ≤ 1)
    (hc : rounded ≤ 0 ∨ rounded = period ∨ 12 ≤ rounded) :
    rounded = period := by
  unfold boundedBy at *
  grind

/-- In this version the residual uses x_i*x_j itself. We reuse
row_bound, which also permits the small error in Y/b of the long proof. -/
def Entry.direct (u : Entry R) (m Y : R) : Prop :=
  boundedBy u.coeff u.weight ∧ boundedBy u.xi m ∧ boundedBy u.xj m ∧
  u.yjScaled = u.xj ∧
  (u.roundedI-u.xi)^2 ≤ 4*Y ∧ (u.roundedJ-u.xj)^2 ≤ 4*Y

/-- z = P_j(k), scale = τ². hr bounds Q_j(x)² by the total
residual E. hid specifies the homogeneous evaluation at the lattice point. -/
theorem direct_row_zero (row : List (Entry R)) (m eta L M Y E scale z : R)
    (hm : 1 ≤ m) (ht : 0 ≤ eta) (hL : 1 ≤ L) (hscale : 1 ≤ scale)
    (hprod : 100*L*m*eta = 1)
    (hM : 1 ≤ M) (hme : M*eta^2 = 1)
    (hy : M*Y < 2) (he : 16*E < 9)
    (hgood : ∀ e ∈ row, Entry.direct e m Y)
    (hw : rowSum Entry.weight row ≤ L)
    (hr : (rowSum Entry.residual row)^2 ≤ E)
    (hz : z ≤ -1 ∨ z = 0 ∨ 1 ≤ z) (hid : rowSum Entry.rounded row = scale*z) :
    z = 0 := by
  have hp : 0 ≤ m := by grind
  have h₁ := mul_le_mul_of_nonneg_right hm ht
  have h₂ := mul_le_mul_of_nonneg_right hL (mul_nonneg hp ht)
  have hh : 6*eta ≤ m := by grind
  have hg : ∀ e ∈ row, e.good m eta := by
    intro e h
    obtain ⟨hc, hi, hj, hs, hd, hd'⟩ := hgood e h
    have ht₁ := direct_distance _ Y M eta hM ht hme hy hd
    have ht₂ := direct_distance _ Y M eta hM ht hme hy hd'
    unfold Entry.good
    unfold boundedBy at *
    grind
  have h₃ := row_bound row m eta hh hg
  have h₄ : 0 ≤ 19*m*eta := mul_nonneg (mul_nonneg (by grind) hp) ht
  have h₅ := mul_le_mul_of_nonneg_right hw h₄
  have h₆ := sq_nonneg (a := 4*rowSum Entry.residual row - 3)
  have h₇ := sq_nonneg (a := 4*rowSum Entry.residual row + 3)
  unfold boundedBy at *
  apply integer_residual z scale hscale hz
  · grind
  · grind

/-- Combined obstruction for the two-page proof, at any differentiability
point. The data represent the rounded candidate k. The hypotheses hgap
and hmat record the chord and matrix bounds, hvalue records homogeneity
when x₀ rounds to τ, hdiscrete records integrality of P_j(k). If the
candidate fails at least one equation, dV/dt cannot exceed -1/4. -/
theorem direct_descent {ι : Type} (rows : ι → List (Entry R))
    (z : ι → R) (x rounded period M X m eta L N I E Y dV : R)
    (hm : 1 ≤ m) (ht : 0 ≤ eta) (hL : 1 ≤ L) (hp : 1 ≤ period^2)
    (hprod : 100*L*m*eta = 1) (hM : 1 ≤ M) (hme : M*eta^2 = 1)
    (he : 0 ≤ E) (hn : 0 ≤ N) (hY : 0 ≤ Y)
    (hchord : Y ≤ X) (hcs : I^2 ≤ Y*N)
    (hv : 2*dV = 2*((x-6)*(7-x)-E+I-4*X*N)-M*Y)
    (hgap : (rounded-x)^2 ≤ 4*Y)
    (hmult : rounded ≤ 0 ∨ rounded = period ∨ 12 ≤ rounded)
    (hmat : ∀ j, ∀ e ∈ rows j, Entry.direct e m Y)
    (hw : ∀ j, rowSum Entry.weight (rows j) ≤ L)
    (hr : ∀ j, (rowSum Entry.residual (rows j))^2 ≤ E)
    (hdiscrete : ∀ j, z j ≤ -1 ∨ z j = 0 ∨ 1 ≤ z j)
    (hvalue : rounded = period → ∀ j, rowSum Entry.rounded (rows j) = period^2*z j)
    (hfail : ∃ j, z j ≠ 0) : 4*dV ≤ -1 := by
  by_cases hup : -1 < 4*dV
  · obtain ⟨hx, hx', he', hy⟩ := direct_window x M X N I E Y dV hM he hn hY hchord hcs hv hup
    have h₁ := mul_le_mul_of_nonneg_right hm ht
    have h₂ := mul_le_mul_of_nonneg_right hL (mul_nonneg (show 0 ≤ m by grind) ht)
    have h₃ := direct_distance _ _ M eta hM ht hme hy hgap
    have h₄ := direct_period x rounded period eta ⟨hx,hx'⟩ h₃ (by grind) hmult
    obtain ⟨j, hj⟩ := hfail
    exact False.elim (hj (direct_row_zero (rows j) m eta L M Y
        E (period^2) (z j) hm ht hL hp hprod hM hme hy he'
        (hmat j) (hw j) (hr j) (hdiscrete j) (hvalue h₄ j)))
  · grind

/-- An explicit solution for the two positive times in
h₀ + I + T W(τ) - 42 r = h₁. -/
theorem direct_hit (h₀ h₁ I W : R) (hp : 0 < W) :
    ∃ T r : R, 0 < T ∧ 0 < r ∧ h₀ + I + T*W - 42*r = h₁ := by
  let z := h₁ - h₀ - I
  let T := (1+z^2+z)/W
  let r := (1+z^2)/42
  have ht : T*W = 1+z^2+z := Field.div_mul_cancel (by grind)
  have hr : r*42 = 1+z^2 := Field.div_mul_cancel (by grind)
  have h₁' := sq_nonneg (a := z)
  have h₂' := sq_nonneg (a := 2*z+1)
  refine ⟨T, r, ?_, ?_, ?_⟩
  · apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left hp).mp
    grind
  · apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left (show (0:R) < 42 by grind)).mp
    grind
  · unfold z at ht hr
    grind

end Direct

section Classification

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Convert a bound on a squared residual to a two-sided estimate. -/
theorem from_square (e t : R) (hn : 0 ≤ t) (h : e^2 ≤ t^2) :
    boundedBy e t := by
  unfold boundedBy
  constructor
  · by_cases hb : e < -t
    · have := mul_pos (show 0 < -e-t by grind) (show 0 < t-e by grind)
      grind
    · grind
  · by_cases hb : t < e
    · have := mul_pos (show 0 < e-t by grind) (show 0 < e+t by grind)
      grind
    · grind

/-- Here e denotes one scalar residual divided by b. -/
theorem normalized_bound (e b E eta : R)
    (h : 0 < b) (he : 0 ≤ eta) (hE : E < b^2*eta^2)
    (hr : b^2*e^2 ≤ E) : boundedBy e eta := by
  apply from_square e eta he
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (sq_pos (show b ≠ 0 by grind))).mp
  grind

theorem rounded_distance (d Y eta : R)
    (he : 0 ≤ eta) (hY : Y < 2*eta^2)
    (hd : d^2 ≤ 4*Y) : boundedBy d (4*eta) := by
  have := sq_nonneg (a := eta)
  exact from_square d (4*eta) (by grind) (by grind)

/-- The scaled zeroth slack is p = λ₀² / b, y = Y₀ / b. -/
theorem period_test (x y p m eta : R) (hp : 0 ≤ p) (hx : boundedBy x m)
    (hm : 1 ≤ m) (he : 0 ≤ eta) (hk : 100*m*eta ≤ 1)
    (hy : boundedBy (y-x) eta)
    (hr : boundedBy ((x-6)*(7-y)-p) eta) :
    5 < x ∧ x < 8 := by
  have h₀ := mul_le_mul_of_nonneg_right hm he
  have h₁ : boundedBy (x-6) (m+6) := by unfold boundedBy at *; grind
  have h₂ := product_bound _ _ _ _ h₁ hy
  apply slack_window x p hp
  unfold boundedBy at *
  grind

/-- A coordinate and its nearest lattice point. ws is the signed,
normalized certificate λ²/b, nonnegative when b>0. -/
structure Angle (R : Type) where
  x : R
  y : R
  ws : R
  rounded : R

def Angle.residuals (a : Angle R) (b E Y : R) : Prop :=
  (a.rounded-a.x)^2 ≤ 4*Y ∧
  b^2*(a.y-a.x)^2 ≤ E ∧ b^2*(a.y-a.ws)^2 ≤ E ∧
  (0 < b → 0 ≤ a.ws) ∧ (a.rounded ≤ -1 ∨ 0 ≤ a.rounded)

theorem rounded_sign (a : Angle R) (b E Y eta : R)
    (ha : a.residuals b E Y)
    (hb : 0 < b) (he : 0 ≤ eta) (hsmall : 8*eta < 1)
    (hE : E < b^2*eta^2) (hY : Y < 2*eta^2) :
    0 ≤ a.rounded ∧ a.x < a.rounded + 1 := by
  obtain ⟨hc, hy, hw, hp, hd⟩ := ha
  have h₁ := normalized_bound _ b E eta hb he hE hy
  have h₂ := normalized_bound _ b E eta hb he hE hw
  have h₃ := rounded_distance _ Y eta he hY hc
  unfold boundedBy at *
  exact ⟨signed_coordinate a.x a.y a.rounded a.ws eta (hp hb)
    (by grind) (by grind) (by grind) hsmall hd, by grind⟩

def Entry.tests (e : Entry R) (b E Y m : R) : Prop :=
  boundedBy e.coeff e.weight ∧ boundedBy e.xi m ∧ boundedBy e.xj m ∧
  (e.roundedI-e.xi)^2 ≤ 4*Y ∧ (e.roundedJ-e.xj)^2 ≤ 4*Y ∧
  b^2*(e.xj-e.yjScaled)^2 ≤ E

theorem entry_good (e : Entry R) (b E Y m eta : R)
    (ht : e.tests b E Y m) (hb : 0 < b) (he : 0 ≤ eta)
    (hE : E < b^2*eta^2) (hY : Y < 2*eta^2) : e.good m eta := by
  obtain ⟨hc, hi, hj, hd, hd', h⟩ := ht
  have h₁ := rounded_distance _ Y eta he hY hd
  have h₂ := rounded_distance _ Y eta he hY hd'
  have h₃ := normalized_bound _ b E eta hb he hE h
  unfold Entry.good
  unfold boundedBy at *
  grind

/-- Algebraic implication of the barrier in the classification proof.

F = dV/dt + V, m = √M, Y = ‖U-E‖². The functions coord and z encode the
candidate rounded tuple and z_j = P_j(k). The hypotheses specify the input
bounds on the summands of the residuals, the chord estimates, integrality,
homogeneous evaluation and the assumed upper bound B on the first
coordinate of all nonnegative solutions. hvalue is conditional on rounding
the zeroth coordinate to τ. hbound is conditional on both signs and roots.
The proof derives these conditions when F > 0. -/
theorem projection_barrier {ι κ : Type} (coord : ι → Angle R) (first : ι)
    (rows : κ → List (Entry R)) (z : κ → R)
    (x₀ y₀ p₀ rounded₀ period M m L eta b E X Y I N eps T F B : R)
    (hm : 1 ≤ m) (ht : 0 ≤ eta) (hL : 1 ≤ L) (hp : 1 ≤ period^2)
    (hprod : 100*L*m*eta = 1) (hM : 1 ≤ M) (hscale : M*eta^2 = eps)
    (he : 0 < eps) (hx : 2*(coord first).x ≤ M)
    (hT : T = (coord first).x-(b-M)^2)
    (hn : 0 ≤ N) (hY : 0 ≤ Y) (hch : Y ≤ X) (hcs : I^2 ≤ Y*N)
    (herr : 0 ≤ E) (hF : 2*F = 2*(eps*T-E-1+I-4*X*N)-b^2*Y)
    (hx₀ : boundedBy x₀ m) (hp₀ : 0 < b → 0 ≤ p₀)
    (hy₀ : b^2*(y₀-x₀)^2 ≤ E) (hr₀ : b^2*((x₀-6)*(7-y₀)-p₀)^2 ≤ E)
    (hgap : (rounded₀-x₀)^2 ≤ 4*Y)
    (hmult : rounded₀ ≤ 0 ∨ rounded₀ = period ∨ 12 ≤ rounded₀)
    (ha : ∀ i, (coord i).residuals b E Y)
    (hmat : ∀ j, ∀ e ∈ rows j, Entry.tests e b E Y m)
    (hw : ∀ j, rowSum Entry.weight (rows j) ≤ L)
    (hr : ∀ j, b^2*(rowSum Entry.residual (rows j))^2 ≤ E)
    (hdiscrete : ∀ j, z j ≤ -1 ∨ z j = 0 ∨ 1 ≤ z j)
    (hvalue : rounded₀ = period → ∀ j, rowSum Entry.rounded (rows j) = period^2*z j)
    (hB : 0 ≤ B)
    (hbound : (∀ i, 0 ≤ (coord i).rounded) → (∀ j, z j = 0) →
               (coord first).rounded ≤ 7*B) :
    F ≤ eps*(7*B+1) := by
  have h₀ := mul_nonneg (le_of_lt he) hB
  by_cases hf : 0 < F
  · obtain ⟨hb, hE, hY', hup⟩ := small_errors F eps (coord first).x T E b Y X N I M
      (eta^2) he hM hx hT hn hY hch hcs herr hscale hF hf
    have h₁ := mul_le_mul_of_nonneg_right hm ht
    have h₂ := mul_le_mul_of_nonneg_right hL (mul_nonneg (show 0 ≤ m by grind) ht)
    have hsmall : 8*eta < 1 := by grind
    have h₃ := normalized_bound _ b E eta hb ht hE hy₀
    have h₄ := normalized_bound _ b E eta hb ht hE hr₀
    have hw₀ := period_test x₀ y₀ p₀ m eta (hp₀ hb) hx₀ hm ht (by grind) h₃ h₄
    have h₅ := rounded_distance _ Y eta ht hY' hgap
    have h₆ := direct_period x₀ rounded₀ period eta hw₀ h₅ (by grind) hmult
    have hs := fun i => rounded_sign (coord i) b E Y eta (ha i) hb ht hsmall hE hY'
    have hz : ∀ j, z j = 0 := by
      intro j
      exact rounded_row_zero (rows j) m eta L (period^2) (z j) hm ht hL hp hprod
        (fun e hj => entry_good e b E Y m eta (hmat j e hj) hb ht hE hY') (hw j)
        (normalized_bound _ b E eta hb ht hE (hr j)) (hdiscrete j) (hvalue h₆ j)
    have h₇ := hbound (fun i => (hs i).1) hz
    have h₈ := (hs first).2
    have h₉ := mul_lt_mul_of_pos_right (show (coord first).x < 7*B+1 by grind) he
    grind
  · grind

/-- At c=T/4, a=exp(-c), the coefficient of k₁ in the limiting
height is strictly positive, even for very small positive c. -/
theorem limit_slope (a eps period : R) (ha : 0 < a) (hb : a < 1)
    (he : 0 < eps) (ht : 0 < period) :
    0 < a^2*(1-a)*(eps*period) :=
  mul_pos (mul_pos (sq_pos (by grind)) (by grind)) (mul_pos he ht)

end Classification

end ReachabilityAudit
