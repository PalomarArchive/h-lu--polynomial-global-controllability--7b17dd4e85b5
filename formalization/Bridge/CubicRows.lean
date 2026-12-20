module

public import Bridge.HeightRows

/-! Degree and control affinity of the two groups in the second
adjoined block. Every dependence on ν or μ multiplies at most one
state coordinate. -/
@[expose] public section
noncomputable section
namespace GC.Test.Height
open Codes Flat
variable {d ℓ n m : ℕ}

theorem cubic_param {x : Vec n → Point d} {w : Vec n → Input d}
    {ρ : Vec n → Rho ℓ} {ν : Vec m → Input d} {μ : Vec m → Rho ℓ}
    (r : Fin (d+1))
    (hx : ∀ i, Param n 1 (fun _ s => x s i))
    (hu : ∀ i, Param n 1 (fun _ s => (w s).1.1 i))
    (hb : Param n 1 (fun _ s => (w s).2.1))
    (hy : ∀ i, Param n 1 (fun _ s => (w s).2.2 i))
    (hr : Param n 1 (fun _ s => (ρ s).1))
    (hs : Param n 1 (fun _ s => (ρ s).2.1))
    (ht : ∀ j, Param n 1 (fun _ s => (ρ s).2.2 j))
    (hv : ∀ i, control m (fun z => (ν z).2.2 i))
    (ha : control m (fun z => (μ z).1))
    (hc : control m (fun z => (μ z).2.1))
    (hd : ∀ j, control m (fun z => (μ z).2.2 j)) (i : Fin (d+1)) :
    AffRow n m 1 (fun e z s =>
      (cubic (matrices d ℓ e) r (x s) (w s) (ρ s) (ν z) (μ z)).1 i) ∧
    AffRow n m 1 (fun e z s =>
      (cubic (matrices d ℓ e) r (x s) (w s) (ρ s) (ν z) (μ z)).2 i) := by
  have two : Param n 0 (fun _ _ => 2) := by simpa using Param.rat (n := n) (d := 0) 2
  have h₁ : Param n 2 (fun _ s => if i = r then 13*x s r*x s 0 else 0) := by
    split_ifs
    · have c : Param n 0 (fun _ _ => 13) := by simpa using Param.rat (n := n) (d := 0) 13
      exact (c.mul (hx r)).mul (hx 0)
    · exact Param.zero
  have h₂ : AffRow n m 1 (fun _ z s => if i = 0 then
      ((ρ s).2.1+(μ z).2.1)*x s 0 + 2*(ρ s).2.1*(w s).1.1 0 else 0) := by
    split_ifs
    · exact (((AffRow.pure hs).add (hc n 0)).times (hx 0)).add
        (.pure ((two.mul hs).mul (hu 0)))
    · exact AffRow.zero
  have h₃ : Param n 2 (fun e s => ∑ j, (ρ s).2.2 j*row (matrices d ℓ e) j i (w s).2.2) :=
    Param.sum (u := fun j e s => (ρ s).2.2 j*row (matrices d ℓ e) j i (w s).2.2)
      fun j => (ht j).mul (row_param hy j i)
  constructor
  · refine ((((AffRow.pure ((h₁.add (((two.mul (amp d ℓ n)).mul hb).mul (hx i))).add
        ((two.mul hb).mul (hy i)))).sub
      (((AffRow.pure hr).add (ha n 0)).times (hx i))).sub
      (.pure ((two.mul hr).mul (hu i)))).sub h₂).sub ?_
    refine AffRow.sum (u := fun j e z s =>
      ((ρ s).2.2 j+(μ z).2.2 j)*row (matrices d ℓ e) j i (w s).2.2 +
        (ρ s).2.2 j*row (matrices d ℓ e) j i (ν z).2.2) ?_
    intro j
    exact (((AffRow.pure (ht j)).add (hd j n 0)).times (row_param hy j i)).add
      (AffRow.left (ht j) (row_control hv j i))
  · exact AffRow.pure h₃.neg

end GC.Test.Height
