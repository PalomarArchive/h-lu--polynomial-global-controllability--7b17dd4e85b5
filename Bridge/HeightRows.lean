module

public import Bridge.Weights

/-! Coefficient and degree checks for the explicit blocks of A.2.
Each occurrence of a control is isolated before multiplying by a state. -/
@[expose] public section
noncomputable section
namespace GC.Test.Height
open Codes Flat
variable {n m d ℓ : ℕ}

private theorem two : Param n 0 (fun _ _ => 2) := by simpa using Param.rat (n := n) (d := 0) 2
private theorem oneP {k} : Param n k (fun _ _ => 1) := by simpa using Param.rat (n := n) (d := k) 1

theorem amp (d ℓ n : ℕ) : Param n 0 (fun e _ => K (matrices d ℓ e) + 1) :=
  (K_param d ℓ n 0).add oneP

theorem amp2 (d ℓ n : ℕ) : Param n 0 (fun e _ => (K (matrices d ℓ e) + 1) ^ 2) := by
  simpa only [sq] using (amp d ℓ n).mul (amp d ℓ n)

theorem size_param {I : Type} [Fintype I] {x : Vec n → I → ℝ}
    (hx : ∀ i, Param n 1 (fun _ s => x s i)) :
    Param n 2 (fun _ s => ∑ i, x s i ^ 2) :=
  Param.sum (u := fun i _ s => x s i ^ 2) fun i => (hx i).square

theorem planar_param {z v : Vec n → Planar d} {u : Vec n → Point d} {b : Vec n → ℝ}
    (hz : ∀ i, Param n 1 (fun _ s => z s i)) (hu : ∀ i, Param n 1 (fun _ s => u s i))
    (hv : ∀ i, Param n 1 (fun _ s => v s i)) (hb : Param n 1 (fun _ => b))
    (i : Fin (d+1) × Bool) :
    Param n 2 (fun _ s => planarField (z s) (u s) (v s) (b s) i) := by
  unfold planarField
  refine (((hz i).neg.mono (by decide : 1 ≤ 2)).add ?_).add ((hv i).mono (by decide))
  split_ifs
  · exact ((hu i.1).neg.mul (hz _)).add hb.square
  · exact (hu i.1).mul (hz _)

variable {x y u : Vec n → Point d} {b : Vec n → ℝ} {v : Vec n → Planar d}
    {ν : Vec m → Point d} {r : Fin (d+1)}

theorem form_param (hx : ∀ i, Param n 1 (fun _ s => x s i))
    (hy : ∀ i, Param n 1 (fun _ s => y s i)) (j : Fin ℓ) :
    Param n 2 (fun e s => form (matrices d ℓ e) j (x s) (y s)) := by
  refine Param.sum (u := fun i e s => ∑ l, (matrices d ℓ e j i l : ℝ) * (x s i * y s l)) ?_
  intro i
  refine Param.sum (u := fun l e s => (matrices d ℓ e j i l : ℝ) * (x s i * y s l)) ?_
  intro l
  exact (Param.int (d := 0) (coeff_basic j i l)).mul ((hx i).mul (hy l))

theorem row_param (hy : ∀ i, Param n 1 (fun _ s => y s i)) (j : Fin ℓ) (i : Fin (d+1)) :
    Param n 1 (fun e s => row (matrices d ℓ e) j i (y s)) := by
  exact Param.sum (u := fun l e s => (matrices d ℓ e j i l : ℝ) * y s l)
    fun l => (Param.int (d := 0) (coeff_basic j i l)).mul (hy l)

theorem row_control (hν : ∀ i, control m (fun w => ν w i)) (j : Fin ℓ) (i : Fin (d+1)) :
    AffRow n m 0 (fun e w _ => row (matrices d ℓ e) j i (ν w)) := by
  exact AffRow.sum (u := fun l e w _ => (matrices d ℓ e j i l : ℝ) * ν w l)
    fun l => AffRow.left (Param.int (d := 0) (coeff_basic j i l)) (hν l n 0)

theorem low_param (ℓ : ℕ) {w : Vec n → Input d} (r : Fin (d+1))
    (hx : ∀ i, Param n 1 (fun _ s => x s i)) (hb : Param n 1 (fun _ s => (w s).2.1))
    (hy : ∀ i, Param n 1 (fun _ s => (w s).2.2 i))
    (hv : ∀ i, Param n 1 (fun _ s => (w s).1.2 i)) :
    Param n 2 (fun e s => low (matrices d ℓ e) r (x s) (w s)) := by
  have c : Param n 0 (fun _ _ => -42) := by simpa using Param.rat (n := n) (d := 0) (-42)
  have D : Param n 0 (fun _ _ => (d:ℝ) + 1) := by
    simpa using Param.rat (n := n) (d := 0) ((d:ℚ)+1)
  have t : Param n 2 (fun _ s => ∑ i, (w s).1.2 (i,true)) :=
    (Param.sum (u := fun i _ s => (w s).1.2 (i,true)) fun i => hv (i,true)).mono (by decide)
  exact ((((((c.mul (hx r).square).sub (hb.sub ((amp d ℓ n).mono (by decide))).square).sub
    ((two.mul (amp2 d ℓ n)).mul (size_param hx))).sub (size_param hy)).sub oneP).sub
      (D.mul hb.square)).sub t

theorem left_param (ℓ : ℕ) {w : Vec n → Input d} (r : Fin (d+1))
    (hx : ∀ i, Param n 1 (fun _ s => x s i)) (hb : Param n 1 (fun _ s => (w s).2.1))
    (hy : ∀ i, Param n 1 (fun _ s => (w s).2.2 i))
    (hv : ∀ i, Param n 1 (fun _ s => (w s).1.2 i)) :
    Param n 2 (fun e s => (left (matrices d ℓ e) r (x s) (w s)).1) ∧
    Param n 2 (fun e s => (left (matrices d ℓ e) r (x s) (w s)).2.1) ∧
    ∀ j, Param n 2 (fun e s => (left (matrices d ℓ e) r (x s) (w s)).2.2 j) := by
  have four : Param n 0 (fun _ _ => 4) := by simpa using Param.rat (n := n) (d := 0) 4
  exact ⟨(((amp2 d ℓ n).neg.mul (size_param hx)).sub hb.square).sub (four.mul (size_param hv)),
    (hx r).square.neg,fun j => (form_param hx hy j).neg⟩

theorem zeta_param {ζ : Vec n → Point d} {κ : Vec m → Point d}
    (hζ : ∀ i, Param n 1 (fun _ s => ζ s i)) (hκ : ∀ i, control m (fun w => κ w i))
    (hx : ∀ i, Param n 1 (fun _ s => x s i)) :
    AffRow n m 1 (fun _ w s => dot (ζ s + κ w) (x s)) := by
  exact AffRow.sum (u := fun i _ w s => (ζ s i + κ w i)*x s i)
    (fun i => ((AffRow.pure (hζ i)).add (hκ i n 0)).times (hx i))

theorem dot_input {ζ : Vec n → Point d}
    (hζ : ∀ i, Param n 1 (fun _ s => ζ s i)) (hν : ∀ i, control m (fun w => ν w i)) :
    AffRow n m 1 (fun _ w s => dot (ζ s) (ν w)) := by
  exact AffRow.sum (u := fun i _ w s => ζ s i * ν w i)
    fun i => AffRow.left (hζ i) (hν i n 0)

theorem dot_state {ζ : Vec n → Point d}
    (hζ : ∀ i, Param n 1 (fun _ s => ζ s i)) (hu : ∀ i, Param n 1 (fun _ s => u s i)) :
    AffRow n m 1 (fun _ _ s => dot (ζ s) (u s)) :=
  AffRow.pure (Param.sum (u := fun i _ s => ζ s i * u s i) (fun i => (hζ i).mul (hu i)))

end GC.Test.Height
