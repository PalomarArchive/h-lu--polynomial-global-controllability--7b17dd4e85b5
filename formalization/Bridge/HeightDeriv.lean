module

public import Bridge.Height

/-! The derivatives of the two changes of height along arbitrary
differentiable curves, including the input-state Y. -/
@[expose] public section
noncomputable section
open Finset
namespace GC.Test.Height
variable {d ℓ : ℕ} {t : ℝ}

theorem fst {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {z : ℝ → X × Y} {v : X × Y}
    (h : HasDerivAt z v t) : HasDerivAt (fun s => (z s).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ X Y).hasFDerivAt.comp_hasDerivAt t h

theorem snd {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {z : ℝ → X × Y} {v : X × Y}
    (h : HasDerivAt z v t) : HasDerivAt (fun s => (z s).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ X Y).hasFDerivAt.comp_hasDerivAt t h

theorem dot_deriv {I : Type} [Fintype I] {x y : ℝ → I → ℝ} {u v : I → ℝ}
    (hx : HasDerivAt x u t) (hy : HasDerivAt y v t) :
    HasDerivAt (fun s => dot (x s) (y s)) (dot u (y t) + dot (x t) v) t := by
  unfold dot
  rw [← sum_add_distrib]
  exact HasDerivAt.fun_sum (A := fun i s => x s i * y s i)
    (fun i _ => (hasDerivAt_pi.mp hx i).mul (hasDerivAt_pi.mp hy i))

theorem rho_deriv {x y : ℝ → Rho ℓ} {u v : Rho ℓ}
    (hx : HasDerivAt x u t) (hy : HasDerivAt y v t) :
    HasDerivAt (fun s => rhoDot (x s) (y s)) (rhoDot u (y t) + rhoDot (x t) v) t := by
  convert (((fst hx).mul (fst hy)).add ((fst (snd hx)).mul (fst (snd hy)))).add
    (dot_deriv (snd (snd hx)) (snd (snd hy))) using 1
  · rfl
  · unfold rhoDot; ring

theorem zeta_deriv {x y : ℝ → Zeta d} {u v : Zeta d}
    (hx : HasDerivAt x u t) (hy : HasDerivAt y v t) :
    HasDerivAt (fun s => zetaDot (x s) (y s)) (zetaDot u (y t) + zetaDot (x t) v) t := by
  convert (dot_deriv (fst hx) (fst hy)).add (dot_deriv (snd hx) (snd hy)) using 1
  · rfl
  · unfold zetaDot; ring

variable {x y : ℝ → Point d} {u v : Point d}

theorem form_deriv (A : Family d ℓ) (j : Fin ℓ)
    (hx : HasDerivAt x u t) (hy : HasDerivAt y v t) :
    HasDerivAt (fun s => form A j (x s) (y s)) (form A j u (y t) + form A j (x t) v) t := by
  unfold form
  rw [← sum_add_distrib]
  refine HasDerivAt.fun_sum (A := fun i s => ∑ l, (A j i l : ℝ)*(x s i*y s l)) ?_
  intro i _
  rw [← sum_add_distrib]
  refine HasDerivAt.fun_sum (A := fun l s => (A j i l : ℝ)*(x s i*y s l)) ?_
  intro l _
  rw [← mul_add]
  exact ((hasDerivAt_pi.mp hx i).mul (hasDerivAt_pi.mp hy l)).const_mul _

theorem right_deriv (A : Family d ℓ) (hx : HasDerivAt x u t) (hy : HasDerivAt y v t) :
    HasDerivAt (fun s => right A (x s) (y s)) (dRight A (x t) (y t) u v) t := by
  have h : HasDerivAt (fun s => size (x s)) (2 * dot (x t) u) t := by
    convert dot_deriv hx hx using 1
    · simp [size,dot,pow_two]
    rw [two_mul,show dot u (x t) = dot (x t) u by simp [dot,mul_comm]]
  have k : HasDerivAt (fun s => x s 0 ^ 2) (2*x t 0*u 0) t := by
    simpa using! (hasDerivAt_pi.mp hx 0).pow 2
  exact h.prodMk (k.prodMk (hasDerivAt_pi.mpr (fun j => form_deriv A j hx hy)))

end GC.Test.Height
