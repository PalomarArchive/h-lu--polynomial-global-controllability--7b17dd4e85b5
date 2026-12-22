module

public import Bridge.DampedPaths

/-! Appendix A.2, polynomial identities. The two scalar entries of Rho
precede the equation-indexed block. The two Zeta blocks correspond to x
and u respectively. Reserve every slot even if its coefficient vanishes. -/
@[expose] public section
noncomputable section
open Finset
namespace GC.Test.Height
variable {d ℓ : ℕ}
abbrev Rho (ℓ : ℕ) := ℝ × ℝ × Vec ℓ
abbrev Zeta (d : ℕ) := Point d × Point d

def dot {I : Type} [Fintype I] (a b : I → ℝ) := ∑ i, a i * b i

def rhoDot (s t : Rho ℓ) := s.1*t.1 + s.2.1*t.2.1 + dot s.2.2 t.2.2
def zetaDot (s t : Zeta d) := dot s.1 t.1 + dot s.2 t.2

def left (A : Family d ℓ) (r : Fin (d+1)) (x : Point d) (w : Input d) : Rho ℓ :=
  (-((K A + 1)^2) * size x - w.2.1^2 - 4 * ∑ i, w.1.2 i ^ 2,
    -(x r ^ 2),fun j => -form A j x w.2.2)

def right (A : Family d ℓ) (x y : Point d) : Rho ℓ :=
  (size x, x 0 ^ 2,fun j => form A j x y)

def dRight (A : Family d ℓ) (x y u dy : Point d) : Rho ℓ :=
  (2*dot x u, 2*x 0*u 0, fun j => form A j u y + form A j x dy)

def low (A : Family d ℓ) (r : Fin (d+1)) (x : Point d) (w : Input d) :=
  -42*x r^2 - (w.2.1-(K A+1))^2 - 2*(K A+1)^2*size x - size w.2.2 -
    1 - ((d:ℝ)+1)*w.2.1^2 - ∑ i, w.1.2 (i,true)

def middle (A : Family d ℓ) (r : Fin (d+1)) (x : Point d) (w : Input d) :=
  13*x r^2*x 0 + 2*(K A+1)*w.2.1*size x + 2*w.2.1*dot x w.2.2

theorem expand_loss (x y : Point d) (b : ℝ) :
    size (fun i => y i - b*x i) = size y - 2*b*dot x y + b^2*size x := by
  unfold size dot
  rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem quartic (A : Family d ℓ) (r : Fin (d+1)) (x : Point d) (w : Input d) (h : ℝ) :
    heightField A r x h w.1.2 w.2.1 w.2.2 =
      -h + low A r x w + middle A r x w + rhoDot (left A r x w) (right A x w.2.2) := by
  have e (j : Fin ℓ) : -form A j x w.2.2 * form A j x w.2.2 = -(form A j x w.2.2 ^ 2) := by ring
  simp only [heightField,W,loss,R_sq,expand_loss,low,middle,rhoDot,left,right,dot,e,
    sum_neg_distrib]
  ring

def row (A : Family d ℓ) (j : Fin ℓ) (i : Fin (d+1)) (y : Point d) :=
  ∑ l, (A j i l : ℝ) * y l

/-- Extraction by the first x factor, or the corresponding u in the
derivative of a matrix form. This is the vector of the second adjoined equations. -/
def cubic (A : Family d ℓ) (r : Fin (d+1)) (x : Point d) (w : Input d)
    (ρ : Rho ℓ) (ν : Input d) (μ : Rho ℓ) : Zeta d :=
  (fun i =>
    (if i = r then 13*x r*x 0 else 0) + 2*(K A+1)*w.2.1*x i + 2*w.2.1*w.2.2 i -
    (ρ.1+μ.1)*x i - 2*ρ.1*w.1.1 i -
    (if i = 0 then (ρ.2.1+μ.2.1)*x 0 + 2*ρ.2.1*w.1.1 0 else 0) -
    ∑ j, ((ρ.2.2 j+μ.2.2 j)*row A j i w.2.2 + ρ.2.2 j*row A j i ν.2.2),
   fun i => -(∑ j, ρ.2.2 j*row A j i w.2.2))

theorem dot_row (A : Family d ℓ) (v : Vec ℓ) (x y : Point d) :
    (∑ i, (∑ j, v j * row A j i y) * x i) = ∑ j, v j * form A j x y := by
  simp only [row, form,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

theorem grouped (A : Family d ℓ) (r : Fin (d+1)) (x : Point d) (w : Input d)
    (ρ : Rho ℓ) (ν : Input d) (μ : Rho ℓ) :
    zetaDot (cubic A r x w ρ ν μ) (x,w.1.1) =
      middle A r x w - rhoDot (ρ+μ) (right A x w.2.2) -
        rhoDot ρ (dRight A x w.2.2 w.1.1 ν.2.2) := by
  have sq (c : ℝ) : (∑ i, c * x i * x i) = c * size x := by
    simp [size,pow_two,mul_sum,mul_assoc]
  have mx (c : ℝ) (v : Point d) : (∑ i, c * v i * x i) = c * dot x v := by
    rw [dot,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  simp only [zetaDot,cubic,middle,rhoDot,right,dRight,Prod.fst_add,Prod.snd_add]
  unfold dot
  simp only [sub_mul,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_sub_distrib,
    sum_ite_eq',mem_univ,ite_true,neg_mul,sum_neg_distrib,Pi.add_apply,mul_add]
  rw [sq,sq,sq ρ.1,sq μ.1,mx _ w.2.2,mx _ w.1.1,dot_row,dot_row,dot_row,dot_row]
  unfold dot
  ring

theorem rho_add (v w t : Rho ℓ) :
    rhoDot (v+w) t = rhoDot v t + rhoDot w t := by
  simp only [rhoDot,dot,Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul,sum_add_distrib]
  ring

theorem zeta_add (v w t : Zeta d) :
    zetaDot (v+w) t = zetaDot v t + zetaDot w t := by
  simp only [zetaDot,dot,Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul,sum_add_distrib]
  ring

def newHeight (A : Family d ℓ) (r : Fin (d+1)) (x : Point d) (h : ℝ)
    (w : Input d) (ζ : Zeta d) (ν : Input d) (κ : Zeta d) :=
  -h + low A r x w - zetaDot (ζ+κ) (x,w.1.1) - zetaDot ζ (w.1.1,ν.1.1)

/-- Scalar chain rule after both substitutions. -/
theorem identity (A : Family d ℓ) (r : Fin (d+1)) (x : Point d) (h : ℝ)
    (w : Input d) (ρ : Rho ℓ) (ζ : Zeta d) (ν : Input d) (μ : Rho ℓ) (κ : Zeta d) :
    newHeight A r x h w ζ ν κ +
      (rhoDot (left A r x w + μ) (right A x w.2.2) +
        rhoDot ρ (dRight A x w.2.2 w.1.1 ν.2.2)) +
      (zetaDot (cubic A r x w ρ ν μ + κ) (x,w.1.1) + zetaDot ζ (w.1.1,ν.1.1)) =
      heightField A r x (h + rhoDot ρ (right A x w.2.2) + zetaDot ζ (x,w.1.1))
        w.1.2 w.2.1 w.2.2 := by
  rw [quartic,newHeight,zeta_add,zeta_add,grouped,rho_add,rho_add]
  ring

end GC.Test.Height
