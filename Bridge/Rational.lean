module

public import Bridge.Coordinates

/-! Substitution in (A.6). Certify total degree on *flattened real*
coordinates before clearing a common denominator. -/
@[expose] public section
noncomputable section
open Function Complex
namespace GC
open Rotations

variable {n m p d : ℕ}

theorem QPoly.subst {f : Vec n → ℝ} (h : QPoly n d f)
    {s : Vec m → Vec n} (hs : ∀ i, QPoly m 1 (fun x => s x i)) :
    QPoly m d (fun x => f (s x)) := by
  induction h with
  | const h => exact .const h
  | var i => exact hs i
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | mono _ hk a => exact a.mono hk

/-- Rational quadratic drift and a rational affine input matrix.
The matrix is represented as a continuous linear map at each state. -/
structure Multi (n m : ℕ) where
  g : Vec n → Vec n
  b : Vec m →L[ℝ] Vec n
  L : Vec n →L[ℝ] Vec m →L[ℝ] Vec n
  hg : ∀ i, QPoly n 2 (fun x => g x i)
  hB : ∀ i j, QPoly n 1 (fun x => (b + L x) (Pi.single j 1) i)

namespace Multi
variable (S : Multi n m) (h : m ≤ p*2)
def field (u : Vec m) (x : Vec n) := S.g x + (S.b + S.L x) u

def plant (S : Multi n m) (h : m ≤ p*2) : Plant (Vec n) (Planes p) where
  g := S.g
  smooth := (Poly.paths_vec S.hg).smooth
  b := S.b.comp (cut h)
  L := ((ContinuousLinearMap.compL ℝ (Planes p) (Vec m) (Vec n)).flip (cut h)).comp S.L
  Ω := omega p
  c := center p

theorem multi_apply (y : Planes p) (x : Vec n) :
    (S.plant h).multi y x = S.field (cut h y) x := rfl

theorem field_apply (u : Vec m) (x : Vec n) (i : Fin n) :
    S.field u x i = S.g x i + ∑ j, u j * (S.b + S.L x) (Pi.single j 1) i := by
  have hu : ∑ j, u j • Pi.single j (1:ℝ) = u := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  change S.g x i + (S.b + S.L x) u i = _
  conv_lhs => rhs; rw [← hu]
  simp [map_sum,Finset.sum_apply,mul_add]

def output (x : Vec (Dim n p)) : Planes p :=
  (decode x).1.2 - (decode x).2 • center p

theorem output_re (j : Fin p) : QPoly (Dim n p) 1 (fun x => (output x j).re) := by
  simpa [output,decode,unpack,center] using
    (show QPoly (Dim n p) 1 (fun x => x (Fin.natAdd n (finProdFinEquiv (j,0))).castSucc) from .var _)

theorem output_im (j : Fin p) : QPoly (Dim n p) 1 (fun x => (output x j).im) := by
  have ha : QPoly (Dim n p) 1 (fun x => x (Fin.last _)) := .var _
  have hi : QPoly (Dim n p) 1 (fun x => x (Fin.natAdd n (finProdFinEquiv (j,1))).castSucc) :=
    .var _
  have hr : QPoly (Dim n p) 0 (fun _ => (1:ℝ) / freq j) := by
    simpa [freq] using (QPoly.rat (d := 0) (n := Dim n p) (1 / (2*(j.val:ℚ)+1)))
  simpa [output,decode,unpack,center] using QPoly.sub hi (ha.mul hr)

theorem output_cut (j : Fin m) : QPoly (Dim n p) 1 (fun x => cut h (output x) j) := by
  change QPoly _ _ (fun x => pack (output x) (j.castLE h))
  unfold pack
  dsimp only
  split
  · exact output_re _
  · exact output_im _

theorem old_poly (i : Fin n) :
    QPoly (Dim n p) 2 (fun x => S.field (cut h (output x)) (decode x).1.1 i) := by
  have hx : ∀ j, QPoly (Dim n p) 1 (fun x => (decode x).1.1 j) := fun j => .var _
  simp_rw [field_apply]
  exact ((S.hg i).subst hx).add (QPoly.sum (fun j => (output_cut h j).mul ((S.hB i j).subst hx)))

theorem plane_poly (i : Fin (p*2)) :
    QPoly (Dim n p) 2 (fun x => pack ((decode x).2 • omega p (output x)) i) := by
  let j := (finProdFinEquiv.symm i).1
  have ha : QPoly (Dim n p) 1 (fun x => (decode x).2) := .var _
  have hw : QPoly (Dim n p) 0 (fun _ => freq j) := by
    simpa [freq] using (QPoly.rat (d := 0) (n := Dim n p) (2*(j.val:ℚ)+1))
  unfold pack
  dsimp only
  split
  · simpa [j,mul_assoc,Complex.mul_re] using ha.mul (hw.mul (QPoly.neg (output_im j)))
  · simpa [j,mul_assoc,Complex.mul_im] using ha.mul (hw.mul (output_re j))

def drift (S : Multi n m) (h : m ≤ p*2) (x : Vec (Dim n p)) :=
  encode ((S.plant h).folded 0 (decode x))

theorem drift_poly (i : Fin (Dim n p)) :
    QPoly (Dim n p) 2 (fun x => S.drift h x i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [drift,encode,Fin.snoc_last]
    exact QPoly.zero
  · simp only [drift,encode,Fin.snoc_castSucc]
    refine Fin.addCases (m := n) (n := p*2) (fun l => ?_) (fun r => ?_) j
    · simp only [Fin.append_left]
      exact S.old_poly h l
    · simp only [Fin.append_right]
      exact plane_poly r

end Multi
end GC
