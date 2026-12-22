module

public import Bridge.Certificate
public import Bridge.Clock

/-! Polynomial parametrizations of the whole closed boxes of Section 4.4,
including all faces of the time slice and the singleton time at radius one. -/
@[expose] public section
namespace GC.Cert
open Target Set Boxes
variable {j n : ℕ}

def sideP (n j b : ℕ) :=
  tab n fun i => Pol.mul (num (j+1)) (Pol.var (2*(2*i+b)))

def timeP (n j : ℕ) :=
  Pol.add (unitFrac j) (Pol.mul (Pol.sub (num (j+1)) (unitFrac j))
    (Pol.mul (Pol.add (Pol.var (2*(2*n))) (num 1)) (unitFrac 1)))

section
variable {X : Type} [Primcodable X] {n j b : X → ℕ}
@[fun_prop] theorem sideP_pr (hn : Primrec n) (hj : Primrec j) (hb : Primrec b) :
    Primrec fun x => sideP (n x) (j x) (b x) := by unfold sideP; fun_prop
@[fun_prop] theorem timeP_pr (hn : Primrec n) (hj : Primrec j) :
    Primrec fun x => timeP (n x) (j x) := by unfold timeP; fun_prop
end

noncomputable section
def side (n j b : ℕ) (x : StreamR) : Vec n :=
  fun i => radius j * x (2*i.val+b)

def clock (j : ℕ) (u : ℝ) := mesh j + (radius j - mesh j) * ((u+1)/2)

theorem read_side (n j b : ℕ) (x w : StreamR) :
    vec (mix x w) n (sideP n j b) = side n j b x := by
  funext i
  simp [sideP,side,radius]

theorem read_clock (n j : ℕ) (x w : StreamR) :
    Pol.ev (mix x w) (timeP n j) = clock j (x (2*n)) := by
  simp only [timeP,Pol.ev_add,Pol.ev_mul,Pol.ev_sub,Pol.ev_var,mix_left,ev_unitFrac,ev_num,
    Nat.cast_add,Nat.cast_one,clock,radius,mesh]
  ring

@[simp] theorem vec_cons (z : StreamR) (n : ℕ) (a : Pol) (p : PV) :
    vec z (n+1) (a::p) = stamp (Pol.ev z a) (vec z n p) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [vec,atP]

theorem read_initial (n j : ℕ) (x w : StreamR) :
    vec (mix x w) (n+1) (num 0 :: sideP n j 0) = stamp 0 (side n j 0 x) := by
  rw [vec_cons,ev_num,Nat.cast_zero,read_side]

theorem read_final (n j : ℕ) (x w : StreamR) :
    vec (mix x w) (n+1) (timeP n j :: sideP n j 1) =
    stamp (clock j (x (2*n))) (side n j 1 x) := by
  rw [vec_cons,read_clock,read_side]

theorem radius_pos (j : ℕ) : 0 < radius j := by unfold radius; positivity

theorem clock_mem (j : ℕ) {u : ℝ} (hu : |u| ≤ 1) :
    clock j u ∈ Icc (mesh j) (radius j) := by
  have h : mesh j ≤ radius j := by
    have hr : 1 ≤ radius j := by unfold radius; simp
    exact (div_le_self zero_le_one hr).trans hr
  rw [abs_le] at hu
  rw [clock,mem_Icc]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) (by linarith))
  · linarith [mul_le_of_le_one_right (sub_nonneg.mpr h) (show (u+1)/2 ≤ 1 by linarith)]

theorem clock_onto {t : ℝ} (ht : t ∈ Icc (mesh j) (radius j)) :
    ∃ u, |u| ≤ 1 ∧ clock j u = t := by
  obtain ⟨hl,hr⟩ := ht
  rcases (hl.trans hr).eq_or_lt with h|h
  · exact ⟨0,by simp,by unfold clock; rw [h]; linarith⟩
  have hd := sub_pos.mpr h
  refine ⟨2*(t-mesh j)/(radius j-mesh j)-1,?_,?_⟩
  · rw [abs_le]
    constructor <;> field_simp <;> linarith
  · unfold clock
    field_simp
    ring

theorem realize_pair {p q : Vec n} (h : (p,q) ∈ ordinary n j) {u : ℝ} (hu : |u| ≤ 1) :
    ∃ x ∈ Cube, side n j 0 x = p ∧ side n j 1 x = q ∧ x (2*n) = u := by
  have hpq := mem_closedBall_zero_iff.mp h
  rw [Prod.norm_mk,max_le_iff] at hpq
  have hr := radius_pos j
  have scaled (v : Vec n) (hv : ‖v‖ ≤ radius j) :
      extendVec ((radius j)⁻¹ • v) ∈ Cube := by
    apply extend_mem
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,inv_mul_le_iff₀ hr,mul_one]
    exact hv
  let a := fun i => if i = n then u else extendVec ((radius j)⁻¹ • p) i
  let b := extendVec ((radius j)⁻¹ • q)
  have ha : a ∈ Cube := by
    intro i
    unfold a
    split
    · exact hu
    · exact scaled p hpq.1 _
  refine ⟨mix a b,mix_cube ha (scaled q hpq.2),?_,?_,by simp [a]⟩
  · funext i
    simp [side,a,i.isLt.ne,extendVec,hr.ne']
  · funext i
    simp [side,b,extendVec,hr.ne']

end
end GC.Cert
