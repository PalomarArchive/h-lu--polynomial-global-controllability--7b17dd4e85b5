module

public import Bridge.Signs

/-! Rational meshes of the first k coordinates of the countable cube.
The formal product handles all input dimensions in one primitive
recursive program. Each polynomial uses only finitely many coordinates. -/
@[expose] public section
namespace GC.Cert
open Set
def Cube : Set StreamR := {x | ∀ i, |x i| ≤ 1}

theorem compact_cube : IsCompact Cube := by
  simpa only [Cube,abs_le,Set.mem_Icc] using
    (isCompact_pi_infinite (ι := ℕ) (X := fun _ => ℝ)
      (s := fun _ => Icc (-1) 1) (fun _ => isCompact_Icc))

def mix {A : Type} (x y : ℕ → A) (i : ℕ) := if i % 2 = 0 then x (i/2) else y (i/2)
@[simp] theorem mix_left {A : Type} (x y : ℕ → A) (i : ℕ) : mix x y (2*i) = x i := by
  simp [mix]
@[simp] theorem mix_right {A : Type} (x y : ℕ → A) (i : ℕ) : mix x y (2*i+1) = y i := by
  rw [mix,ite_eq_right (by omega),show (2*i+1)/2 = i by omega]

theorem mix_cube {x y : StreamR} (hx : x ∈ Cube) (hy : y ∈ Cube) : mix x y ∈ Cube := by
  intro i
  unfold mix
  split
  · exact hx _
  · exact hy _

theorem continuous_mix : Continuous fun p : StreamR × StreamR => mix p.1 p.2 := by
  apply continuous_pi
  intro i
  unfold mix
  split <;> fun_prop

abbrev Vertex := List Fr

def levels (k : ℕ) : List Fr := (List.range (2*(k+1)+1)).map fun i : ℕ =>
  Fr.add ((i:ℤ),k) (Fr.neg (Fr.nat 1))

def vectors (k n : ℕ) : List Vertex :=
  (List.replicate n ()).foldr (fun _ vs => vs.flatMap fun v =>
    (levels k).map (fun r => r :: v)) [[]]

def grid (k : ℕ) := vectors k k

@[fun_prop] theorem levels_pr : Primrec levels := by unfold levels; fun_prop
@[fun_prop] theorem grid_pr : Primrec grid := by unfold grid vectors; fun_prop

theorem levels_iff {k : ℕ} {r : Fr} : r ∈ levels k ↔
    ∃ i ≤ 2*(k+1), Fr.add ((i:ℤ),k) (Fr.neg (Fr.nat 1)) = r := by
  simp only [levels,List.mem_map,List.mem_range,Nat.lt_succ_iff]

private theorem level_val (i k : ℕ) :
    Fr.val (Fr.add ((i:ℤ),k) (Fr.neg (Fr.nat 1))) = (i:ℝ)/(k+1)-1 := by
  rw [Fr.val_add,Fr.val_neg,Fr.val_nat,sub_eq_add_neg]
  simp [Fr.val,Fr.den]

theorem level_mem {k : ℕ} {r : Fr} (h : r ∈ levels k) : |Fr.val r| ≤ 1 := by
  obtain ⟨i,hi,rfl⟩ := levels_iff.mp h
  have hi' : (i:ℝ) ≤ 2*(k+1) := by exact_mod_cast hi
  rw [level_val,abs_le]
  have hh : (i:ℝ)/(k+1) ≤ 2 := (div_le_iff₀ (by positivity)).mpr hi'
  constructor <;> linarith [show 0 ≤ (i:ℝ)/(k+1) by positivity]

theorem level_near {x : ℝ} (hx : |x| ≤ 1) (k : ℕ) :
    ∃ r ∈ levels k, |x - Fr.val r| ≤ mesh k := by
  rw [abs_le] at hx
  let u := (x+1)*(k+1:ℝ)
  have hp : (0:ℝ) < k+1 := by positivity
  have hu : 0 ≤ u := mul_nonneg (by linarith) hp.le
  have he : u ≤ ((2*(k+1):ℕ):ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) hp.le
  refine ⟨_,levels_iff.mpr ⟨_,Nat.floor_le_of_le he,rfl⟩,?_⟩
  have hl := Nat.floor_le hu
  have hr := Nat.lt_floor_add_one u
  unfold u at hl hr
  rw [level_val,mesh,abs_le]
  constructor <;> field_simp <;> linarith

noncomputable def vertex (v : Vertex) (i : ℕ) := Fr.val (v.getD i (Fr.nat 0))

@[simp] theorem vectors_zero (k : ℕ) : vectors k 0 = [[]] := rfl
theorem vectors_succ (k n : ℕ) : vectors k (n+1) =
    (vectors k n).flatMap fun v => (levels k).map fun r => r :: v := by
  simp [vectors,List.replicate_succ]

theorem vertex_mem {k n : ℕ} {v : Vertex} (hv : v ∈ vectors k n) : vertex v ∈ Cube := by
  induction n generalizing v with
  | zero =>
    simp at hv
    subst v
    intro i
    simp [vertex]
  | succ n ih =>
    rw [vectors_succ] at hv
    obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp hv
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    rintro (_|i)
    · simpa [vertex] using level_mem hr
    · simpa [vertex] using ih hu i

def Near (k : ℕ) (x : StreamR) (v : Vertex) := ∀ i < k, |x i - vertex v i| ≤ mesh k

private theorem approx {x : StreamR} (hx : x ∈ Cube) (k n : ℕ) :
    ∃ v ∈ vectors k n, ∀ i < n, |x i - vertex v i| ≤ mesh k := by
  induction n generalizing x with
  | zero => exact ⟨[],by simp,fun i hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    obtain ⟨r,hr,he⟩ := level_near (hx 0) k
    obtain ⟨v,hv,h⟩ := ih (x := fun i => x (i+1)) (fun i => hx _)
    rw [vectors_succ]
    refine ⟨r::v,List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr ⟨r,hr,rfl⟩⟩,?_⟩
    rintro (_|i) hi
    · simpa [vertex] using he
    · simpa [vertex] using h i (Nat.lt_of_succ_lt_succ hi)

theorem grid_near {x : StreamR} (hx : x ∈ Cube) (k : ℕ) : ∃ v ∈ grid k, Near k x v :=
  approx hx k k

end GC.Cert
