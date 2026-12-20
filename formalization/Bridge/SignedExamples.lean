module

public import Bridge.HeightCompiler

/-! Test cases from the frozen packet. Matrices use the upper triangular
convention of reproduce/code/reduction.py. The code of a matrix need
not be unique. All four cases use the same compiler and scaling factor. -/
@[expose] public section
noncomputable section
namespace GC.SignedExamples
open Test Test.Codes Test.Height Target

/-- The sign is the coefficient of the last square. The files
negative-projection.json and examples/unbounded.json use 1 and -1. -/
def parabola (a : ℤ) : Family 2 1 := fun _ =>
  ![![0,1,0], ![0,0,0], ![0,0,a]]

def line : Family 2 1 := fun _ =>
  ![![-3,1,0], ![0,0,0], ![0,0,0]]

def noPoint : Family 2 1 := fun _ =>
  ![![1,0,0], ![0,1,0], ![0,0,1]]

theorem parabola_solution (a : ℤ) (k : Fin 3 → ℤ) :
    solution (parabola a) k ↔ k 0 = 1 ∧ k 1 = -a * k 2 ^ 2 := by
  apply and_congr_right
  intro hk
  simp [Fin.sum_univ_succ,parabola,hk,pow_two]
  constructor <;> intro h <;> linarith

theorem line_solution (k : Fin 3 → ℤ) : solution line k ↔ k 0 = 1 ∧ k 1 = 3 := by
  apply and_congr_right
  intro hk
  simp [Fin.sum_univ_succ,line,hk]
  constructor <;> intro h <;> linarith

theorem no_solution (k : Fin 3 → ℤ) : ¬solution noPoint k := by
  rintro ⟨hk,h⟩
  specialize h 0
  simp [Fin.sum_univ_succ,noPoint,hk] at h
  nlinarith [sq_nonneg (k 1),sq_nonneg (k 2)]

theorem negative_only (k : Fin 3 → ℤ) (h : solution (parabola 1) k) :
    k 1 ≤ 0 := by
  rw [((parabola_solution 1 k).mp h).2]
  nlinarith [sq_nonneg (k 2)]

theorem parabola_unbounded (a : ℤ) (ha : |a| = 1) : Unbounded (parabola a) 1 := by
  intro B
  let t : ℤ := B + 1
  refine ⟨![1,-a * t^2,t],(parabola_solution ..).mpr ⟨rfl,rfl⟩,?_⟩
  change (B : ℤ) < |-a * t^2|
  rw [abs_mul,abs_neg,ha,one_mul,abs_of_nonneg (sq_nonneg t)]
  unfold t
  nlinarith [Int.natCast_nonneg B]

theorem line_fibres (t : ℤ) : ∃ k, solution line k ∧ k 2 = t :=
  ⟨![1,3,t],(line_solution _).mpr ⟨rfl,rfl⟩,rfl⟩

theorem line_bounded : ¬ Unbounded line 1 := by
  intro h
  obtain ⟨k,hk,hb⟩ := h 3
  rw [((line_solution _).mp hk).2] at hb
  norm_num at hb

theorem empty_bounded : ¬ Unbounded noPoint 1 := by
  intro h
  obtain ⟨k,hk,_⟩ := h 0
  exact no_solution k hk

theorem example_dimension : beforeLast 2 1 + 1 = 55 := by
  rw [scalar_dimension]

/-- Every displayed equation has a matrix code and the compiler sends
every such code to a valid system with the indicated trajectory property. -/
def Realizes (c : ℕ → ℕ) (A : Family 2 1) (P : ℕ → Prop) :=
  (∃ e, matrices 2 1 e = A) ∧
    ∀ e, matrices 2 1 e = A → driftOK (beforeLast 2 1 + 1) (c e) ∧ P (c e)

def Positive (u : ℕ) :=
  ∀ x y, ∀ T > 0, Trajectory (restricted (beforeLast 2 1) u) x T y

def Negative (u : ℕ) :=
  ∃ x y, ∀ T ≥ 0, ¬AnyTransfer (restricted (beforeLast 2 1) u) x T y

/-- This checks the two signs, an infinite line with bounded first
projection, and the empty set, all for 55-dimensional systems. -/
theorem compiled_examples :
    beforeLast 2 1 + 1 = 55 ∧
    ∃ c b, Primrec c ∧ ByTemplate c ∧ 0 < b ∧
      CompiledDrift c b (flattened 1 (1 : Fin (2+1))) ∧
      Realizes c (parabola 1) Positive ∧
      Realizes c (parabola (-1)) Positive ∧
      Realizes c line Negative ∧ Realizes c noPoint Negative := by
  obtain ⟨c,hc,ht,b,hb,he⟩ := compile (d := 2) 1 1
  have pos (A : Family 2 1) (h : Unbounded A 1) : Realizes c A Positive := by
    refine ⟨matrices_onto A,fun e ha => ⟨(hc.2 e).1,(hc.2 e).2.1 ?_⟩⟩
    simpa only [ha] using h
  have neg (A : Family 2 1) (h : ¬Unbounded A 1) : Realizes c A Negative := by
    refine ⟨matrices_onto A,fun e ha => ⟨(hc.2 e).1,(hc.2 e).2.2 ?_⟩⟩
    simpa only [ha] using h
  exact ⟨example_dimension,c,b,hc.1,ht,hb,he,
    pos _ (parabola_unbounded 1 (by norm_num)),
    pos _ (parabola_unbounded (-1) (by norm_num)),
    neg _ line_bounded,neg _ empty_bounded⟩

end GC.SignedExamples
