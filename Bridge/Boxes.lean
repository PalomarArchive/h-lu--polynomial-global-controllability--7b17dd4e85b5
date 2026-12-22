module

public import Bridge.Integer
public import Bridge.Hierarchy

/-! Section 4.4. Compact exhaustions in both time conventions. The
topological step below does not assert decidability of a certificate test. -/
@[expose] public section
noncomputable section
open Set Metric
namespace GC.Boxes

variable {n : ℕ} {U : Type*} (F : U → Vec n → Vec n)

def radius (j : ℕ) : ℝ := (j:ℝ) + 1

def ordinary (n j : ℕ) : Set (Vec n × Vec n) := closedBall 0 (radius j)
def timed (n j : ℕ) : Set ((Vec n × Vec n) × ℝ) :=
  ordinary n j ×ˢ Icc (1/radius j) (radius j)

def cover {X ι : Type*} (V : ι → Set X) (s : Set X) :=
  ∃ l : Finset ι, s ⊆ ⋃ i ∈ l, V i

theorem compact_ordinary (n j : ℕ) : IsCompact (ordinary n j) := isCompact_closedBall _ _
theorem compact_timed (n j : ℕ) : IsCompact (timed n j) :=
  (compact_ordinary n j).prod isCompact_Icc

theorem exhaust_pair (x : Vec n × Vec n) : ∃ j, x ∈ ordinary n j := by
  obtain ⟨j,h⟩ := exists_nat_gt ‖x‖
  exact ⟨j,mem_closedBall_zero_iff.mpr (by unfold radius; linarith)⟩

theorem exhaust_clock (x : Vec n × Vec n) (t : ℝ) : (∃ j, (x,t) ∈ timed n j) ↔ 0 < t := by
  constructor
  · rintro ⟨j,_,hl,_⟩
    exact lt_of_lt_of_le (one_div_pos.mpr (show 0 < radius j by unfold radius; positivity)) hl
  · intro ht
    obtain ⟨j,hj⟩ := exists_nat_gt (max ‖x‖ (max t (1/t)))
    obtain ⟨hx,hh⟩ := max_lt_iff.mp hj
    obtain ⟨hu,hl⟩ := max_lt_iff.mp hh
    have hr : 0 < radius j := by unfold radius; positivity
    refine ⟨j,mem_closedBall_zero_iff.mpr ?_,(one_div_le hr ht).mpr ?_,?_⟩ <;>
      unfold radius <;> linarith

/-- Local certificate obligations are explicit. No test is treated as an oracle. -/
theorem ordinary_iff {ι : Type*} (V : ι → Set (Vec n × Vec n)) (op : ∀ i, IsOpen (V i))
    (sound : ∀ i z, z ∈ V i → ∃ t ≥ 0, Reach F z.1 t z.2)
    (localCover : Global F → ∀ z, ∃ i, z ∈ V i) :
    Global F ↔ ∀ j, cover V (ordinary n j) := by
  constructor
  · intro h j
    exact (compact_ordinary n j).elim_finite_subcover V op (fun x _ => mem_iUnion.mpr (localCover h x))
  · intro h x y
    obtain ⟨j,hj⟩ := exhaust_pair (x,y)
    obtain ⟨l,hl⟩ := h j
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hl hj)
    obtain ⟨_,he⟩ := mem_iUnion.mp hi
    exact sound i _ he

theorem timed_iff {ι : Type*} (V : ι → Set ((Vec n × Vec n) × ℝ)) (op : ∀ i, IsOpen (V i))
    (sound : ∀ i z, z ∈ V i → Reach F z.1.1 z.2 z.1.2)
    (localCover : Prescribed F → ∀ x y t, 0 < t → ∃ i, ((x,y),t) ∈ V i) :
    Prescribed F ↔ ∀ j, cover V (timed n j) := by
  constructor
  · intro h j
    apply (compact_timed n j).elim_finite_subcover V op
    rintro ⟨⟨x,y⟩,t⟩ ht
    exact mem_iUnion.mpr (localCover h x y t ((exhaust_clock _ _).mp ⟨j,ht⟩))
  · intro h x y t ht
    obtain ⟨j,hj⟩ := (exhaust_clock (x,y) t).mpr ht
    obtain ⟨l,hl⟩ := h j
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hl hj)
    obtain ⟨_,he⟩ := mem_iUnion.mp hi
    exact sound i _ he

/-- A decidable validity restriction can be imposed on both sides. In
particular invalid descriptions need not count as failures. -/
theorem restricted_upper {P valid : ℕ → Prop} (hv : ComputablePred valid)
    (hp : Arithmetic.Pi2 P) :
    Arithmetic.Pi2 (fun e => valid e ∧ P e) ∧
    Arithmetic.Sigma2 (fun e => valid e ∧ ¬P e) := by
  obtain ⟨R,hR,hP⟩ := hp
  obtain ⟨f,hf,rfl⟩ := ComputablePred.computable_iff.mp hv
  obtain ⟨g,hg,rfl⟩ := ComputablePred.computable_iff.mp hR
  have test (op : Bool → Bool → Bool) (hop : Computable₂ op) :
      ComputablePred (fun z : ℕ × ℕ × ℕ => op (f z.1) (g z) = true) :=
    ComputablePred.computable_iff.mpr ⟨_,hop.comp (hf.comp Computable.fst) hg,rfl⟩
  constructor
  · refine ⟨_,test Bool.and (Primrec.dom_bool₂ _).to_comp,?_⟩
    intro e
    simp only [hP]
    cases f e <;> simp
  · refine ⟨_,test (fun a b => (!a) || b) (Primrec.dom_bool₂ _).to_comp,?_⟩
    intro e
    simp only [hP]
    cases f e <;> simp

end GC.Boxes
