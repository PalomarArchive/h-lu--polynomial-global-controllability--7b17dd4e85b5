module

public import Bridge.Examples
public import Bridge.BoxTest

/-! Concrete accepting natural-number certificates. The strict estimates
are checked in logic, and the executable tests run on the numeral codes
separately. Example 4.1 allows a safe transfer of the whole first box
even though the zero input can escape in finite time. -/
@[expose] public section
namespace GC.Examples
open Target Cert Denumerable

def escapeCode : ℕ := Encodable.encode escape
def escapeWitness : ℕ := shortCode (13,1,8,2)
def timedWitness : ℕ := shortCode (25,10,1,1)

theorem escape_accepts (b : Bool) :
    accept generalValid (boxTest b) (escapeCode,0,escapeWitness) = true := by
  rw [accept,Bool.and_eq_true_iff]
  constructor
  · apply decide_eq_true
    rw [inputOK,escapeCode,ofNat_encode]
    exact escape_valid
  · rw [escapeWitness,boxTest_short,escapeCode,ofNat_encode]
    cases b <;> decide

theorem escape_transfers (p q : Vec 1) (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    Trajectory (field escape) p 1 q := by
  have h := (general_boxTest (escape_accepts true)).2
  rw [escapeCode,ofNat_encode] at h
  exact h p q 1 (by
    simp [Boxes.timed,Boxes.ordinary,Boxes.radius,Metric.mem_closedBall,
      Prod.norm_def,hp,hq])

theorem timed_accepts :
    accept (scalarValid 0) (scalarBoxTest 0 true) (integratorCode,1,timedWitness) = true := by
  rw [accept,Bool.and_eq_true_iff]
  refine ⟨decide_eq_true integrator_valid,?_⟩
  change boxTest true (includeCode 0 integratorCode,1,timedWitness) = true
  rw [timedWitness,boxTest_short,includeCode,ofNat_encode,integratorCode,ofNat_encode]
  decide

theorem integrator_timed_box :
    Covers (restricted 0 integratorCode) true 1 :=
  (scalar_boxTest timed_accepts).2

/-- The tube must have a strict margin even when the radius is an integer. -/
theorem escape_boundary_rejected :
    reject generalValid (boxTest false) (escapeCode,0,shortCode (11,1,8,2)) = true := by
  rw [reject,Bool.and_eq_true_iff]
  constructor
  · exact (Bool.and_eq_true_iff.mp (escape_accepts false)).1
  · rw [Bool.not_eq_true',← Bool.not_eq_true,boxTest_short,escapeCode,ofNat_encode]
    decide

end GC.Examples
