import Bridge.Partition
import Bridge.BoxPrograms

/-! Second reading of the four classifications. All controls are given
by actual increasing real cuts, and all derivatives use Lebesgue measure
restricted to the whole interval. Each conclusion also supplies the
programs for the two decidable matrices. -/
noncomputable section
namespace GC.Frozen
open Arithmetic Target Cert

section
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def FreeTime (F : U → E → E) := ∀ p q, ∃ T ≥ 0, Steers F p T q
def EveryTime (F : U → E → E) := ∀ p q, ∀ T > 0, Steers F p T q

theorem free_iff (F : U → E → E) : FreeAC F ↔ FreeTime F := by
  simp only [FreeTime,FreeAC,steers_iff]
theorem every_iff (F : U → E → E) : TimedAC F ↔ EveryTime F := by
  simp only [EveryTime,TimedAC,steers_iff]

end

def Certified (v : ℕ → Bool) (b : Query → Bool) (ok P : ℕ → Prop) :=
  Complete Pi2 (fun e => ok e ∧ P e) ∧
  Complete Sigma2 (fun e => ok e ∧ ¬P e) ∧
  Verifies v b ok P ∧ DecisionPrograms v b ok P

private theorem certified {ok P Q : ℕ → Prop} {v : ℕ → Bool} {b : Query → Bool}
    (c : classification ok P) (h : Verifies v b ok P) (he : ∀ e, P e ↔ Q e) :
    Certified v b ok Q := by
  have g := change_on_valid c fun e _ => he e
  have t := verifies_ac h fun e _ => he e
  exact ⟨g.1,g.2,t,decision_programs t⟩

theorem theorem_1_3_partition :
    Certified generalValid (boxTest false) inputOK (fun e => FreeTime (generalField e)) ∧
    Certified generalValid (boxTest true) inputOK (fun e => EveryTime (generalField e)) ∧
    ∃ k : ℕ, 0 < k+1 ∧
      Certified (scalarValid k) (scalarBoxTest k false) (driftOK (k+1))
        (fun e => FreeTime (restricted k e)) ∧
      Certified (scalarValid k) (scalarBoxTest k true) (driftOK (k+1))
        (fun e => EveryTime (restricted k e)) := by
  obtain ⟨c₁,c₂,c₃,c₄⟩ := theorem_1_3_AC
  obtain ⟨v₁,v₂,v₃,v₄⟩ := box_verifier_specs kStar
  exact ⟨certified c₁ v₁ (fun _ => free_iff _),certified c₂ v₂ (fun _ => every_iff _),
    kStar,dimension_pos,certified c₃ v₃ (fun _ => free_iff _),
    certified c₄ v₄ (fun _ => every_iff _)⟩

end GC.Frozen
