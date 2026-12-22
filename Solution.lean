module

public import Bridge.Classification

@[expose] public section

namespace GC.Palomar
open GC.Arithmetic GC.Target Denumerable

theorem theorem_1_3 :
    Complete Pi2 (fun e => inputOK e ∧ FreeAC (field (ofNat System e))) ∧
    Complete Sigma2 (fun e => inputOK e ∧ ¬FreeAC (field (ofNat System e))) ∧
    Complete Pi2 (fun e => inputOK e ∧ TimedAC (field (ofNat System e))) ∧
    Complete Sigma2 (fun e => inputOK e ∧ ¬TimedAC (field (ofNat System e))) ∧
    ∃ k : ℕ, 0 < k+1 ∧
      Complete Pi2 (fun e => driftOK (k+1) e ∧ FreeAC (restricted k e)) ∧
      Complete Sigma2 (fun e => driftOK (k+1) e ∧ ¬FreeAC (restricted k e)) ∧
      Complete Pi2 (fun e => driftOK (k+1) e ∧ TimedAC (restricted k e)) ∧
      Complete Sigma2 (fun e => driftOK (k+1) e ∧ ¬TimedAC (restricted k e)) :=
  ⟨general_free_pi2, general_free_failure_sigma2,
    general_timed_pi2, general_timed_failure_sigma2, kStar, dimension_pos,
    scalar_free_pi2, scalar_free_failure_sigma2,
    scalar_timed_pi2, scalar_timed_failure_sigma2⟩

end GC.Palomar
