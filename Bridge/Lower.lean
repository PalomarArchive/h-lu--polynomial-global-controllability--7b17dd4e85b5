module

public import Bridge.Include
public import Bridge.DPRM
public import Bridge.HeightCompiler

/-! The many-one lower bounds. A single finite template works for both
time conventions. Its coefficient programs have the machine index as
their only input. The parameter matrices and the drift are identified
pointwise with the formulas of the paper. -/

@[expose] public section
namespace GC.Target
open Arithmetic Test Test.Codes

def FollowsPaper (d ℓ : ℕ) (t : Template) :=
  0 < d ∧ 0 < ℓ ∧ ReadyTemplate t ∧
    ∃ (r : Fin (d+1)) (tail b : ℕ), r.val = 1 ∧ 0 < b ∧
      (∀ e j, GC.Quad.Triangular (matrices d ℓ (pinCode tail e) j)) ∧
      GC.Quad.Realizes Prefix (fun e => matrices d ℓ (pinCode tail e)) r ∧
      ∀ e, drift (Height.beforeLast d ℓ + 1) (driftAt t e) =
        fun x => (b:ℝ) • rotate (Height.flattened ℓ r (pinCode tail e)) x

theorem total_reduction :
    ∃ (d ℓ : ℕ) (t : Template), FollowsPaper d ℓ t ∧
      Implements (Height.beforeLast d ℓ) Total (instantiate t) := by
  obtain ⟨d,ℓ,r,tail,hr,hd,hl,hA,h⟩ := pinned_prefix
  obtain ⟨c,hc,ht,b,hb,he⟩ := Height.compile ℓ r
  obtain ⟨t,rt,et⟩ := ht tail
  refine ⟨d,ℓ,t,⟨hd,hl,rt,r,tail,b,hr,hb,hA,h,fun e => ?_⟩,
    instantiate_pr.comp (Primrec.const t) Primrec.id,fun e => ?_⟩
  · have ee := he (pinCode tail e)
    rw [← et,instantiate,Denumerable.ofNat_encode] at ee
    exact ee
  · rw [et,total_of_prefix h]
    exact hc.2 _

theorem lower_bounds :
    (Hard inputOK free ∧ Hard inputOK timed) ∧
    ∃ k, Hard (driftOK (k+1)) (fun e => Global (restricted k e)) ∧
      Hard (driftOK (k+1)) (fun e => Prescribed (restricted k e)) := by
  obtain ⟨d,ℓ,t,_,hc⟩ := total_reduction
  obtain ⟨a,b⟩ := hard_both hc
  exact ⟨a,_,b⟩

end GC.Target
