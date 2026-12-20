module

public import Bridge.CubicRows

/-! Assembly of (A.6), with all coordinates of the two auxiliary
blocks. The resulting scalar system is a primitive recursive function
of the matrix code for every fixed shape and distinguished coordinate. -/
@[expose] public section
noncomputable section
namespace GC.Test.Height
open Codes Flat
variable {d ℓ : ℕ}

abbrev pointC (d : ℕ) := vec (d+1)
abbrev planarC (d : ℕ) := pi (Fin (d+1) × Bool)
abbrev stateC (d : ℕ) := pair (pair (pointC d) (planarC d)) one
abbrev inputC (d : ℕ) := pair (pair (pointC d) (planarC d)) (pair one (pointC d))
abbrev rhoC (ℓ : ℕ) := pair one (pair one (vec ℓ))
abbrev zetaC (d : ℕ) := pair (pointC d) (pointC d)
abbrev spaceC (d ℓ : ℕ) := pair (pair (pair (stateC d) (inputC d)) (rhoC ℓ)) (zetaC d)
abbrev controlC (d ℓ : ℕ) := pair (pair (inputC d) (rhoC ℓ)) (zetaC d)

def count {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    (_ : X ≃L[ℝ] Vec n) := n
abbrev nStates (d ℓ : ℕ) := count (spaceC d ℓ)
abbrev nInputs (d ℓ : ℕ) := count (controlC d ℓ)
abbrev beforeLast (d ℓ : ℕ) := nStates d ℓ + pairs (nInputs d ℓ) * 2

theorem dimensions (d ℓ : ℕ) :
    nStates d ℓ = 9*(d+1)+ℓ+4 ∧ nInputs d ℓ = 6*(d+1)+ℓ+3 := by
  simp only [nStates,nInputs,count,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega

theorem scalar_dimension (d ℓ : ℕ) :
    beforeLast d ℓ + 1 = 9*(d+1)+ℓ+4 + ((6*(d+1)+ℓ+3+1)/2)*2 + 1 := by
  rw [beforeLast,(dimensions d ℓ).1,(dimensions d ℓ).2,pairs]

set_option maxHeartbeats 1800000 in
theorem rows_ok (ℓ : ℕ) (r : Fin (d+1)) :
    All (rows (nStates d ℓ) (nInputs d ℓ)) (spaceC d ℓ)
      (fun p => system (matrices d ℓ p.1) r ((controlC d ℓ).symm p.2.1)
        ((spaceC d ℓ).symm p.2.2)) := by
  let n := nStates d ℓ
  let m := nInputs d ℓ
  let z : Vec n → Space d ℓ := (spaceC d ℓ).symm
  let a : Vec m → Control d ℓ := (controlC d ℓ).symm
  let x := fun s => (z s).1.1.1.1.1
  let w := fun s => (z s).1.1.2
  let ρ := fun s => (z s).1.2
  let ζ := fun s => (z s).2
  let ν := fun t => (a t).1.1
  let μ := fun t => (a t).1.2
  let κ := fun t => (a t).2
  have hs : All (state n) (spaceC d ℓ) z := state_vars _
  have ha : All (control m) (controlC d ℓ) a := control_vars _
  have hx (i) : Param n 1 (fun _ s => x s i) := hs.fst.fst.fst.fst.fst i
  have hz (i) : Param n 1 (fun _ s => (z s).1.1.1.1.2 i) := hs.fst.fst.fst.fst.snd.app i
  have hh : Param n 1 (fun _ s => (z s).1.1.1.2) := hs.fst.fst.fst.snd.scalar
  have hw : All (state n) (inputC d) w := hs.fst.fst.snd
  have hu (i) : Param n 1 (fun _ s => (w s).1.1 i) := hw.fst.fst i
  have hv (i) : Param n 1 (fun _ s => (w s).1.2 i) := hw.fst.snd.app i
  have hb : Param n 1 (fun _ s => (w s).2.1) := hw.snd.fst.scalar
  have hy (i) : Param n 1 (fun _ s => (w s).2.2 i) := hw.snd.snd i
  have hζ (i) : Param n 1 (fun _ s => (ζ s).1 i) := hs.snd.fst i
  have hζ' (i) : Param n 1 (fun _ s => (ζ s).2 i) := hs.snd.snd i
  have hρ : All (state n) (rhoC ℓ) ρ := hs.fst.snd
  have hν : All (control m) (inputC d) ν := ha.fst.fst
  have hμ : All (control m) (rhoC ℓ) μ := ha.fst.snd
  have hκ : All (control m) (zetaC d) κ := ha.snd
  have hl := left_param (w := w) ℓ r hx hb hy hv
  have hc := cubic_param (w := w) (ρ := ρ) (ν := ν) (μ := μ) r hx hu hb hy
    hρ.fst.scalar hρ.snd.fst.scalar hρ.snd.snd hν.snd.snd hμ.fst.scalar hμ.snd.fst.scalar
    hμ.snd.snd
  apply All.join
  · apply All.join
    · apply All.join
      · apply All.join
        · apply All.join
          · intro i
            exact AffRow.pure ((hu i).mono (by decide : 1 ≤ 2))
          · apply All.make
            intro i
            exact AffRow.pure (planar_param hz hu hv hb i)
        · apply All.real
          exact ((AffRow.pure ((hh.neg.mono (by decide : 1 ≤ 2)).add
              (low_param (w := w) ℓ r hx hb hy hv))).sub
            ((zeta_param hζ hκ.fst hx).add (zeta_param hζ' hκ.snd hu))).sub
            ((dot_state hζ hu).add (dot_input hζ' hν.fst.fst))
      · intro i
        exact hν i n 1
    · apply All.join
      · exact All.real ((AffRow.pure hl.1).add (hμ.fst.scalar n 1))
      · apply All.join
        · exact All.real ((AffRow.pure hl.2.1).add (hμ.snd.fst.scalar n 1))
        · intro j
          exact (AffRow.pure (hl.2.2 j)).add (hμ.snd.snd j n 1)
  · apply All.join
    · intro i
      exact (hc i).1.add (hκ.fst i n 1)
    · intro i
      exact (hc i).2.add (hκ.snd i n 1)

/-- The actual field (A.6) in real vector coordinates. -/
def flattened (ℓ : ℕ) (r : Fin (d+1)) (a : ℕ)
    (w : Vec (nInputs d ℓ)) (x : Vec (nStates d ℓ)) :=
  spaceC d ℓ (system (matrices d ℓ a) r ((controlC d ℓ).symm w) ((spaceC d ℓ).symm x))

theorem compile (ℓ : ℕ) (r : Fin (d+1)) :
    ∃ c, Target.Implements (beforeLast d ℓ)
      (fun e => Unbounded (matrices d ℓ e) r) c ∧ Target.ByTemplate c ∧
      ∃ b, 0 < b ∧ Target.CompiledDrift c b (flattened ℓ r) :=
  Flat.compile (F := fun e => system (matrices d ℓ e) r) (spaceC d ℓ) (controlC d ℓ)
    (fun _ => transfer _ _) (rows_ok ℓ r)

end GC.Test.Height
