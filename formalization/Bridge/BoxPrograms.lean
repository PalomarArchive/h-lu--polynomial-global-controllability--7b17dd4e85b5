import Bridge.Programs
import Bridge.BoxTest

/-! Explicit semantics for the two total decision programs of each pair of
upper bounds. Every program always returns 0 or 1. The input convention
is exactly the one used by the lower-bound search compiler. -/
noncomputable section
namespace GC.Target
open Arithmetic Nat.Partrec Cert Denumerable

theorem box_verifier_specs (k : ℕ) :
    Verifies generalValid (boxTest false) inputOK (fun e => FreeAC (generalField e)) ∧
    Verifies generalValid (boxTest true) inputOK (fun e => TimedAC (generalField e)) ∧
    Verifies (scalarValid k) (scalarBoxTest k false) (driftOK (k+1))
      (fun e => FreeAC (restricted k e)) ∧
    Verifies (scalarValid k) (scalarBoxTest k true) (driftOK (k+1))
      (fun e => TimedAC (restricted k e)) := by
  obtain ⟨a,b,c,d⟩ := box_specs k
  exact ⟨verifies_ac a (fun _ _ => (ac_congr (general_trajectory _)).1),
    verifies_ac b (fun _ _ => (ac_congr (general_trajectory _)).2),
    verifies_ac c (fun _ h => (ac_congr (restricted_trajectory h)).1),
    verifies_ac d (fun _ h => (ac_congr (restricted_trajectory h)).2)⟩

def ReturnsBit (c : Code) (b : Query → Bool) :=
  ∀ e j a, c.eval (Nat.pair e (Nat.pair j a)) =
    Part.some (bif b (e,j,a) then 0 else 1)

theorem bit_program {b : Query → Bool} (h : Primrec b) : ∃ c : Code, ReturnsBit c b := by
  let g := fun n : ℕ => bif b (n.unpair.1,n.unpair.2.unpair) then 0 else 1
  have hg : Computable g :=
    (h.to_comp.comp ((Computable.fst.comp Computable.unpair).pair
      (Computable.unpair.comp (Computable.snd.comp Computable.unpair)))).cond
      (Computable.const _) (Computable.const _)
  obtain ⟨c,hc⟩ := programs_of_computable hg
  refine ⟨c,fun e j a => ?_⟩
  rw [hc]
  simp [g]

theorem ReturnsBit.decides {c : Code} {b : Query → Bool} (h : ReturnsBit c b) :
    Decides c (fun z => b z = true) := by
  refine fun e j a => ⟨_,h e j a,?_⟩
  cases he : b (e,j,a) <;> simp [he]

theorem ReturnsBit.zero {c : Code} {b : Query → Bool} (h : ReturnsBit c b)
    (e j a : ℕ) :
    c.eval (Nat.pair e (Nat.pair j a)) = Part.some 0 ↔ b (e,j,a) = true := by
  rw [h]
  cases b (e,j,a) <;> simp

/-- All inputs, even invalid systems and malformed certificates, receive a
bit. Search for a success at radius j halts exactly when some certificate
passes there. The two quantified equivalences are restricted to valid
codes on both sides of the classification. -/
def DecisionPrograms (v : ℕ → Bool) (b : Query → Bool) (ok P : ℕ → Prop) :=
  ∃ c d : Code, ReturnsBit c (accept v b) ∧ ReturnsBit d (reject v b) ∧
    ∀ e, (∀ j, ((search c e).eval j).Dom ↔ ∃ a, accept v b (e,j,a) = true) ∧
      ((ok e ∧ P e) ↔ ∀ j, ∃ a, c.eval (Nat.pair e (Nat.pair j a)) = Part.some 0) ∧
      ((ok e ∧ ¬P e) ↔ ∃ j, ∀ a, d.eval (Nat.pair e (Nat.pair j a)) = Part.some 0) ∧
      (let z := compileSearch tableIndex (Encodable.encode c,e)
       z.2 = includeCode kStar z.1 ∧ Represents (ok e ∧ P e) z.1)

theorem decision_programs {v : ℕ → Bool} {b : Query → Bool} {ok P : ℕ → Prop}
    (h : Verifies v b ok P) : DecisionPrograms v b ok P := by
  obtain ⟨c,hc⟩ := bit_program h.1
  obtain ⟨d,hd⟩ := bit_program h.2.1
  refine ⟨c,d,hc,hd,fun e => ⟨search_dom hc.decides e,?_,?_,?_⟩⟩
  · simp only [hc.zero,(h.2.2 e).1]
  · simp only [hd.zero,(h.2.2 e).2]
  · rw [(h.2.2 e).1]
    exact search_spec (a := Encodable.encode c) (R := fun z => accept v b z = true)
      (by rw [ofNat_encode]; exact hc.decides) e

theorem all_decision_programs :
    DecisionPrograms generalValid (boxTest false) inputOK (fun e => FreeAC (generalField e)) ∧
    DecisionPrograms generalValid (boxTest true) inputOK (fun e => TimedAC (generalField e)) ∧
    DecisionPrograms (scalarValid kStar) (scalarBoxTest kStar false) (driftOK dimension)
      (fun e => FreeAC (scalarField e)) ∧
    DecisionPrograms (scalarValid kStar) (scalarBoxTest kStar true) (driftOK dimension)
      (fun e => TimedAC (scalarField e)) := by
  obtain ⟨a,b,c,d⟩ := box_verifier_specs kStar
  exact ⟨decision_programs a,decision_programs b,decision_programs c,decision_programs d⟩

end GC.Target
