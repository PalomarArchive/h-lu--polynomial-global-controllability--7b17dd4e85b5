import Bridge.Classification
import Bridge.Search
import Bridge.Verifier
import Bridge.DriftSyntax

/-! Direct program semantics for the reductions. For each Π⁰₂ problem
one pair of terminating programs serves both time conventions and both
polarities. Each general output is the syntax embedding of the scalar
output. The four decision matrices are primitive recursive Booleans. -/
noncomputable section
namespace GC.Target
open Arithmetic Nat.Partrec Cert

def Represents (A : Prop) (e : ℕ) : Prop :=
  driftOK dimension e ∧ inputOK (includeCode kStar e) ∧
  (A ↔ FreeAC (scalarField e)) ∧ (A ↔ TimedAC (scalarField e)) ∧
  (A ↔ FreeAC (generalField (includeCode kStar e))) ∧
  (A ↔ TimedAC (generalField (includeCode kStar e)))

theorem reduction_correct (i : ℕ) : Represents (Total i) (reduction i) := by
  obtain ⟨hv,hf,ht⟩ := reduction_spec.cases i
  have hs := ac_congr (restricted_trajectory hv)
  have hg := ac_congr (general_trajectory (Denumerable.ofNat System
    (includeCode kStar (reduction i))))
  exact ⟨hv,include_valid hv,hf.trans hs.1,ht.trans hs.2,
    (hf.trans (include_free _ _).symm).trans hg.1,
    (ht.trans (include_timed _ _).symm).trans hg.2⟩

/-- This is the sole fixed parameter of compilePair. The state
dimension can be recovered by counting the rows of the decoded table. -/
def tableIndex : ℕ := Encodable.encode templateStar

theorem pair_eq (i : ℕ) : compilePair tableIndex i =
    (reduction i,includeCode kStar (reduction i)) := by
  rw [tableIndex,compilePair_eq,template_length]
  rfl

theorem pair_spec (i : ℕ) :
    (compilePair tableIndex i).2 = includeCode kStar (compilePair tableIndex i).1 ∧
    Represents (Total i) (compilePair tableIndex i).1 := by
  rw [pair_eq]
  exact ⟨rfl,reduction_correct i⟩

/-- The same primitive recursive compiler applies to any decision
program. No semantic test is performed while building the two systems. -/
theorem search_spec {a : ℕ} {R : Relation} (h : Decides (Denumerable.ofNat Code a) R)
    (e : ℕ) :
    (compileSearch tableIndex (a,e)).2 = includeCode kStar (compileSearch tableIndex (a,e)).1 ∧
    Represents (∀ i, ∃ j, R (e,i,j)) (compileSearch tableIndex (a,e)).1 := by
  rw [← machine_iff h]
  exact pair_spec (machine a e)

theorem uniform_reductions (P : ℕ → Prop) (hp : Pi2 P) :
    ∃ a, ∀ e, (compileSearch tableIndex (a,e)).2 =
      includeCode kStar (compileSearch tableIndex (a,e)).1 ∧
      Represents (P e) (compileSearch tableIndex (a,e)).1 := by
  obtain ⟨a,ha⟩ := machine_complete hp
  exact ⟨a,fun e => by rw [ha]; exact pair_spec _⟩

theorem programs_of_computable {f : ℕ → ℕ} (hf : Computable f) :
    ∃ c : Code, ∀ i, c.eval i = Part.some (f i) := by
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hf)
  exact ⟨c,fun i => congrFun hc i⟩

theorem total_programs :
    Primrec reduction ∧ Primrec (fun i => includeCode kStar (reduction i)) ∧
    ∃ c g : Code, ∀ i, c.eval i = Part.some (reduction i) ∧
      g.eval i = Part.some (includeCode kStar (reduction i)) ∧ Represents (Total i) (reduction i) := by
  have hs := reduction_spec.1
  have hg := (include_prim kStar).comp hs
  obtain ⟨c,hc⟩ := programs_of_computable hs.to_comp
  obtain ⟨g,hg'⟩ := programs_of_computable hg.to_comp
  exact ⟨hs,hg,c,g,fun i => ⟨hc i,hg' i,reduction_correct i⟩⟩

theorem simultaneous_programs (P : ℕ → Prop) (hp : Pi2 P) :
    ∃ c g : Code, ∀ i, ∃ e : ℕ, c.eval i = Part.some e ∧
      g.eval i = Part.some (includeCode kStar e) ∧ Represents (P i) e := by
  obtain ⟨a,ha⟩ := uniform_reductions P hp
  have h : Primrec (fun e => compileSearch tableIndex (a,e)) :=
    compileSearch_pr.comp (Primrec.const _) ((Primrec.const _).pair Primrec.id)
  obtain ⟨c,hc⟩ := programs_of_computable (Primrec.fst.comp h).to_comp
  obtain ⟨g,hg⟩ := programs_of_computable (Primrec.snd.comp h).to_comp
  exact ⟨c,g,fun e => ⟨_,hc e,(hg e).trans (congrArg Part.some (ha e).1),(ha e).2⟩⟩

theorem simultaneous_failure_programs (P : ℕ → Prop) (hp : Sigma2 P) :
    ∃ c g : Code, ∀ i, ∃ e : ℕ, c.eval i = Part.some e ∧
      g.eval i = Part.some (includeCode kStar e) ∧
      driftOK dimension e ∧ inputOK (includeCode kStar e) ∧
      (P i ↔ ¬FreeAC (scalarField e)) ∧ (P i ↔ ¬TimedAC (scalarField e)) ∧
      (P i ↔ ¬FreeAC (generalField (includeCode kStar e))) ∧
      (P i ↔ ¬TimedAC (generalField (includeCode kStar e))) := by
  obtain ⟨c,g,h⟩ := simultaneous_programs (fun i => ¬P i) hp
  refine ⟨c,g,fun i => ?_⟩
  obtain ⟨e,hc,hg,hs,hv,h₁,h₂,h₃,h₄⟩ := h i
  exact ⟨e,hc,hg,hs,hv,by simpa using not_congr h₁,by simpa using not_congr h₂,
    by simpa using not_congr h₃,by simpa using not_congr h₄⟩

theorem scalar_polynomial (e : ℕ) (h : driftOK dimension e) :
    ∃ g : Fin dimension → ZForm dimension, (∀ i, (g i).totalDegree ≤ 2) ∧
      ∀ u x, scalarField e u x = (fun i => MvPolynomial.aeval x (g i)) +
        u • Pi.single (Fin.last kStar) 1 :=
  (scalar_syntax _).mp ⟨e,h,rfl⟩

theorem verifies_ac {v : ℕ → Bool} {b : Query → Bool} {ok P Q : ℕ → Prop}
    (h : Verifies v b ok P) (e : ∀ i, ok i → (P i ↔ Q i)) : Verifies v b ok Q := by
  refine ⟨h.1,h.2.1,fun i => ?_⟩
  exact ⟨(and_congr_right (e i)).symm.trans (h.2.2 i).1,
    (and_congr_right (fun hi => not_congr (e i hi))).symm.trans (h.2.2 i).2⟩

theorem verifier_specs :
    Verifies generalValid (generalTest false) inputOK (fun e => FreeAC (generalField e)) ∧
    Verifies generalValid (generalTest true) inputOK (fun e => TimedAC (generalField e)) ∧
    Verifies (scalarValid kStar) (scalarTest kStar false) (driftOK dimension)
      (fun e => FreeAC (scalarField e)) ∧
    Verifies (scalarValid kStar) (scalarTest kStar true) (driftOK dimension)
      (fun e => TimedAC (scalarField e)) := by
  refine ⟨verifies_ac general_free_spec ?_,verifies_ac general_timed_spec ?_,
    verifies_ac (scalar_free_spec _) ?_,verifies_ac (scalar_timed_spec _) ?_⟩
  · exact fun e _ => (ac_congr (general_trajectory (Denumerable.ofNat System e))).1
  · exact fun e _ => (ac_congr (general_trajectory (Denumerable.ofNat System e))).2
  · exact fun _ h => (ac_congr (restricted_trajectory h)).1
  · exact fun _ h => (ac_congr (restricted_trajectory h)).2

end GC.Target
