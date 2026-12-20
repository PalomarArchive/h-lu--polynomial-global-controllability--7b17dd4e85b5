module

public import Bridge.Upper

/-! Executable Boolean tests for natural-number inputs and certificates.
Every decision procedure is synthesized from finite list quantifiers and
the decidable arithmetic of integers and naturals. -/
@[expose] public section
namespace GC.Cert
open Target Denumerable

abbrev Query := ℕ × ℕ × ℕ

instance uses_dec (k : ℕ) (p : Pol) : Decidable (Pol.uses k p) := by
  unfold Pol.uses; infer_instance
instance checkAt_dec (k : ℕ) (u v : Vertex) (l : List Pol) : Decidable (checkAt k u v l) := by
  unfold checkAt; infer_instance
instance passes_dec {C T : Type} (P : C → T → List Pol) (D : CoverData C T) :
    Decidable (passes P D) := by
  unfold passes; infer_instance
instance freeCheck_dec (z : Query) : Decidable (freeCheck z) := by
  unfold freeCheck ordinaryTest certificate; infer_instance
instance timeCheck_dec (z : Query) : Decidable (timeCheck z) := by
  unfold timeCheck timedTest certificate; infer_instance
instance syntax_dec (e : ℕ) : Decidable (inputOK e) := by
  unfold inputOK valid; infer_instance
instance drift_dec (n e : ℕ) : Decidable (driftOK n e) := by
  unfold driftOK validDrift; infer_instance

def generalValid (e : ℕ) := decide (inputOK e)
def scalarValid (k e : ℕ) := decide (driftOK (k+1) e)
def generalTest (clocked : Bool) (z : Query) :=
  if clocked then decide (timeCheck z) else decide (freeCheck z)
def scalarTest (k : ℕ) (clocked : Bool) (z : Query) :=
  generalTest clocked (includeCode k z.1,z.2)

def accept (validB : ℕ → Bool) (test : Query → Bool) (z : Query) := validB z.1 && test z
def reject (validB : ℕ → Bool) (test : Query → Bool) (z : Query) := validB z.1 && !test z

/-- One failing radius suffices for failure. Invalid codes belong to
neither side, including when all tests would fail for other reasons. -/
def Verifies (v : ℕ → Bool) (b : Query → Bool) (ok P : ℕ → Prop) :=
  Primrec (accept v b) ∧ Primrec (reject v b) ∧
    ∀ e, ((ok e ∧ P e) ↔ ∀ j, ∃ a, accept v b (e,j,a) = true) ∧
         ((ok e ∧ ¬P e) ↔ ∃ j, ∀ a, reject v b (e,j,a) = true)

theorem verifies {v : ℕ → Bool} {b : Query → Bool} {ok P : ℕ → Prop}
    (hv : Primrec v) (hb : Primrec b) (ev : ∀ e, v e = true ↔ ok e)
    (eb : ∀ e, P e ↔ ∀ j, ∃ a, b (e,j,a) = true) : Verifies v b ok P := by
  refine ⟨(Primrec.dom_bool₂ Bool.and).comp (hv.comp Primrec.fst) hb,
    (Primrec.dom_bool₂ Bool.and).comp (hv.comp Primrec.fst) (Primrec.not.comp hb),?_⟩
  intro e
  rw [eb]
  simp only [accept,reject,Bool.and_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true,ev]
  constructor
  · constructor
    · rintro ⟨he,h⟩ j
      obtain ⟨a,ha⟩ := h j
      exact ⟨a,he,ha⟩
    · intro h
      obtain ⟨_,he,_⟩ := h 0
      exact ⟨he,fun j => (h j).imp fun _ ha => ha.2⟩
  · constructor
    · rintro ⟨he,h⟩
      push Not at h
      obtain ⟨j,hj⟩ := h
      exact ⟨j,fun a => ⟨he,by simpa using hj a⟩⟩
    · rintro ⟨j,hj⟩
      refine ⟨(hj 0).1,fun h => ?_⟩
      obtain ⟨a,ha⟩ := h j
      have := ha.symm.trans (hj a).2
      contradiction

theorem generalTest_pr (b : Bool) : Primrec (generalTest b) := by
  cases b
  · exact freeCheck_pr.decide
  · exact timeCheck_pr.decide

theorem scalarTest_pr (k : ℕ) (b : Bool) : Primrec (scalarTest k b) :=
  (generalTest_pr b).comp (((include_prim k).comp Primrec.fst).pair Primrec.snd)

theorem generalValid_pr : Primrec generalValid :=
  (show PrimrecPred inputOK from valid_rec.comp (Primrec.ofNat System)).decide

theorem scalarValid_pr (k : ℕ) : Primrec (scalarValid k) :=
  (show PrimrecPred (driftOK (k+1)) from (drift_rec _).comp (Primrec.ofNat Drift)).decide

theorem free_test (e : ℕ) : free e ↔ ∀ j, ∃ a, generalTest false (e,j,a) = true := by
  simp only [generalTest,Bool.false_eq_true,ite_false,decide_eq_true_eq]
  exact ordinary_iff _

theorem time_test (e : ℕ) : timed e ↔ ∀ j, ∃ a, generalTest true (e,j,a) = true := by
  simp only [generalTest,ite_true,decide_eq_true_eq]
  exact timed_iff _

theorem general_free_spec : Verifies generalValid (generalTest false) inputOK free :=
  verifies generalValid_pr (generalTest_pr _) (fun _ => decide_eq_true_iff) free_test

theorem general_timed_spec : Verifies generalValid (generalTest true) inputOK timed :=
  verifies generalValid_pr (generalTest_pr _) (fun _ => decide_eq_true_iff) time_test

theorem scalar_free_spec (k : ℕ) :
    Verifies (scalarValid k) (scalarTest k false) (driftOK (k+1)) (fun e => Global (restricted k e)) :=
  verifies (scalarValid_pr k) (scalarTest_pr _ _) (fun _ => decide_eq_true_iff) fun e =>
    (include_free k e).symm.trans (free_test _)

theorem scalar_timed_spec (k : ℕ) :
    Verifies (scalarValid k) (scalarTest k true) (driftOK (k+1)) (fun e => Prescribed (restricted k e)) :=
  verifies (scalarValid_pr k) (scalarTest_pr _ _) (fun _ => decide_eq_true_iff) fun e =>
    (include_timed k e).symm.trans (time_test _)

end GC.Cert
