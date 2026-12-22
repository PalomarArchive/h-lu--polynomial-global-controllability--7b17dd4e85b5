module

public import Bridge.Lower
public import Bridge.Upper

/-! Theorem 1.3, frozen v1.1.0. Two general classifications and two in
one fixed positive dimension. Every failure set is restricted to valid
descriptions. The last part uses the absolutely continuous trajectory definition. -/
noncomputable section

@[expose] public section
namespace GC.Target
open Arithmetic Denumerable Test

theorem general_complete : general := by
  obtain ⟨⟨hf,ht⟩,_⟩ := lower_bounds
  exact ⟨classify valid_codes free_upper hf,classify valid_codes timed_upper ht⟩

/-- The same compiler witnesses all the restricted lower bounds. The
constant dimension is chosen before the input index or a time convention. -/
theorem fixed_complete :
    ∃ (d ℓ : ℕ) (t : Template), FollowsPaper d ℓ t ∧
      Implements (Height.beforeLast d ℓ) Total (instantiate t) ∧
      fixed (Height.beforeLast d ℓ) := by
  obtain ⟨d,ℓ,t,htab,h⟩ := total_reduction
  obtain ⟨_,hf,ht⟩ := hard_both h
  exact ⟨d,ℓ,t,htab,h,
    classify (valid_drifts _) (restricted_free_upper _) hf,
    classify (valid_drifts _) (restricted_timed_upper _) ht⟩

theorem theorem_1_3_proved : theorem_1_3 := by
  obtain ⟨d,ℓ,_,_,_,h⟩ := fixed_complete
  exact ⟨general_complete,Height.beforeLast d ℓ,h⟩

/-- Choose the common dimension only once, so even the eight separately
named statements below use exactly the same scalar-input syntax. -/
def dStar := Classical.choose fixed_complete
def lStar := Classical.choose (Classical.choose_spec fixed_complete)
abbrev kStar : ℕ := Height.beforeLast dStar lStar
abbrev dimension := kStar + 1
def templateStar := Classical.choose (Classical.choose_spec (Classical.choose_spec fixed_complete))

def reduction := instantiate templateStar

theorem template_spec : FollowsPaper dStar lStar templateStar :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec fixed_complete))).1

theorem reduction_spec : Implements kStar Total reduction :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec fixed_complete))).2.1

theorem dimension_pos : 0 < dimension := Nat.succ_pos _
theorem at_dimension : fixed kStar :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec fixed_complete))).2.2

theorem template_length : templateStar.length = dimension := by
  have h := (reduction_spec.2 0).1
  rw [driftOK,reduction,instantiate,ofNat_encode] at h
  simpa only [driftAt,List.length_map] using h.1

theorem reduction_decode (e : ℕ) :
    ofNat Drift (reduction e) = driftAt templateStar e :=
  ofNat_encode _

theorem reduction_formula :
    ∃ (r : Fin (dStar+1)) (tail b : ℕ), r.val = 1 ∧ 0 < b ∧
      (∀ e j, GC.Quad.Triangular (Codes.matrices dStar lStar (Codes.pinCode tail e) j)) ∧
      GC.Quad.Realizes Prefix (fun e => Codes.matrices dStar lStar (Codes.pinCode tail e)) r ∧
      ∀ e u x, restricted kStar (reduction e) u x =
        (b:ℝ) • rotate (Height.flattened lStar r (Codes.pinCode tail e)) x +
          u • Pi.single (Fin.last kStar) 1 := by
  obtain ⟨_,_,_,r,tail,b,hr,hb,hA,h,he⟩ := template_spec
  refine ⟨r,tail,b,hr,hb,hA,h,fun e u x => ?_⟩
  rw [restricted,lastSystem,reduction_decode,he]

theorem dimension_formula :
    dimension = 9*(dStar+1)+lStar+4 + ((6*(dStar+1)+lStar+3+1)/2)*2 + 1 :=
  Height.scalar_dimension _ _

section
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def FreeAC (F : U → E → E) := ∀ p q, ∃ T ≥ 0, Trajectory F p T q
def TimedAC (F : U → E → E) := ∀ p q, ∀ T > 0, Trajectory F p T q

theorem ac_congr {F : U → E → E}
    (h : ∀ p q T, Reach F p T q ↔ Trajectory F p T q) :
    (Global F ↔ FreeAC F) ∧ (Prescribed F ↔ TimedAC F) :=
  ⟨forall_congr' fun p => forall_congr' fun q => exists_congr fun t =>
    and_congr_right fun _ => h p q t, forall_congr' fun p => forall_congr' fun q =>
    forall_congr' fun t => forall_congr' fun _ => h p q t⟩
end

theorem change_on_valid {ok P Q : ℕ → Prop} (h : classification ok P)
    (e : ∀ n, ok n → (P n ↔ Q n)) : classification ok Q := by
  have he : (fun n => ok n ∧ P n) = fun n => ok n ∧ Q n :=
    funext fun n => propext (and_congr_right (e n))
  have hn : (fun n => ok n ∧ ¬P n) = fun n => ok n ∧ ¬Q n :=
    funext fun n => propext (and_congr_right fun hn => not_congr (e n hn))
  rwa [classification,← he,← hn]

def generalField (e : ℕ) := field (ofNat System e)
def scalarField (e : ℕ) := restricted kStar e

theorem scalar_form (e : ℕ) (h : driftOK dimension e) :
    ∃ g : Vec dimension → Vec dimension,
      (∀ i, ZPoly dimension 2 (fun x => g x i)) ∧
      ∀ u x, scalarField e u x = g x + u • Pi.single (Fin.last kStar) 1 :=
  ⟨drift dimension (ofNat Drift e),decode_drift h,fun _ _ => rfl⟩

/-- Formulation using globally absolutely continuous trajectories solving
the equations a.e. on [0,T], with a finite real-valued word of controls. -/
theorem theorem_1_3_AC :
    classification inputOK (fun e => FreeAC (generalField e)) ∧
    classification inputOK (fun e => TimedAC (generalField e)) ∧
    classification (driftOK dimension) (fun e => FreeAC (scalarField e)) ∧
    classification (driftOK dimension) (fun e => TimedAC (scalarField e)) := by
  refine ⟨change_on_valid general_complete.1 ?_,change_on_valid general_complete.2 ?_,
    change_on_valid at_dimension.1 ?_,change_on_valid at_dimension.2 ?_⟩
  · exact fun e _ => (ac_congr (general_trajectory (ofNat System e))).1
  · exact fun e _ => (ac_congr (general_trajectory (ofNat System e))).2
  · exact fun _ h => (ac_congr (restricted_trajectory h)).1
  · exact fun _ h => (ac_congr (restricted_trajectory h)).2

theorem general_free_pi2 :
    Complete Pi2 (fun e => inputOK e ∧ FreeAC (generalField e)) := theorem_1_3_AC.1.1
theorem general_free_failure_sigma2 :
    Complete Sigma2 (fun e => inputOK e ∧ ¬FreeAC (generalField e)) := theorem_1_3_AC.1.2
theorem general_timed_pi2 :
    Complete Pi2 (fun e => inputOK e ∧ TimedAC (generalField e)) := theorem_1_3_AC.2.1.1
theorem general_timed_failure_sigma2 :
    Complete Sigma2 (fun e => inputOK e ∧ ¬TimedAC (generalField e)) := theorem_1_3_AC.2.1.2
theorem scalar_free_pi2 :
    Complete Pi2 (fun e => driftOK dimension e ∧ FreeAC (scalarField e)) :=
  theorem_1_3_AC.2.2.1.1
theorem scalar_free_failure_sigma2 :
    Complete Sigma2 (fun e => driftOK dimension e ∧ ¬FreeAC (scalarField e)) :=
  theorem_1_3_AC.2.2.1.2
theorem scalar_timed_pi2 :
    Complete Pi2 (fun e => driftOK dimension e ∧ TimedAC (scalarField e)) :=
  theorem_1_3_AC.2.2.2.1
theorem scalar_timed_failure_sigma2 :
    Complete Sigma2 (fun e => driftOK dimension e ∧ ¬TimedAC (scalarField e)) :=
  theorem_1_3_AC.2.2.2.2

end GC.Target
