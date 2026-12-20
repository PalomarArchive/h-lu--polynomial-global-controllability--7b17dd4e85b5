module

public import Bridge.Verifier

/-! Direct guarantees at a single radius, without any assumption about
other radii. Also state the two rank conclusions on the actual domains. -/
@[expose] public section
noncomputable section
namespace GC
open Target Denumerable

section
variable {U E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : U → E → E} {p q : E} {u : ℝ → U} {w : Word U} {a T : ℝ}

theorem Plays.zero_iff (h : Plays u a w) : duration w = 0 ↔ w = [] := by
  cases w with
  | nil => exact iff_of_true rfl rfl
  | cons z w =>
    have hp := add_pos_of_pos_of_nonneg h.1 h.2.2.nonneg
    exact iff_of_false hp.ne' (by simp)

theorem Trajectory.nonneg (h : Trajectory F p T q) : 0 ≤ T := by
  obtain ⟨_,_,_,rfl,hu,_⟩ := h
  exact hu.nonneg

theorem trajectory_zero_iff [Nonempty U] (h : ∀ v, Continuous (F v)) :
    Trajectory F p 0 q ↔ p = q := by
  constructor
  · rintro ⟨_,_,_,_,_,h₁,h₂,_⟩
    exact h₁.symm.trans h₂
  · rintro rfl
    exact (Reach.refl F p).trajectory h
end

namespace Cert

def Regular {n m : ℕ} (F : Vec m → Vec n → Vec n) (p q : Vec n) :=
  ∃ k : ℕ, 0 < k ∧ ∃ a : Params (Vec m) k,
    Run F p (List.ofFn a) q ∧ Function.Surjective (fderiv ℝ (endpoint F p) a)

theorem regular {s : System} (hn : 0 < s.1) {p q : Vec s.1}
    (h : Cross (field s) p q) : Regular (field s) p q := by
  obtain ⟨k,a,ha,hr⟩ := (field_joint s).rank h
  refine ⟨k,?_,a,ha,hr⟩
  rcases Nat.eq_zero_or_pos k with rfl|hp
  · let i : Fin s.1 := ⟨0,hn⟩
    obtain ⟨v,hv⟩ := hr (Pi.single i 1)
    have eq : v = 0 := funext fun i => Fin.elim0 i
    rw [eq,map_zero] at hv
    have hv' := congrFun hv i
    simp at hv'
  · exact hp

theorem ordinary_rank {s : System} (hs : valid s) (h : Global (field s)) (p q : Vec s.1) :
    Regular (field s) p q := regular hs.1 (h.cross p q)

theorem clock_rank {s : System} (h : Prescribed (field s)) (p q : Vec s.1)
    {t : ℝ} (ht : 0 < t) :
    Regular (field (tick s)) (stamp 0 p) (stamp t q) :=
  regular (Nat.succ_pos _) (timed_cross h p q ht)

def Covers {U : Type} {n : ℕ} (F : U → Vec n → Vec n) (b : Bool) (j : ℕ) :=
  if b then ∀ p q T, ((p,q),T) ∈ Boxes.timed n j → Trajectory F p T q
  else ∀ p q, (p,q) ∈ Boxes.ordinary n j → ∃ T ≥ 0, Trajectory F p T q

theorem generalTest_covers {b : Bool} {e j a : ℕ} (hb : generalTest b (e,j,a) = true) :
    Covers (field (ofNat System e)) b j := by
  cases b
  · have hc : freeCheck (e,j,a) := of_decide_eq_true hb
    intro p q hmem
    obtain ⟨T,ht,hr⟩ := ordinary_sound hc hmem
    exact ⟨T,ht,(general_trajectory _ _ _ _).mp hr⟩
  · have hc : timeCheck (e,j,a) := of_decide_eq_true hb
    intro p q T hmem
    exact (general_trajectory _ _ _ _).mp (timed_sound hc hmem)

theorem covers_embed {k e j : ℕ} {b : Bool} (he : driftOK (k+1) e)
    (hc : Covers (field (ofNat System (includeCode k e))) b j) :
    Covers (restricted k e) b j := by
  rw [includeCode,ofNat_encode] at hc
  have lift (p q : Vec (k+1)) (T : ℝ)
      (ht : Trajectory (field (embed k (ofNat Drift e))) p T q) :
      Trajectory (restricted k e) p T q :=
    (restricted_trajectory he _ _ _).mp
      ((embed_reach _ _ _ _).mp ((general_trajectory _ _ _ _).mpr ht))
  cases b
  · intro p q hmem
    obtain ⟨T,ht,hr⟩ := hc p q hmem
    exact ⟨T,ht,lift p q T hr⟩
  · exact fun p q T hmem => lift p q T (hc p q T hmem)

theorem general_box {b : Bool} {e j a : ℕ}
    (h : accept generalValid (generalTest b) (e,j,a) = true) :
    inputOK e ∧ Covers (field (ofNat System e)) b j := by
  obtain ⟨hv,hb⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true hv,generalTest_covers hb⟩

theorem scalar_box {k : ℕ} {b : Bool} {e j a : ℕ}
    (h : accept (scalarValid k) (scalarTest k b) (e,j,a) = true) :
    driftOK (k+1) e ∧ Covers (restricted k e) b j := by
  obtain ⟨hv,hb⟩ := Bool.and_eq_true_iff.mp h
  have he : driftOK (k+1) e := of_decide_eq_true hv
  exact ⟨he,covers_embed he (generalTest_covers hb)⟩

end Cert
end GC
