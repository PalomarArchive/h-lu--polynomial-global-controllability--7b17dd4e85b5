module

public import Bridge.RationalCover
public import Bridge.Partition
public import Bridge.Verifier
import all Bridge.AC

/-! Keep the word and its piece count when passing to the absolutely
continuous trajectory. In particular the real parameters of a hit may
be unknown, but the finite family containing them is in the certificate. -/
@[expose] public section
open Set MeasureTheory
namespace GC
section
variable {U E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : U → E → E} {p q : E} {T : ℝ} {w : Word U}

def WordTrajectory (F : U → E → E) (x : E) (v : Word U) (t : ℝ) (y : E) :=
  duration v = t ∧ ∃ (u : ℝ → U) (γ : ℝ → E), Plays u 0 v ∧ γ 0 = x ∧ γ t = y ∧
    AbsolutelyContinuousOnInterval γ 0 t ∧
    ∀ᵐ a : ℝ ∂volume.restrict (Icc 0 t), HasDerivAt γ (F (u a) (γ a)) a

theorem Run.wordTrajectory [Nonempty U] (h : Run F p w q)
    (hc : ∀ v, Continuous (F v)) (ht : duration w = T) : WordTrajectory F p w T q := by
  subst T
  obtain ⟨u,x,K,hu,hp,hq,hl,hd⟩ := extend_word hc h 0
  rw [zero_add] at hq hl hd
  rw [← uIcc_of_le hu.nonneg] at hl
  exact ⟨rfl,u,x,hu,hp,hq,hl.absolutelyContinuousOnInterval,
    (ae_restrict_iff' measurableSet_Icc).mpr hd⟩

theorem WordTrajectory.run [CompleteSpace E] (h : WordTrajectory F p w T q)
    (hc : ∀ v, Continuous (F v)) : Run F p w q := by
  obtain ⟨rfl,u,γ,hu,rfl,rfl,hac,hd⟩ := h
  have he : AEFlow F u γ 0 (duration w) := (ae_restrict_iff' measurableSet_Icc).mp hd
  simpa only [zero_add] using
    hu.run hc (γ := γ) (by rwa [zero_add]) (by rwa [zero_add])

theorem WordTrajectory.steers (h : WordTrajectory F p w T q) : Frozen.Steers F p T q := by
  obtain ⟨ht,u,γ,hu,hp,hq,hac,hd⟩ := h
  exact (Frozen.steers_iff _ _ _ _).mpr
    ⟨w,u,γ,ht,hu,hp,hq,hac,(ae_restrict_iff' measurableSet_Icc).mp hd⟩

theorem WordTrajectory.map_input {V : Type*} {G : V → E → E} (g : U → V)
    (e : ∀ u x, F u x = G (g u) x) (h : WordTrajectory F p w T q) :
    WordTrajectory G p (w.map fun z => (g z.1,z.2)) T q := by
  obtain ⟨ht,u,γ,hu,hp,hq,ha,hd⟩ := h
  have lift {a : ℝ} {v : Word U} (hv : Plays u a v) :
      duration (v.map fun z => (g z.1,z.2)) = duration v ∧
        Plays (g ∘ u) a (v.map fun z => (g z.1,z.2)) := by
    induction v generalizing a with
    | nil => exact ⟨rfl,trivial⟩
    | cons z v ih =>
      rcases z with ⟨x,r⟩
      obtain ⟨hr,hx,hw⟩ := hv
      obtain ⟨he,hp⟩ := ih hw
      exact ⟨congrArg (r + ·) he,hr,fun t ht => congrArg g (hx t ht),hp⟩
  refine ⟨(lift hu).1.trans ht,g ∘ u,γ,(lift hu).2,hp,hq,ha,?_⟩
  filter_upwards [hd] with a h
  rw [e] at h
  exact h

end

namespace Cert
open Target Boxes Denumerable
variable {s : System} {d j : ℕ} {T : ℝ} {p q : Vec s.1}

/-- A computable uniform upper bound on the number of pieces for the
entire box. Summing all listed lengths suffices. -/
def pieces (d : ℕ) := ((families d).map fun c => c.2.length).sum

theorem pieces_pr : Primrec pieces := by
  unfold pieces
  have hf := families_pr
  fun_prop

theorem pieces_bound {c : FamilyCode} (h : c ∈ families d) : c.2.length ≤ pieces d := by
  unfold pieces
  exact List.le_sum_of_mem (List.mem_map_of_mem (f := fun c : FamilyCode => c.2.length) h)

noncomputable section

theorem CoverUsing.hit {S : Set FamilyCode} {K : Set (PairSpace s.1)}
    (h : CoverUsing s K S) (hn : 0 < s.1) {z : PairSpace s.1} (hz : z ∈ K) :
    ∃ c ∈ S, 0 < c.2.length ∧
      ∃ w : Vec s.1, ‖w‖ ≤ 1 ∧ Run (field s) z.1 (play s.2.1 c.2 w) z.2 := by
  obtain ⟨L,hl,hk⟩ := h
  obtain ⟨a,ha,hi⟩ := mem_iUnion₂.mp (hk hz)
  obtain ⟨h₁,h₂⟩ := hl a ha
  exact ⟨a.2.2,h₂,supported_nonempty hn h₁,
    family_hit (supported_zero h₁ (interior_subset hi))⟩

/-- A common interface for free and prescribed time. The parameter
dimension r is n or n+1. The map g reads an input, either by identity
or by passing from a singleton vector to its real coordinate. -/
def FromList {U : Type} {n m : ℕ} (d r : ℕ) (g : Vec m → U) (F : U → Vec n → Vec n)
    (p : Vec n) (T : ℝ) (q : Vec n) :=
  ∃ c ∈ families d, 0 < c.2.length ∧ c.2.length ≤ pieces d ∧
    ∃ w : Vec r, ‖w‖ ≤ 1 ∧
      WordTrajectory F p ((play m c.2 w).map fun a => (g a.1,a.2)) T q

theorem FromList.steers {U : Type} {n m r : ℕ} {F : U → Vec n → Vec n}
    {g : Vec m → U} {x y : Vec n} (h : FromList d r g F x T y) :
    ∃ v, 0 < v.length ∧ v.length ≤ pieces d ∧ WordTrajectory F x v T y ∧ Frozen.Steers F x T y := by
  obtain ⟨c,_,hp,hb,w,_,h⟩ := h
  exact ⟨_,by simpa [play] using hp,by simpa [play] using hb,h,h.steers⟩

variable {U : Type} {G : U → Vec s.1 → Vec s.1} (g : Vec s.2.1 → U)
  (e : ∀ u x, field s u x = G (g u) x)
include e in
theorem ordinary_words (h : ordinaryTest s j d) (hn : 0 < s.1)
    (hz : (p,q) ∈ ordinary s.1 j) :
    ∃ t ≥ 0, FromList d s.1 g G p t q := by
  have hc := (ordinary_using s j _).mp ⟨d,h,uses_own d⟩
  obtain ⟨c,hc,hp,w,hw,hr⟩ := hc.hit hn hz
  refine ⟨_,hr.duration_nonneg,c,hc,hp,pieces_bound hc,w,hw,?_⟩
  exact WordTrajectory.map_input g e (hr.wordTrajectory
    (fun _ => (field_paths s).smooth.continuous.comp (continuous_id.prodMk continuous_const)) rfl)

include e in
theorem timed_words (h : timedTest s j d) (hz : ((p,q),T) ∈ Boxes.timed s.1 j) :
    FromList d (s.1+1) g G p T q := by
  have hc := (timed_using s j _).mp ⟨d,h,uses_own d⟩
  have hz' : (stamp 0 p,stamp T q) ∈ timeSlice s.1 j := ⟨_,hz,rfl⟩
  obtain ⟨c,hc,hp,w,hw,hr⟩ := hc.hit (Nat.succ_pos _) hz'
  obtain ⟨h₁,h₂⟩ := run_project hr
  simp only [stamp_zero,base_stamp,zero_add] at h₁ h₂
  refine ⟨c,hc,hp,pieces_bound hc,w,hw,?_⟩
  exact WordTrajectory.map_input g e (h₁.wordTrajectory
    (fun _ => (field_paths s).smooth.continuous.comp (continuous_id.prodMk continuous_const)) h₂.symm)

/-- These statements refer to the general certificate format of
Section 4, before adjoining the optional one-piece rule. -/
def CoversWith {U : Type} {n m : ℕ} (b : Bool) (j d : ℕ)
    (g : Vec m → U) (F : U → Vec n → Vec n) :=
  if b then ∀ p q t, ((p,q),t) ∈ Boxes.timed n j → FromList d (n+1) g F p t q
  else ∀ p q, (p,q) ∈ ordinary n j → ∃ t ≥ 0, FromList d n g F p t q

theorem general_words {b : Bool} {a : ℕ}
    (h : accept generalValid (generalTest b) (a,j,d) = true) :
    inputOK a ∧ CoversWith b j d id (field (ofNat System a)) := by
  obtain ⟨hv,hb⟩ := Bool.and_eq_true_iff.mp h
  have ha : inputOK a := of_decide_eq_true hv
  refine ⟨ha,?_⟩
  cases b
  · have hc : freeCheck (a,j,d) := of_decide_eq_true hb
    exact fun _ _ hz => ordinary_words id (fun _ _ => rfl) hc ha.1 hz
  · have hc : timeCheck (a,j,d) := of_decide_eq_true hb
    exact fun _ _ _ hz => timed_words id (fun _ _ => rfl) hc hz

theorem scalar_words {k a : ℕ} {b : Bool}
    (h : accept (scalarValid k) (scalarTest k b) (a,j,d) = true) :
    driftOK (k+1) a ∧ CoversWith b j d (fun u : Vec 1 => u 0) (restricted k a) := by
  obtain ⟨hv,hb⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨of_decide_eq_true hv,?_⟩
  let E := embed k (ofNat Drift a)
  have eq : ∀ (u : Vec 1) x, field E u x = restricted k a (u 0) x := embed_field _
  cases b
  · have hc : freeCheck (includeCode k a,j,d) := of_decide_eq_true hb
    simp only [freeCheck,includeCode,ofNat_encode] at hc
    exact fun _ _ hz => ordinary_words (s := E) (fun u : Vec 1 => u 0) eq hc (Nat.succ_pos _) hz
  · have hc : timeCheck (includeCode k a,j,d) := of_decide_eq_true hb
    simp only [timeCheck,includeCode,ofNat_encode] at hc
    exact fun _ _ _ hz => timed_words (s := E) (fun u : Vec 1 => u 0) eq hc hz

end
end Cert
end GC
