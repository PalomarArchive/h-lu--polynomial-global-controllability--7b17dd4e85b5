module

public import Bridge.Rank
import FixedPointTheorems.brouwer

/-! From strict affine tracking on a closed cube to an exact transfer. -/
@[expose] public section
noncomputable section
open Set Filter Metric Function
open scoped Topology
namespace GC
variable {n k : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [FiniteDimensional ℝ U] {F : U → Vec n → Vec n} {p q : Vec n} {ρ : ℝ}

/-- At a single parameter, with actual existence throughout the word. -/
def Tracks (F : U → Vec n → Vec n) (p q : Vec n) (ρ : ℝ) (v : Params U k) (w : Vec n) :=
  ∃ y, Run F p (List.ofFn v) y ∧ ‖y - q - ρ • w‖ < ρ

theorem JointAnalytic.tracks_open (hf : JointAnalytic F) (p q : Vec n) (ρ : ℝ) :
    IsOpen {a : Params U k × Vec n | Tracks F p q ρ a.1 a.2} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨v,w⟩ ⟨y,hr,he⟩
  have ey : endpoint F p v = y := hr.finish_eq hf.fixed
  obtain ⟨df,hg⟩ := hf.word hr
  have cont : ContinuousAt (fun a : Params U k × Vec n =>
      ‖endpoint F p a.1 - q - ρ • a.2‖) (v,w) :=
    (((df.continuousAt.comp (continuousAt_fst (p := (v,w)))).sub (continuousAt_const (y := q))).sub
      (continuousAt_snd.const_smul ρ)).norm
  have lt := cont.eventually_lt (continuousAt_const (y := ρ)) (by simpa only [ey] using he)
  filter_upwards [lt,(continuousAt_fst (p := (v,w))).tendsto.eventually hg] with a ha hg' using ⟨_,hg',ha⟩

/-- Return the actual parameter, retaining any duration constraints
imposed by the family. -/
theorem JointAnalytic.brouwer_parameter (hf : JointAnalytic F) (hρ : 0 < ρ)
    {W : Vec n → Params U k} (hW : Continuous W)
    (ht : ∀ w, ‖w‖ ≤ 1 → Tracks F p q ρ (W w) w) :
    ∃ w, ‖w‖ ≤ 1 ∧ Run F p (List.ofFn (W w)) q := by
  let S := closedBall (0 : Vec n) 1
  let g := fun w => endpoint F p (W w)
  have hS (w : Vec n) (hw : w ∈ S) :
      Run F p (List.ofFn (W w)) (g w) ∧ ‖g w - q - ρ • w‖ < ρ := by
    obtain ⟨y,hr,he⟩ := ht w (by simpa [S,mem_closedBall] using hw)
    have eg : g w = y := hr.finish_eq hf.fixed
    rw [eg]
    exact ⟨hr,he⟩
  have hg : ContinuousOn g S := fun w hw =>
    (((hf.word (hS w hw).1).1.continuousAt).comp hW.continuousAt).continuousWithinAt
  let b := fun w => w - ρ⁻¹ • (g w - q)
  have hb : ContinuousOn b S :=
    continuousOn_id.sub ((hg.sub (continuousOn_const (c := q))).const_smul ρ⁻¹)
  have hm : MapsTo b S S := by
    intro w hw
    have e : b w = -(ρ⁻¹ • (g w - q - ρ • w)) := by
      simp [b,smul_sub,inv_smul_smul₀ hρ.ne']
    rw [mem_closedBall, dist_zero_right, e, norm_neg,norm_smul,Real.norm_eq_abs,abs_inv,
      abs_of_pos hρ]
    exact ((inv_mul_lt_iff₀ hρ).mpr (by simpa only [mul_one] using (hS w hw).2)).le
  let B : C(S,S) := ⟨fun w => ⟨b w,hm w.property⟩,hb.domRestrict.subtype_mk _⟩
  obtain ⟨w,hw⟩ := brouwer_fixed_point S (convex_closedBall _ _) (isCompact_closedBall _ _)
    ⟨0,mem_closedBall_self zero_le_one⟩ B
  have hfix : (w.val - ρ⁻¹ • (g w - q)) = w.val := congrArg Subtype.val hw
  have hz : ρ⁻¹ • (g w - q) = 0 := sub_eq_self.mp hfix
  have eq := sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (inv_ne_zero hρ.ne'))
  exact ⟨w, mem_closedBall_zero_iff.mp w.property, eq ▸ (hS w w.property).1⟩

theorem JointAnalytic.brouwer (hf : JointAnalytic F) (hρ : 0 < ρ)
    {W : Vec n → Params U k} (hW : Continuous W)
    (ht : ∀ w, ‖w‖ ≤ 1 → Tracks F p q ρ (W w) w) : ∃ v, Run F p v q := by
  obtain ⟨_,_,hr⟩ := hf.brouwer_parameter hρ hW ht
  exact ⟨_,hr⟩
end GC
