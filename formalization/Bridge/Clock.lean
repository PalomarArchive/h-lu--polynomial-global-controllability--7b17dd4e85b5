module

public import Bridge.AffineWord
public import Mathlib.Data.List.GetD

/-! The additional state is the elapsed time. Putting it first makes the
code translation commute even with the zero convention for a bad index.
The added coordinate is used only in the upper-bound verifier. -/
@[expose] public section
namespace GC.Cert
open Target Filter Set
open scoped Topology

def shift (a : Term) : Term := (a.1,a.2.1,a.2.2.1.map (fun i => i+1),a.2.2.2)
abbrev tick (s : System) : System :=
  (s.1+1,s.2.1,[(1,1,[],[])] :: s.2.2.map (List.map shift))

@[fun_prop] theorem shift_pr : Primrec shift := by unfold shift; fun_prop
@[fun_prop] theorem tick_pr : Primrec tick := by unfold tick; fun_prop

noncomputable section
variable {s : System} {n : ℕ} {d t T : ℝ} {p q : Vec s.1} {u : Vec s.2.1}

def stamp (t : ℝ) (x : Vec n) : Vec (n+1) := Fin.cons (α := fun _ => ℝ) t x
def base (x : Vec (n+1)) : Vec n := fun i => x i.succ
@[simp] theorem stamp_zero (t : ℝ) (x : Vec n) : stamp t x 0 = t := Fin.cons_zero ..
@[simp] theorem stamp_succ (t : ℝ) (x : Vec n) (i : Fin n) : stamp t x i.succ = x i :=
  Fin.cons_succ ..
@[simp] theorem base_stamp (t : ℝ) (x : Vec n) : base (stamp t x) = x := by funext i; simp [base]
@[simp] theorem stamp_base (x : Vec (n+1)) : stamp (x 0) (base x) = x :=
  Fin.cons_self_tail x

theorem factors_shift (x : Vec (n+1)) (l : List ℕ) :
    factors x (l.map fun i => i+1) = factors (base x) l := by
  rw [factors,List.map_map,factors]
  congr 2
  funext i
  by_cases h : i < n
  · simp [h,base]
  · simp [h]

theorem tick_first (s : System) (u : Vec s.2.1) (x : Vec (s.1+1)) :
    field (tick s) u x 0 = 1 := by
  simp [field,tick,factors]

theorem tick_succ (s : System) (u : Vec s.2.1) (x : Vec (s.1+1)) (i : Fin s.1) :
    field (tick s) u x i.succ = field s u (base x) i := by
  simp only [field,tick,Fin.val_succ,List.getD_cons_succ]
  rw [show (s.2.2.map (List.map shift)).getD i.val [] =
      (s.2.2.getD i.val []).map shift from List.getD_map _ [] (List.map shift)]
  simp [List.map_map,Function.comp_def,shift,factors_shift]

theorem tick_lift (t : ℝ) (h : Segment (field s u) p d q) :
    Segment (field (tick s) u) (stamp t p) d (stamp (t+d) q) := by
  obtain ⟨hd,γ,rfl,rfl,hγ⟩ := h
  refine ⟨hd,fun a => stamp (t+a) (γ a),by simp,rfl,?_⟩
  intro a ha
  apply hasDerivWithinAt_pi.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [stamp_zero,tick_first]
    exact ((hasDerivAt_id' a).const_add t).hasDerivWithinAt
  · simp only [stamp_succ,tick_succ,base_stamp]
    exact hasDerivWithinAt_pi.mp (hγ a ha) j

theorem tick_project {x y : Vec (s.1+1)} (h : Segment (field (tick s) u) x d y) :
    Segment (field s u) (base x) d (base y) ∧ y 0 = x 0 + d := by
  obtain ⟨hd,γ,rfl,rfl,hγ⟩ := h
  refine ⟨⟨hd,fun a => base (γ a),rfl,rfl,?_⟩,?_⟩
  · intro a ha
    apply hasDerivWithinAt_pi.mpr
    intro i
    rw [← tick_succ]
    exact hasDerivWithinAt_pi.mp (hγ a ha) i.succ
  · have h₁ : Solves (fun _ : ℝ => 1) d (fun a => γ a 0) := by
      intro a ha
      simpa only [tick_first] using hasDerivWithinAt_pi.mp (hγ a ha) 0
    have h₂ : Solves (fun _ : ℝ => 1) d (fun a => γ 0 0 + a) :=
      fun a _ => ((hasDerivAt_id' a).const_add _).hasDerivWithinAt
    exact Solves.unique contDiff_const h₁ h₂ (by simp) ⟨hd,le_rfl⟩

theorem tick_run {v : Word (Vec s.2.1)} (h : Run (field s) p v q) (t : ℝ) :
    Run (field (tick s)) (stamp t p) v (stamp (t+duration v) q) := by
  induction h generalizing t with
  | nil => simp only [duration,add_zero]; exact .nil _
  | cons hd hs _ ih =>
    rw [duration,← add_assoc]
    exact .cons hd (tick_lift t hs) (ih _)

theorem run_project {v : Word (Vec s.2.1)} {x y : Vec (s.1+1)}
    (h : Run (field (tick s)) x v y) :
    Run (field s) (base x) v (base y) ∧ y 0 = x 0 + duration v := by
  induction h with
  | nil => exact ⟨.nil _,by simp [duration]⟩
  | cons hd hs _ ih =>
    obtain ⟨hp,he⟩ := tick_project hs
    exact ⟨.cons hd hp ih.1,by rw [ih.2,he,duration,add_assoc]⟩

theorem stamped_iff :
    (∃ v, Run (field (tick s)) (stamp 0 p) v (stamp T q)) ↔ Reach (field s) p T q := by
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨hp,he⟩ := run_project h
    simp at hp he
    exact ⟨v,he.symm,hp⟩
  · rintro ⟨v,rfl,h⟩
    exact ⟨v,by simpa using tick_run h 0⟩

/-- The open time slab forces full joint rank in space and time. -/
theorem timed_cross (h : Prescribed (field s)) (p q : Vec s.1) (hT : 0 < T) :
    Cross (field (tick s)) (stamp 0 p) (stamp T q) := by
  let a := stamp (T/2) p
  have ha : a 0 ∈ Ioo 0 T := by simp only [a,stamp_zero,mem_Ioo]; constructor <;> linarith
  have ht : ∀ᶠ y : Vec (s.1+1) in 𝓝 a, y 0 ∈ Ioo 0 T :=
    (continuous_apply 0).tendsto a |>.eventually (isOpen_Ioo.mem_nhds ha)
  refine ⟨a,?_⟩
  filter_upwards [ht] with y hy
  obtain ⟨v,hv,hv'⟩ := h p (base y) (y 0) hy.1
  obtain ⟨w,hw,hw'⟩ := h (base y) q (T-y 0) (sub_pos.mpr hy.2)
  exact ⟨⟨v,by simpa [hv] using tick_run hv' 0⟩,
    w,by simpa [hw] using tick_run hw' (y 0)⟩

end
end GC.Cert
