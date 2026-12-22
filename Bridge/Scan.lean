module

public import Bridge.RefineWord

/-! A strict Euler scan in both directions. In the soundness direction both
adjacent numerical vertices are checked. In the completeness direction the
second vertex bound is bootstrapped before the local estimate is used. -/
@[expose] public section
noncomputable section
open Metric Real
open scoped NNReal
namespace GC.Cert
open Target
variable {s : System} {R : ℕ} {h t : ℝ} {x y z : Vec s.1} {l : Word (Vec s.2.1)}

def advance (s : System) (h : ℝ) (y : Vec s.1) (a : Vec s.2.1 × ℝ) :=
  y + h • a.2 • field s a.1 y
def endval (s : System) (h : ℝ) (y : Vec s.1) (l : Word (Vec s.2.1)) :=
  l.foldl (advance s h) y

def Scan (s : System) (R : ℕ) (h : ℝ) : Vec s.1 → Word (Vec s.2.1) → Prop
  | y, [] => ‖y‖ < (R:ℝ)-1
  | y, a :: l => ‖y‖ < (R:ℝ)-1 ∧ Ready R a ∧ Scan s R h (advance s h y a) l

theorem Scan.first (hc : Scan s R h y l) : ‖y‖ < (R:ℝ)-1 := by
  cases l with
  | nil => exact hc
  | cons _ _ => exact hc.1

def error (s : System) (R : ℕ) (h t : ℝ) :=
  Euler.err (cap s R) h (cap s R) t

private theorem small_step (hh : 0 < h)
    (he : error s R h (t + (l.length+1)*h) < 1) :
    error s R h (t+h) < 1 ∧ error s R h (t+h+l.length*h) < 1 := by
  have eq : t + (l.length+1)*h = t + h + l.length*h := by ring
  rw [eq] at he
  exact ⟨lt_of_le_of_lt (Euler.err_mono (by positivity) hh.le _
    (le_add_of_nonneg_right (by positivity))) he,he⟩

private theorem checked_step (hr : 1 < (R:ℝ)) (hh : 0 < h)
    {a : Vec s.2.1 × ℝ} (ha : Ready R a) (hy : ‖y‖ < (R:ℝ)-1)
    (hy' : ‖advance s h y a‖ < (R:ℝ)-1)
    (hd : dist x y ≤ error s R h t) (he : error s R h (t+h) < 1) :
    ∃ v, Segment (field s a.1) x (h*a.2) v ∧
      dist v (advance s h y a) ≤ error s R h (t+h) := by
  have hu : |a.2| ≤ R := by rw [abs_of_pos ha.1]; exact ha.2.1.le
  obtain ⟨hl,hB⟩ := scaled_bounds (s := s) ha.2.2.le hu
  obtain ⟨v,hv,hv'⟩ := Euler.step hr (by positivity) (by exact_mod_cast cap_pos s R)
    hh hl hB hy.le hy'.le hd he
  exact ⟨v,Segment.unscale ha.1 hv,hv'⟩

theorem Scan.sound (hr : 1 < (R:ℝ)) (hh : 0 < h)
    (hc : Scan s R h y l) (hd : dist x y ≤ error s R h t)
    (he : error s R h (t+l.length*h) < 1) :
    ∃ z, Run (field s) x (physical h l) z ∧
      dist z (endval s h y l) ≤ error s R h (t+l.length*h) := by
  induction l generalizing x y t with
  | nil => exact ⟨_,.nil x,by simpa [endval] using hd⟩
  | cons a l ih =>
    rw [List.length_cons,Nat.cast_succ] at he ⊢
    obtain ⟨hy,ha,hc⟩ := hc
    obtain ⟨he₁,he₂⟩ := small_step (l := l) hh he
    obtain ⟨v,hv,hv'⟩ := checked_step hr hh ha hy hc.first hd he₁
    obtain ⟨w,hw,hw'⟩ := ih hc hv' he₂
    rw [show t + (l.length+1)*h = t + h + l.length*h by ring]
    exact ⟨w,.cons (mul_pos hh ha.1) hv hw,hw'⟩

theorem scan_complete (hr : 1 < (R:ℝ)) (hh : 0 < h)
    (hb : (cap s R : ℝ) * h < 1) (hs : Safe (field s) R h x l z)
    (hd : dist x y ≤ error s R h t)
    (he : error s R h (t+l.length*h) < 1) :
    Scan s R h y l ∧ dist z (endval s h y l) ≤ error s R h (t+l.length*h) := by
  induction hs generalizing y t with
  | nil x hx =>
    simp only [List.length_nil,Nat.cast_zero,zero_mul,add_zero,Scan,endval,List.foldl_nil] at he ⊢
    have e := hd.trans_lt he
    rw [dist_comm,dist_eq_norm] at e
    exact ⟨by linarith [norm_le_norm_sub_add y x],hd⟩
  | @cons x v z a l hx ha hv _ ih =>
    rw [List.length_cons,Nat.cast_succ] at he ⊢
    obtain ⟨he₁,he₂⟩ := small_step (l := l) hh he
    have e : dist x y < 1 := hd.trans_lt ((Euler.err_mono (by positivity) hh.le
      (cap s R : ℝ≥0) (le_add_of_nonneg_right hh.le)).trans_lt he₁)
    rw [dist_comm,dist_eq_norm] at e
    have hy : ‖y‖ < (R:ℝ)-2 := by linarith [norm_le_norm_sub_add y x]
    have hn : ‖advance s h y a‖ < (R:ℝ)-1 := by
      have hu : |a.2| ≤ R := by rw [abs_of_pos ha.1]; exact ha.2.1.le
      have hB := (scaled_bounds (s := s) ha.2.2.le hu).2 y
        (mem_closedBall_zero_iff.mpr (by linarith))
      apply lt_of_le_of_lt (norm_add_le _ _)
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hh]
      linarith [mul_le_mul_of_nonneg_left hB hh.le]
    obtain ⟨v',hv',h'⟩ := checked_step hr hh ha (by linarith) hn hd he₁
    cases hv.unique ((field_joint s).fixed _) hv'
    obtain ⟨hc,hd'⟩ := ih h' he₂
    rw [show t + (l.length+1)*h = t + h + l.length*h by ring]
    exact ⟨⟨by linarith,ha,hc⟩,hd'⟩
end GC.Cert
