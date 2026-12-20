module

public import Bridge.PairBoxes
public import Bridge.Include

/-! The two primitive recursive verifiers and both Π⁰₂ upper bounds on
arbitrary polynomial codes. No validity assumption is needed here. -/
@[expose] public section
noncomputable section
open Denumerable
namespace GC.Cert
open Target Boxes

def ordinaryTest (s : System) (j d : ℕ) :=
  certificate s (sideP s.1 j 0) (sideP s.1 j 1) d

def timedTest (s : System) (j d : ℕ) :=
  certificate (tick s) (num 0 :: sideP s.1 j 0) (timeP s.1 j :: sideP s.1 j 1) d

def freeCheck (z : ℕ × ℕ × ℕ) := ordinaryTest (ofNat System z.1) z.2.1 z.2.2
def timeCheck (z : ℕ × ℕ × ℕ) := timedTest (ofNat System z.1) z.2.1 z.2.2

theorem freeCheck_pr : PrimrecPred freeCheck := by
  unfold freeCheck ordinaryTest
  fun_prop

theorem timeCheck_pr : PrimrecPred timeCheck := by
  unfold timeCheck timedTest
  fun_prop

variable {s : System} {p q : Vec s.1} {j d : ℕ} {t : ℝ}

theorem ordinary_sound (h : ordinaryTest s j d) (hx : (p,q) ∈ ordinary s.1 j) :
    ∃ T ≥ 0, Reach (field s) p T q := by
  obtain ⟨x,hx,hp,hq,_⟩ := realize_pair hx (u := 0) (by simp)
  obtain ⟨v,hv⟩ := cert_sound h hx (fun w => (read_side _ _ _ x w).trans hp)
    (fun w => (read_side _ _ _ x w).trans hq)
  exact ⟨duration v,hv.duration_nonneg,v,rfl,hv⟩

theorem ordinary_complete (h : Global (field s)) (j : ℕ) : ∃ d, ordinaryTest s j d :=
  cert_complete (read_side _ _ _) (read_side _ _ _) fun _ _ => h.cross _ _

theorem timed_sound (h : timedTest s j d) (hx : ((p,q),t) ∈ Boxes.timed s.1 j) :
    Reach (field s) p t q := by
  obtain ⟨u,hu,ht⟩ := clock_onto (j := j) hx.2
  obtain ⟨x,hx,hp,hq,he⟩ := realize_pair hx.1 hu
  apply stamped_iff.mp
  apply cert_sound h hx
  · intro w; rw [read_initial,hp]
  · intro w; rw [read_final,hq,he,ht]

theorem timed_complete (h : Prescribed (field s)) (j : ℕ) : ∃ d, timedTest s j d := by
  apply cert_complete (read_initial _ _) (read_final _ _)
  intro x hx
  exact timed_cross h _ _ ((mesh_pos j).trans_le (clock_mem j (hx _)).1)

theorem ordinary_iff (s : System) : Global (field s) ↔ ∀ j, ∃ d, ordinaryTest s j d := by
  refine ⟨ordinary_complete,?_⟩
  intro h p q
  obtain ⟨j,hj⟩ := exhaust_pair (p,q)
  obtain ⟨d,hd⟩ := h j
  exact ordinary_sound hd hj

theorem timed_iff (s : System) : Prescribed (field s) ↔ ∀ j, ∃ d, timedTest s j d := by
  refine ⟨timed_complete,?_⟩
  intro h p q t ht
  obtain ⟨j,hj⟩ := (exhaust_clock (p,q) t).mpr ht
  obtain ⟨d,hd⟩ := h j
  exact timed_sound hd hj

end GC.Cert

namespace GC.Target
open Cert Arithmetic

theorem free_upper : Pi2 free :=
  ⟨freeCheck,freeCheck_pr.computablePred,fun _ => Cert.ordinary_iff _⟩

theorem timed_upper : Pi2 timed :=
  ⟨timeCheck,timeCheck_pr.computablePred,fun _ => Cert.timed_iff _⟩

theorem restricted_free_upper (k : ℕ) : Pi2 (fun e => Global (restricted k e)) :=
  preimage free_upper (include_prim k).to_comp (include_free k)

theorem restricted_timed_upper (k : ℕ) : Pi2 (fun e => Prescribed (restricted k e)) :=
  preimage timed_upper (include_prim k).to_comp (include_timed k)

end GC.Target
