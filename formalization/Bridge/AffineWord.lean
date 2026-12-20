module

public import Bridge.RationalSlice

/-! A dimension-independent enumeration of affine words. Lists are read
with zero padding. Only the requested coordinates are used, so arbitrary
codes give continuous families of the right type. -/
@[expose] public section
noncomputable section
open Function
namespace GC.Cert
variable {n m k : ℕ}

abbrev Aff := Fr × List Fr
abbrev Letter := List Aff × Aff
abbrev Script := List Letter

def lin (a : Aff) (w : Vec n) :=
  Fr.val a.1 + ∑ i, w i * Fr.val (a.2.getD i.val (Fr.nat 0))

def letter (m : ℕ) (w : Vec n) (a : Letter) : Vec m × ℝ :=
  (fun i => lin (a.1.getD i.val (Fr.nat 0,[])) w, lin a.2 w)

def play (m : ℕ) (c : Script) (w : Vec n) := c.map (letter m w)

def pack (c : FCoeff n m k) : Script :=
  List.ofFn fun i => (List.ofFn fun j => ((c.1 i).1 j, List.ofFn fun t => (c.2 t i).1 j),
    ((c.1 i).2, List.ofFn fun t => (c.2 t i).2))

@[simp] theorem get_at {X : Type*} {f : Fin n → X} (i : Fin n) (x : X) :
    (List.ofFn f).getD i.val x = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),List.getElem_ofFn]
  rfl

theorem play_pack (c : FCoeff n m k) (w : Vec n) :
    play m (pack c) w = List.ofFn (affine (readCoeff c) w) := by
  rw [play,pack,List.map_ofFn]
  congr 1
  funext i
  apply Prod.ext
  · funext j
    simp [comp_apply,letter,lin,affine,readCoeff,readParams,Pi.map,
      Finset.sum_apply,Prod.fst_sum]
  · simp [comp_apply,letter,lin,affine,readCoeff,readParams,Pi.map,
      Finset.sum_apply,Prod.snd_sum]

def Within (F : Vec m → Vec n → Vec n) (p q : Vec n) (j : ℕ) (c : Script) (w : Vec n) :=
  ∃ y, Run F p (play m c w) y ∧ ‖y - q - mesh j • w‖ < mesh j

variable {F : Vec m → Vec n → Vec n} {p q : Vec n}

theorem has_script (hf : JointAnalytic F) (hc : Cross F p q) :
    ∃ j c, ∀ w, ‖w‖ ≤ 1 → Within F p q j c w := by
  obtain ⟨j,k,c,h⟩ := rational_slice hf hc
  exact ⟨j,pack c,fun w hw => by rw [Within,play_pack]; exact h w hw⟩

theorem script_sound (hf : JointAnalytic F) {j : ℕ} {c : Script}
    (h : ∀ w, ‖w‖ ≤ 1 → Within F p q j c w) : ∃ v, Run F p v q := by
  let W : Vec n → Params (Vec m) c.length := fun w i => letter m w (c.get i)
  have hw : Continuous W := by
    unfold W letter lin
    fun_prop
  apply hf.brouwer (mesh_pos j) hw
  intro w hle
  have he : List.ofFn (W w) = play m c w := by
    unfold W play
    rw [List.ofFn_comp' c.get (letter m w),List.ofFn_get]
  rw [Tracks,he]
  exact h w hle

theorem field_joint (s : Target.System) : JointAnalytic (Target.field s) :=
  Target.field_analytic s

end GC.Cert
