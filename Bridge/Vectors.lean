module

public import Bridge.CompactTest
public import Bridge.EulerTest

/-! Variable-dimensional symbolic vectors, open norm tests and affine
controls. The executable data never include a function on the reals. -/
@[expose] public section
namespace GC.Cert
open Target Function

abbrev PV := List Pol
abbrev PA := PV × Pol

def tab (n : ℕ) (f : ℕ → Pol) : PV := (List.range n).map f
def atP (v : PV) (i : ℕ) : Pol := v.getD i []
def num (n : ℕ) := Pol.C (Fr.nat n)
def unitFrac (n : ℕ) := Pol.C (1,n)

noncomputable def vec (z : StreamR) (n : ℕ) (v : PV) : Vec n :=
  fun i => Pol.ev z (atP v i.val)
noncomputable def interpret (z : StreamR) (m : ℕ) (a : PA) :=
  (vec z m a.1,Pol.ev z a.2)

def inside (n : ℕ) (v : PV) (r : Pol) : List Pol :=
  r :: (List.range n).flatMap fun i => [Pol.sub r (atP v i),Pol.add r (atP v i)]

def affineP (n : ℕ) (w : PV) (a : Aff) :=
  Pol.add (Pol.C a.1) (Pol.sum (tab n fun i =>
    Pol.mul (atP w i) (Pol.C (a.2.getD i (Fr.nat 0)))))

def letterP (s : System) (w : PV) (a : Letter) : PA :=
  (tab s.2.1 fun i => affineP s.1 w (a.1.getD i (Fr.nat 0,[])),affineP s.1 w a.2)

def scriptP (s : System) (w : PV) (c : Script) := c.map (letterP s w)

section
variable {X : Type} [Primcodable X] {n : X → ℕ} {w : X → PV} {s : X → System}

@[fun_prop] theorem tab_pr {f : X → ℕ → Pol} (hn : Primrec n)
    (hf : Primrec (fun z : X × ℕ => f z.1 z.2)) : Primrec (fun x => tab (n x) (f x)) :=
  PR.map (Primrec.list_range.comp hn) hf

@[fun_prop] theorem atP_pr (hw : Primrec w) (hn : Primrec n) :
    Primrec (fun x => atP (w x) (n x)) := by unfold atP; fun_prop

@[fun_prop] theorem num_pr : Primrec num := by unfold num; fun_prop
@[fun_prop] theorem unitFrac_pr : Primrec unitFrac := by unfold unitFrac; fun_prop

@[fun_prop] theorem inside_pr {r : X → Pol} (hn : Primrec n) (hw : Primrec w) (hr : Primrec r) :
    Primrec (fun x => inside (n x) (w x) (r x)) := by unfold inside; fun_prop

@[fun_prop] theorem affineP_pr {a : X → Aff} (hn : Primrec n) (hw : Primrec w) (ha : Primrec a) :
    Primrec (fun x => affineP (n x) (w x) (a x)) := by unfold affineP; fun_prop

@[fun_prop] theorem letterP_pr {a : X → Letter} (hs : Primrec s) (hw : Primrec w) (ha : Primrec a) :
    Primrec (fun x => letterP (s x) (w x) (a x)) := by unfold letterP; fun_prop

@[fun_prop] theorem scriptP_pr {c : X → Script} (hs : Primrec s) (hw : Primrec w) (hc : Primrec c) :
    Primrec (fun x => scriptP (s x) (w x) (c x)) := by unfold scriptP; fun_prop
end

variable (z : StreamR) (n : ℕ)

theorem tab_eq (f : ℕ → Pol) : tab n f = List.ofFn (fun i : Fin n => f i.val) := by
  apply List.ext_getElem
  · simp [tab]
  · intros; simp [tab]

@[simp] theorem ev_num : Pol.ev z (num n) = n := by simp [num]
@[simp] theorem ev_unitFrac : Pol.ev z (unitFrac n) = mesh n := by simp [unitFrac,Fr.val,Fr.den,mesh]

@[simp] theorem vec_tab (f : ℕ → Pol) (i : Fin n) :
    vec z n (tab n f) i = Pol.ev z (f i.val) := by
  rw [vec,atP,tab_eq,get_at]

theorem signs_range (f : ℕ → List Pol) :
    Signs ((List.range n).flatMap f) z ↔ ∀ i : Fin n, Signs (f i.val) z := by
  simp only [signs_flatMap,List.mem_range]
  exact ⟨fun h i => h _ i.isLt,fun h i hi => h ⟨i,hi⟩⟩

@[simp] theorem inside_iff (v : PV) (r : Pol) :
    Signs (inside n v r) z ↔ ‖vec z n v‖ < Pol.ev z r := by
  rw [inside,signs_cons,signs_range]
  simp only [signs_cons,signs_nil,and_true,Pol.ev_sub,Pol.ev_add]
  by_cases h : 0 < Pol.ev z r
  · rw [pi_norm_lt_iff h,and_iff_right h]
    exact forall_congr' fun i => by
      rw [Real.norm_eq_abs,abs_lt,vec]
      constructor <;> intro hs <;> constructor <;> linarith
  · exact iff_of_false (fun he => h he.1) (fun he => h ((norm_nonneg _).trans_lt he))

@[simp] theorem ev_affineP (w : PV) (a : Aff) :
    Pol.ev z (affineP n w a) = lin a (vec z n w) := by
  simp [affineP,tab_eq,List.map_ofFn,List.sum_ofFn,lin,vec,Function.comp_def]

theorem interpret_letterP (s : System) (w : PV) (a : Letter) :
    interpret z s.2.1 (letterP s w a) = letter s.2.1 (vec z s.1 w) a := by
  apply Prod.ext
  · funext i
    simp [interpret,letterP,letter]
  · simp [interpret,letterP,letter]

@[simp] theorem scriptP_eq (s : System) (w : PV) (c : Script) :
    (scriptP s w c).map (interpret z s.2.1) = play s.2.1 c (vec z s.1 w) := by
  simp [scriptP,play,List.map_map,Function.comp_def,interpret_letterP]

end GC.Cert
