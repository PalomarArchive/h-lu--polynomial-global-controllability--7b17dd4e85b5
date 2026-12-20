module

public import Bridge.CompileScan

/-! A single natural number certifies a compact family of ordered pairs.
The verifier is a primitive recursive predicate on finite data. -/
@[expose] public section
open Denumerable
namespace GC.Cert
open Target

abbrev FamilyCode := ℕ × Script
abbrev StepCode := ℕ × ℕ
abbrev Data := CoverData FamilyCode StepCode

def paramsP (n : ℕ) := tab n fun i => Pol.var (2*i+1)
def program (s : System) (p q : PV) (c : FamilyCode) (t : StepCode) :=
  checks s p q (paramsP s.1) c.1 (scriptP s (paramsP s.1) c.2) t.1 t.2

noncomputable def certificate (s : System) (p q : PV) (d : ℕ) :=
  passes (program s p q) (ofNat Data d)

@[fun_prop] theorem paramsP_pr : Primrec paramsP := by unfold paramsP; fun_prop

@[fun_prop] theorem program_pr {X : Type} [Primcodable X] {s : X → System}
    {p q : X → PV} {c : X → FamilyCode} {t : X → StepCode}
    (hs : Primrec s) (hp : Primrec p) (hq : Primrec q) (hc : Primrec c) (ht : Primrec t) :
    Primrec (fun x => program (s x) (p x) (q x) (c x) (t x)) := by unfold program; fun_prop

@[fun_prop] theorem certificate_pr {X : Type} [Primcodable X] {s : X → System}
    {p q : X → PV} {d : X → ℕ} (hs : Primrec s) (hp : Primrec p) (hq : Primrec q)
    (hd : Primrec d) : PrimrecPred (fun x => certificate (s x) (p x) (q x) (d x)) := by
  unfold certificate
  apply passes_pr (by fun_prop)
  fun_prop

def takeVec (n : ℕ) (w : StreamR) : Vec n := fun i => w i.val
def extendVec {n : ℕ} (v : Vec n) : StreamR := fun i => if h : i < n then v ⟨i,h⟩ else 0

@[simp] theorem vec_params (n : ℕ) (x w : StreamR) :
    vec (mix x w) n (paramsP n) = takeVec n w := by
  funext i
  simp [paramsP,takeVec]

theorem take_mem {w : StreamR} (hw : w ∈ Cube) (n : ℕ) : ‖takeVec n w‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
    rw [Real.norm_eq_abs]; exact hw _

theorem extend_mem {n : ℕ} {v : Vec n} (hv : ‖v‖ ≤ 1) : extendVec v ∈ Cube := by
  intro i
  unfold extendVec
  split
  · rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ _).trans hv
  · simp

@[simp] theorem take_extend {n : ℕ} (v : Vec n) : takeVec n (extendVec v) = v := by
  funext i; simp [takeVec,extendVec]

theorem program_iff (s : System) (p q : PV) (c : FamilyCode) (x w : StreamR) :
    (∃ t, Signs (program s p q c t) (mix x w)) ↔
    Within (field s) (vec (mix x w) s.1 p) (vec (mix x w) s.1 q) c.1 c.2 (takeVec s.1 w) := by
  rw [Within,point_iff]
  simp only [Prod.exists,program,checks_iff,scriptP_eq,vec_params]

theorem certificate_iff (s : System) (p q : PV) :
    (∃ d, certificate s p q d) ↔ Nested (program s p q) := by
  rw [compact_test]
  exact ⟨fun ⟨d,h⟩ => ⟨_,h⟩, fun ⟨D,h⟩ =>
    ⟨Encodable.encode D,by rw [certificate,ofNat_encode]; exact h⟩⟩

theorem cert_complete {s : System} {p q : PV} {A B : StreamR → Vec s.1}
    (ha : ∀ x w, vec (mix x w) s.1 p = A x) (hb : ∀ x w, vec (mix x w) s.1 q = B x)
    (h : ∀ x ∈ Cube, Cross (field s) (A x) (B x)) : ∃ d, certificate s p q d := by
  apply (certificate_iff ..).mpr
  intro x hx
  obtain ⟨j,c,hc⟩ := has_script (field_joint _) (h x hx)
  refine ⟨(j,c),fun w hw => ?_⟩
  rw [program_iff,ha,hb]
  exact hc _ (take_mem hw _)

theorem cert_sound {s : System} {p q : PV} {d : ℕ} (h : certificate s p q d)
    {x : StreamR} (hx : x ∈ Cube) {a b : Vec s.1}
    (ha : ∀ w, vec (mix x w) s.1 p = a) (hb : ∀ w, vec (mix x w) s.1 q = b) :
    ∃ v, Run (field s) a v b := by
  obtain ⟨c,hc⟩ := (certificate_iff ..).mp ⟨d,h⟩ x hx
  apply script_sound (field_joint _) (c := c.2) (j := c.1)
  intro w hw
  have hh := (program_iff ..).mp (hc _ (extend_mem hw))
  rwa [ha,hb,take_extend] at hh

end GC.Cert
