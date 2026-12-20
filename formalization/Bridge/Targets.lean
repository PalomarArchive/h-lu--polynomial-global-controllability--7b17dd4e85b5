module

public import Bridge.Boxes
public import Bridge.Codes

/-! Code-level targets for Theorem 1.3. Both formats use lists of
monomials per row. Repeated indices represent nonnegative exponents.
Only valid descriptions belong to either side of a classification. -/
@[expose] public section
noncomputable section
open Denumerable
namespace GC.Target
open Arithmetic

abbrev Term := ℤ × ℕ × List ℕ × List ℕ
abbrev System := ℕ × ℕ × List (List Term)
abbrev ZTerm := ℤ × List ℕ
abbrev Drift := List (List ZTerm)

def valid (s : System) :=
  0 < s.1 ∧ 0 < s.2.1 ∧ s.2.2.length = s.1 ∧
    ∀ row ∈ s.2.2, ∀ t ∈ row, 0 < t.2.1 ∧
      (∀ i ∈ t.2.2.1, i < s.1) ∧ ∀ i ∈ t.2.2.2, i < s.2.1

def validDrift (n : ℕ) (s : Drift) :=
  s.length = n ∧ ∀ row ∈ s, ∀ t ∈ row, t.2.length ≤ 2 ∧ ∀ i ∈ t.2, i < n

private theorem list_pred {X Y : Type} [Primcodable X] [Primcodable Y]
    {f : X → List Y} {p : X → Y → Prop} (hf : Primrec f)
    (hp : PrimrecPred (fun z : X × Y => p z.1 z.2)) :
    PrimrecPred (fun x => ∀ y ∈ f x, p x y) := by
  classical
  obtain ⟨D,h⟩ := hp
  have ha := Primrec.list_all hf h.to₂
  apply (Primrec.eq.comp ha (Primrec.const true)).of_eq
  simp [List.all_eq_true]

theorem valid_rec : PrimrecPred valid := by
  have hn : Primrec (fun z : System => z.1) := Primrec.fst
  have hm : Primrec (fun z : System => z.2.1) := Primrec.fst.comp Primrec.snd
  have hr : Primrec (fun z : System => z.2.2) := Primrec.snd.comp Primrec.snd
  unfold valid
  refine (Primrec.nat_lt.comp (Primrec.const 0) hn).and
    ((Primrec.nat_lt.comp (Primrec.const 0) hm).and
    ((Primrec.eq.comp (Primrec.list_length.comp hr) hn).and ?_))
  apply list_pred hr
  apply list_pred Primrec.snd
  refine (Primrec.nat_lt.comp (Primrec.const 0)
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).and ?_
  have hv : Primrec (fun z : (System × List Term) × Term => z.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact (list_pred (Primrec.fst.comp hv) (Primrec.nat_lt.comp Primrec.snd
    (hn.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))).and
    (list_pred (Primrec.snd.comp hv) (Primrec.nat_lt.comp Primrec.snd
      (hm.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))

theorem drift_rec (n : ℕ) : PrimrecPred (validDrift n) := by
  unfold validDrift
  refine (Primrec.eq.comp Primrec.list_length (Primrec.const n)).and ?_
  apply list_pred Primrec.id
  apply list_pred Primrec.snd
  have hv : Primrec (fun z : (Drift × List ZTerm) × ZTerm => z.2.2) :=
    Primrec.snd.comp Primrec.snd
  exact (Primrec.nat_le.comp (Primrec.list_length.comp hv) (Primrec.const 2)).and
    (list_pred hv (Primrec.nat_lt.comp Primrec.snd (Primrec.const n)))

def inputOK (e : ℕ) := valid (ofNat System e)
def driftOK (n e : ℕ) := validDrift n (ofNat Drift e)

theorem valid_codes : ComputablePred inputOK := (valid_rec.comp (Primrec.ofNat System)).computablePred
theorem valid_drifts (n : ℕ) : ComputablePred (driftOK n) :=
  ((drift_rec n).comp (Primrec.ofNat Drift)).computablePred

def factors {n : ℕ} (x : Vec n) (l : List ℕ) :=
  (l.map fun i => if hi : i < n then x ⟨i,hi⟩ else 0).prod

def field (s : System) (u : Vec s.2.1) (x : Vec s.1) : Vec s.1 :=
  fun i => ((s.2.2.getD i.val []).map fun t =>
    (t.1 : ℝ) / t.2.1 * factors x t.2.2.1 * factors u t.2.2.2).sum

def value {n : ℕ} (x : Vec n) (t : ZTerm) : ℝ := (t.1:ℝ) * factors x t.2

def drift (n : ℕ) (s : Drift) (x : Vec n) : Vec n :=
  fun i => ((s.getD i.val []).map (value x)).sum

def restricted (k e : ℕ) := lastSystem (drift (k+1) (ofNat Drift e))

def classification (ok P : ℕ → Prop) :=
  Complete Pi2 (fun e => ok e ∧ P e) ∧
  Complete Sigma2 (fun e => ok e ∧ ¬P e)

def general :=
  classification inputOK (fun e => Global (field (ofNat System e))) ∧
  classification inputOK (fun e => Prescribed (field (ofNat System e)))

def fixed (k : ℕ) :=
  classification (driftOK (k+1)) (fun e => Global (restricted k e)) ∧
  classification (driftOK (k+1)) (fun e => Prescribed (restricted k e))

/-- Statement only. The single positive dimension k+1 works for all four sets. -/
def theorem_1_3 := general ∧ ∃ k, fixed k

end GC.Target
