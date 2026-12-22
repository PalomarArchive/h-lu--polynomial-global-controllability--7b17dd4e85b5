module

public import Bridge.PR
public import Bridge.Expansion

/-! Finite integer programs for the coefficients of the reduction.
All dimensions, monomials and instruction sequences are fixed before e.
The evaluator is primitive recursive jointly in the table and e. -/
@[expose] public section
namespace GC.Target
open Test.Codes

abbrev Instruction := ℕ × ℤ
abbrev Formula := List Instruction
abbrev MonomialPlan := Formula × List ℕ
abbrev RowPlan := List MonomialPlan
abbrev Template := List RowPlan

namespace Formula

/-- The six instructions push a constant, push the negated input, add,
multiply, take absolute value, or take a maximum of natural numbers.
Using zero for a missing operand makes the evaluator total on all lists. -/
def step (e : ℕ) (s : List ℤ) (op : Instruction) : List ℤ :=
  if op.1 = 0 then op.2 :: s
  else if op.1 = 1 then (-(e:ℤ)) :: s
  else if op.1 = 2 then (s.getD 1 0 + s.getD 0 0) :: s.tail.tail
  else if op.1 = 3 then (s.getD 1 0 * s.getD 0 0) :: s.tail.tail
  else if op.1 = 4 then ((s.getD 0 0).natAbs:ℤ) :: s.tail
  else (max (s.getD 1 0).toNat (s.getD 0 0).toNat:ℕ) :: s.tail.tail

def run (p : Formula) (e : ℕ) : ℤ := (p.foldl (step e) []).getD 0 0

def Emits (p : Formula) (f : ℕ → ℤ) :=
  ∀ e s, p.foldl (step e) s = f e :: s

variable {f g : ℕ → ℤ} {p q : Formula}

theorem Emits.correct (hp : Emits p f) (e : ℕ) : run p e = f e := by
  rw [run,hp]; rfl

def num (a : ℤ) : Formula := [(0,a)]
def index : Formula := [(1,0)]
def add (p q : Formula) : Formula := p ++ q ++ [(2,0)]
def mul (p q : Formula) : Formula := p ++ q ++ [(3,0)]
def abs (p : Formula) : Formula := p ++ [(4,0)]
def maximum (p q : Formula) : Formula := p ++ q ++ [(5,0)]

theorem literal (a : ℤ) : Emits (num a) (fun _ => a) := fun _ _ => rfl
theorem negative_index : Emits index (fun e => -(e:ℤ)) := fun _ _ => rfl

theorem Emits.add (hp : Emits p f) (hq : Emits q g) :
    Emits (Formula.add p q) (fun e => f e + g e) := by
  intro e s
  rw [Formula.add,List.foldl_append,List.foldl_append,hp,hq]
  rfl

theorem Emits.mul (hp : Emits p f) (hq : Emits q g) :
    Emits (Formula.mul p q) (fun e => f e * g e) := by
  intro e s
  rw [Formula.mul,List.foldl_append,List.foldl_append,hp,hq]
  rfl

theorem Emits.abs (hp : Emits p f) :
    Emits (Formula.abs p) (fun e => ((f e).natAbs:ℤ)) := by
  intro e s
  rw [Formula.abs,List.foldl_append,hp]
  rfl

theorem Emits.maximum {a b : ℕ → ℕ} (hp : Emits p (fun e => (a e:ℤ)))
    (hq : Emits q (fun e => (b e:ℤ))) :
    Emits (Formula.maximum p q) (fun e => (max (a e) (b e):ℕ)) := by
  intro e s
  rw [Formula.maximum,List.foldl_append,List.foldl_append,hp,hq]
  simp [step]

section
variable {X : Type} [Primcodable X] {e : X → ℕ}
attribute [local fun_prop] Primrec.list_tail

@[local fun_prop] theorem natural_max {a b : X → ℕ} (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => max (a x) (b x)) := Primrec.nat_max.comp ha hb

@[fun_prop] theorem step_pr {s : X → List ℤ} {op : X → Instruction}
    (he : Primrec e) (hs : Primrec s) (ho : Primrec op) :
    Primrec (fun x => step (e x) (s x) (op x)) := by
  unfold step
  fun_prop

@[fun_prop] theorem run_pr {p : X → Formula} (hp : Primrec p) (he : Primrec e) :
    Primrec (fun x => run (p x) (e x)) := by
  unfold run
  fun_prop

end
end Formula

def rowAt (p : RowPlan) (e : ℕ) : List ZTerm :=
  p.map fun t => (Formula.run t.1 e,t.2)

def driftAt (t : Template) (e : ℕ) : Drift := t.map (fun p => rowAt p e)

def instantiate (t : Template) (e : ℕ) : ℕ := Encodable.encode (driftAt t e)

theorem instantiate_pr : Primrec₂ instantiate := by
  change Primrec (fun z : Template × ℕ => instantiate z.1 z.2)
  unfold instantiate driftAt rowAt
  fun_prop

def ReadyPlan (r : RowPlan) := ∀ t ∈ r, ∃ f, Formula.Emits t.1 f
def ReadyTemplate (t : Template) := ∀ r ∈ t, ReadyPlan r

/-- These two witnesses connect an arbitrary matrix compiler to a finite
table for the family in which only the first entry is specialized. -/
def ByTemplate (c : ℕ → ℕ) :=
  ∀ tail, ∃ t, ReadyTemplate t ∧ ∀ e, instantiate t e = c (pinCode tail e)

def Basic (c : ℕ → ℤ) := Primrec c ∧ ∀ tail, ∃ p, Formula.Emits p (fun e => c (pinCode tail e))

namespace Basic
variable {c d : ℕ → ℤ}

theorem const (a : ℤ) : Basic (fun _ => a) :=
  ⟨Primrec.const _,fun _ => ⟨_,Formula.literal a⟩⟩

theorem entry {I : Type} [Encodable I] (i : I) : Basic (fun a => read a i) := by
  refine ⟨PR.read i,fun tail => ?_⟩
  by_cases h : Encodable.encode i = 0
  · simp only [read_pin_zero h]
    exact ⟨_,Formula.negative_index⟩
  · simp only [read_pin_const h]
    exact ⟨_,Formula.literal _⟩

theorem add (hc : Basic c) (hd : Basic d) : Basic (fun a => c a + d a) := by
  refine ⟨PR.add hc.1 hd.1,fun tail => ?_⟩
  obtain ⟨p,hp⟩ := hc.2 tail
  obtain ⟨q,hq⟩ := hd.2 tail
  exact ⟨_,hp.add hq⟩

theorem mul (hc : Basic c) (hd : Basic d) : Basic (fun a => c a * d a) := by
  refine ⟨PR.mul hc.1 hd.1,fun tail => ?_⟩
  obtain ⟨p,hp⟩ := hc.2 tail
  obtain ⟨q,hq⟩ := hd.2 tail
  exact ⟨_,hp.mul hq⟩

theorem abs (hc : Basic c) : Basic (fun a => ((c a).natAbs:ℤ)) := by
  refine ⟨Primrec.int_natCast.comp (Primrec.int_natAbs.comp hc.1),fun tail => ?_⟩
  obtain ⟨p,hp⟩ := hc.2 tail
  exact ⟨_,hp.abs⟩

theorem maximum {a b : ℕ → ℕ} (ha : Basic (fun x => (a x:ℤ)))
    (hb : Basic (fun x => (b x:ℤ))) : Basic (fun x => (max (a x) (b x):ℕ)) := by
  have ha' : Primrec a := by simpa using Primrec.int_toNat.comp ha.1
  have hb' : Primrec b := by simpa using Primrec.int_toNat.comp hb.1
  refine ⟨Primrec.int_natCast.comp (Primrec.nat_max.comp ha' hb'),fun tail => ?_⟩
  obtain ⟨p,hp⟩ := ha.2 tail
  obtain ⟨q,hq⟩ := hb.2 tail
  exact ⟨_,hp.maximum hq⟩

theorem sum {I : Type} [Fintype I] {u : I → ℕ → ℤ} (h : ∀ i, Basic (u i)) :
    Basic (fun a => ∑ i, u i a) := by
  classical
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih => simpa [Finset.sum_insert hi] using (h i).add ih

end Basic
def Planned (p : ℕ → List ZTerm) :=
  Primrec p ∧ ∀ tail, ∃ r, ReadyPlan r ∧ ∀ e, rowAt r e = p (pinCode tail e)

namespace Planned
theorem fixed (a : List ZTerm) : Planned (fun _ => a) := by
  refine ⟨Primrec.const _,fun _ => ⟨a.map (fun t => (Formula.num t.1,t.2)),?_,fun e => ?_⟩⟩
  · intro t ht
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ht
    exact ⟨_,Formula.literal _⟩
  · simp [rowAt,List.map_map,Function.comp_def,Formula.literal _ |>.correct]

theorem singleton {c : ℕ → ℤ} (h : Basic c) : Planned (fun a => [(c a,[])]) := by
  refine ⟨Primrec.list_cons.comp (h.1.pair (Primrec.const [])) (Primrec.const []),fun tail => ?_⟩
  obtain ⟨p,hp⟩ := h.2 tail
  refine ⟨[(p,[])],?_,by simp [rowAt,hp.correct]⟩
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact ⟨_,hp⟩

variable {p q : ℕ → List ZTerm}

theorem add (hp : Planned p) (hq : Planned q) : Planned (fun a => p a ++ q a) := by
  refine ⟨Primrec.list_append.comp hp.1 hq.1,fun tail => ?_⟩
  obtain ⟨u,ru,hu⟩ := hp.2 tail
  obtain ⟨v,rv,hv⟩ := hq.2 tail
  refine ⟨u++v,fun t ht => (List.mem_append.mp ht).elim (ru t) (rv t),fun e => ?_⟩
  dsimp only
  rw [← hu,← hv,rowAt,List.map_append]
  rfl

end Planned

/-- Start the second coefficient program with the value of the first
still on the stack. -/
def mulMonomial (s t : MonomialPlan) : MonomialPlan :=
  (Formula.mul s.1 t.1,s.2++t.2)

def mulPlan (u v : RowPlan) := u.flatMap (fun s => v.map (mulMonomial s))

theorem ReadyPlan.mul {u v : RowPlan} (hu : ReadyPlan u) (hv : ReadyPlan v) :
    ReadyPlan (mulPlan u v) := by
  intro t ht
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp ht
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
  obtain ⟨f,hf⟩ := hu _ ha
  obtain ⟨g,hg⟩ := hv _ hb
  exact ⟨_,hf.mul hg⟩

theorem rowAt_mul {u v : RowPlan} (hu : ReadyPlan u) (hv : ReadyPlan v) (e : ℕ) :
    rowAt (mulPlan u v) e = expand (rowAt u e) (rowAt v e) := by
  simp only [rowAt,mulPlan,expand,List.map_flatMap,List.flatMap_map,List.map_map]
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro a ha
  apply List.map_congr_left
  intro b hb
  obtain ⟨f,hf⟩ := hu _ ha
  obtain ⟨g,hg⟩ := hv _ hb
  simp [mulMonomial,times,(hf.mul hg).correct,hf.correct,hg.correct]

theorem Planned.mul {p q : ℕ → List ZTerm} (hp : Planned p) (hq : Planned q) :
    Planned (fun a => expand (p a) (q a)) := by
  refine ⟨?_,fun tail => ?_⟩
  · have a := hp.1
    have b := hq.1
    unfold expand times
    fun_prop
  obtain ⟨u,ru,hu⟩ := hp.2 tail
  obtain ⟨v,rv,hv⟩ := hq.2 tail
  exact ⟨_,ru.mul rv,fun e => by rw [rowAt_mul ru rv,hu,hv]⟩

end GC.Target
