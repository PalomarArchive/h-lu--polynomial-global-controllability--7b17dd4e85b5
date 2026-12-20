module

public import Bridge.Instantiate

/-! Compile a program deciding a ternary relation to the two system
codes. The program returns zero for a positive answer. Only the generated
machine runs the potentially unbounded search. The compiler terminates
even on a code that does not implement a decision procedure. -/
@[expose] public section
namespace GC.Arithmetic
open Nat.Partrec Code Denumerable

abbrev Relation := ℕ × ℕ × ℕ → Prop

def Decides (c : Code) (R : Relation) :=
  ∀ e i j, ∃ b, c.eval (Nat.pair e (Nat.pair i j)) = Part.some b ∧ (b = 0 ↔ R (e,i,j))

theorem decision_code {R : Relation} (h : ComputablePred R) :
    ∃ c : Code, Decides c R := by
  obtain ⟨f,hf,rfl⟩ := ComputablePred.computable_iff.mp h
  let g := fun n : ℕ => bif f (n.unpair.1,n.unpair.2.unpair) then 0 else 1
  have hg : Computable g :=
    (hf.comp ((Computable.fst.comp Computable.unpair).pair
      (Computable.unpair.comp (Computable.snd.comp Computable.unpair)))).cond
      (Computable.const _) (Computable.const _)
  obtain ⟨c,hc⟩ := exists_code.mp (Partrec.nat_iff.mp hg)
  refine ⟨c,fun e i j => ⟨_,congrFun hc _,?_⟩⟩
  simp [g]

def search (c : Code) (e : ℕ) : Code :=
  .comp (.rfind' (c.curry e)) (.pair .id .zero)

theorem search_pr : Primrec₂ search :=
  primrec₂_comp.comp (primrec_rfind'.comp (primrec₂_curry.comp Primrec.fst Primrec.snd))
    (Primrec.const _)

theorem search_dom {c : Code} {R : Relation} (h : Decides c R) (e i : ℕ) :
    ((search c e).eval i).Dom ↔ ∃ j, R (e,i,j) := by
  choose b hb he using h e i
  unfold search
  have zero : (pure (0:ℕ) : ℕ →. ℕ) i = Part.some 0 := rfl
  simp [Seq.seq,eval,zero,Nat.unpaired,eval_curry,hb]
  refine (Nat.rfind_dom (p := fun n => Part.some (decide (b n = 0)))).trans ?_
  simp [he]

def machine (a e : ℕ) := Encodable.encode (search (ofNat Code a) e)

theorem machine_pr : Primrec₂ machine :=
  Primrec.encode.comp (search_pr.comp ((Primrec.ofNat Code).comp Primrec.fst) Primrec.snd)

theorem machine_iff {R : Relation} {a : ℕ} (h : Decides (ofNat Code a) R) (e : ℕ) :
    Total (machine a e) ↔ ∀ i, ∃ j, R (e,i,j) := by
  rw [Total,machine,ofNat_encode]
  exact forall_congr' (search_dom h e)

theorem machine_complete {P : ℕ → Prop} (h : Pi2 P) :
    ∃ a, ∀ e, P e ↔ Total (machine a e) := by
  obtain ⟨R,hR,hP⟩ := h
  obtain ⟨c,hc⟩ := decision_code hR
  exact ⟨Encodable.encode c,fun e => (hP e).trans
    (machine_iff (a := Encodable.encode c) (by rwa [ofNat_encode]) e).symm⟩

end GC.Arithmetic

namespace GC.Target
open Arithmetic

def compileSearch (t : ℕ) (p : ℕ × ℕ) := compilePair t (machine p.1 p.2)

theorem compileSearch_pr : Primrec₂ compileSearch :=
  compilePair_prim.comp Primrec.fst (machine_pr.comp
    (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

end GC.Target
