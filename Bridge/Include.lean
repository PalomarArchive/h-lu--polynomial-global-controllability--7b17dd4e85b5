module

public import Bridge.UniformFold

/-! Inclusion of the last-input format in the arbitrary rational
polynomial format, with coefficient denominator one. This translation
preserves durations and exact reachability even at time zero. -/
@[expose] public section
noncomputable section
namespace GC.Target
open Denumerable Arithmetic
variable {k e : ℕ}

def liftTerm (t : ZTerm) : Term := (t.1,1,t.2,[])
def force (i : Fin (k+1)) : List Term :=
  if i = Fin.last k then [(1,1,[],[0])] else []
def embed (k : ℕ) (p : Drift) : System :=
  (k+1,1,List.ofFn fun i : Fin (k+1) => ((p.getD i.val []).map liftTerm) ++ force i)
def includeCode (k e : ℕ) := Encodable.encode (embed k (ofNat Drift e))

theorem embed_prim (k : ℕ) : Primrec (embed k) := by
  refine (Primrec.const _).pair ((Primrec.const _).pair ?_)
  apply Primrec.list_ofFn
  intro i
  refine Primrec.list_append.comp ?_ (Primrec.const _)
  apply Primrec.list_map ((Primrec.list_getD []).comp Primrec.id (Primrec.const i.val))
  exact (Primrec.fst.comp Primrec.snd).pair ((Primrec.const 1).pair
    ((Primrec.snd.comp Primrec.snd).pair (Primrec.const [])))

theorem include_prim (k : ℕ) : Primrec (includeCode k) :=
  Primrec.encode.comp ((embed_prim k).comp (Primrec.ofNat Drift))

theorem include_valid (h : driftOK (k+1) e) : inputOK (includeCode k e) := by
  rw [inputOK,includeCode,ofNat_encode]
  refine ⟨Nat.succ_pos _,one_pos,List.length_ofFn,?_⟩
  intro row hr t ht
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  rcases List.mem_append.mp ht with hm | hm
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
    have mem : (ofNat Drift e).getD i.val [] ∈ ofNat Drift e := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw [h.1]; exact i.isLt)]
      exact List.getElem_mem _
    exact ⟨one_pos,(h.2 _ mem u hu).2,by simp [liftTerm]⟩
  · unfold force at hm
    split_ifs at hm <;> simp at hm
    subst t
    simp [embed]

theorem embed_field (s : Drift) (u : Vec 1) (x : Vec (k+1)) :
    field (embed k s) u x = lastSystem (drift (k+1) s) (u 0) x := by
  funext i
  change Fin (k+1) at i
  change (((List.ofFn fun j : Fin (k+1) =>
    ((s.getD j.val []).map liftTerm) ++ force j).getD i.val []).map (fun t =>
    (t.1:ℝ) / t.2.1 * factors x t.2.2.1 * factors u t.2.2.2)).sum = _
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt),List.getElem_ofFn]
  have hval : (fun t : ZTerm =>
      ((liftTerm t).1:ℝ) / (liftTerm t).2.1 * factors x (liftTerm t).2.2.1 *
        factors u (liftTerm t).2.2.2) = value x := by
    funext t
    simp [liftTerm,value,factors]
  let ev := fun t : Term => (t.1:ℝ) / t.2.1 * factors x t.2.2.1 * factors u t.2.2.2
  change ((((s.getD i.val []).map liftTerm) ++ force i).map ev).sum = _
  have hval' : ev ∘ liftTerm = value x := hval
  simp only [List.map_append,List.sum_append,List.map_map,hval']
  by_cases hi : i = Fin.last k <;>
    simp [lastSystem,drift,force,hi,ev,factors]

theorem embed_reach (s : Drift) (x y : Vec (k+1)) (t : ℝ) :
    Reach (field (embed k s)) x t y ↔ Reach (lastSystem (drift (k+1) s)) x t y := by
  constructor
  · apply Reach.reindex (fun u : ℝ => (fun _ : Fin 1 => u))
    · intro z
      exact ⟨z 0,funext fun i => congrArg z (Subsingleton.elim _ _)⟩
    · exact fun u x => (embed_field s (fun _ => u) x).symm
  · exact Reach.reindex (fun u : Vec 1 => u 0) (fun u => ⟨fun _ => u,rfl⟩)
      (embed_field s)

def free (e : ℕ) := Global (field (ofNat System e))
def timed (e : ℕ) := Prescribed (field (ofNat System e))

theorem include_free (k e : ℕ) : free (includeCode k e) ↔ Global (restricted k e) := by
  rw [free,includeCode,ofNat_encode,restricted]
  exact forall_congr' fun x => forall_congr' fun y =>
    exists_congr fun t => and_congr_right fun _ => embed_reach _ x y t

theorem include_timed (k e : ℕ) : timed (includeCode k e) ↔ Prescribed (restricted k e) := by
  rw [timed,includeCode,ofNat_encode,restricted]
  exact forall_congr' fun x => forall_congr' fun y =>
    forall_congr' fun t => forall_congr' fun _ => embed_reach _ x y t

def Hard (ok P : ℕ → Prop) :=
  (∀ Q, Pi2 Q → Q ≤₀ (fun e => ok e ∧ P e)) ∧
  (∀ Q, Sigma2 Q → Q ≤₀ (fun e => ok e ∧ ¬P e))

theorem hard {ok P : ℕ → Prop} {a : ℕ → ℕ} (ha : Computable a)
    (h : ∀ e, ok (a e) ∧ (Total e ↔ P (a e))) : Hard ok P := by
  constructor
  · intro Q hQ
    apply (total_complete.2 Q hQ).trans
    exact ⟨a,ha,fun e => (h e).2.trans (and_iff_right (h e).1).symm⟩
  · intro Q hQ
    apply (not_total_complete.2 Q hQ).trans
    exact ⟨a,ha,fun e => (not_congr (h e).2).trans (and_iff_right (h e).1).symm⟩

theorem hard_both {c : ℕ → ℕ} (hc : Implements k Total c) :
    (Hard inputOK free ∧ Hard inputOK timed) ∧
    (Hard (driftOK (k+1)) (fun e => Global (restricted k e)) ∧
     Hard (driftOK (k+1)) (fun e => Prescribed (restricted k e))) := by
  have h := ((include_prim k).comp hc.1).to_comp
  exact ⟨⟨hard h (fun e => ⟨include_valid (hc.cases e).1,
    (hc.cases e).2.1.trans (include_free k _).symm⟩),
    hard h (fun e => ⟨include_valid (hc.cases e).1,
      (hc.cases e).2.2.trans (include_timed k _).symm⟩)⟩,
    hard hc.1.to_comp (fun e => ⟨(hc.cases e).1,(hc.cases e).2.1⟩),
    hard hc.1.to_comp (fun e => ⟨(hc.cases e).1,(hc.cases e).2.2⟩)⟩

theorem preimage {P Q : ℕ → Prop} (h : Pi2 P) {f : ℕ → ℕ} (hf : Computable f)
    (he : ∀ e, P (f e) ↔ Q e) : Pi2 Q := by
  obtain ⟨R,hr,e⟩ := h
  let g := fun z : ℕ × ℕ × ℕ => (f z.1,z.2)
  exact ⟨fun z => R (g z), ComputablePred.computable_of_manyOneReducible
    ⟨g,(hf.comp Computable.fst).pair Computable.snd,fun _ => Iff.rfl⟩ hr,
    fun i => (he i).symm.trans (e _)⟩

theorem classify {ok P : ℕ → Prop} (hv : ComputablePred ok) (hp : Pi2 P)
    (h : Hard ok P) : classification ok P :=
  let u := Boxes.restricted_upper hv hp
  ⟨⟨u.1,h.1⟩,⟨u.2,h.2⟩⟩

end GC.Target
