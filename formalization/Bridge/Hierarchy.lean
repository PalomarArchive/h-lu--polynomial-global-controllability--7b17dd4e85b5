module

public import Mathlib.Computability.Halting
public import Mathlib.Computability.Reduce

/-! Definition 1.2 and the computability part of Lemma 3.1. Use actual
Mathlib partial recursive programs, not an oracle for predicate truth. -/
@[expose] public section
namespace GC.Arithmetic
open Nat.Partrec Code Denumerable Encodable

def Pi2 (P : ℕ → Prop) : Prop :=
  ∃ R : ℕ × ℕ × ℕ → Prop, ComputablePred R ∧ ∀ e, P e ↔ ∀ i, ∃ j, R (e,i,j)
def Sigma2 (P : ℕ → Prop) : Prop := Pi2 (fun e => ¬P e)
def Complete (C : (ℕ → Prop) → Prop) (P : ℕ → Prop) : Prop :=
  C P ∧ ∀ Q, C Q → Q ≤₀ P

def Total (e : ℕ) : Prop := ∀ i, ((ofNat Code e).eval i).Dom

theorem total_pi : Pi2 Total := by
  let test := fun z : ℕ × ℕ × ℕ => (evaln z.2.2 (ofNat Code z.1) z.2.1).isSome
  have ht : Computable test :=
    (Primrec.option_isSome.comp (primrec_evaln.comp
      (((Primrec.snd.comp Primrec.snd).pair ((Primrec.ofNat Code).comp Primrec.fst)).pair
        (Primrec.fst.comp Primrec.snd)))).to_comp
  refine ⟨fun z => test z = true, ComputablePred.computable_iff.mpr ⟨test,ht,rfl⟩,?_⟩
  intro e
  unfold Total
  apply forall_congr'
  intro i
  simp only [test,Part.dom_iff_mem,evaln_complete,Option.isSome_iff_exists,Option.mem_def]
  exact exists_comm

/-- Compile the search for a witness into a program and specialize its
first input by s-m-n. -/
theorem total_hard (P : ℕ → Prop) (h : Pi2 P) : P ≤₀ Total := by
  obtain ⟨R,hR,hP⟩ := h
  obtain ⟨test,ht,rfl⟩ := ComputablePred.computable_iff.mp hR
  let B := fun n j : ℕ => test (n.unpair.1,n.unpair.2,j)
  have hb : Computable₂ B :=
    ht.comp (((Computable.fst.comp Computable.unpair).comp Computable.fst).pair
      (((Computable.snd.comp Computable.unpair).comp Computable.fst).pair Computable.snd))
  have hs := Partrec.rfind hb.partrec₂
  obtain ⟨c,hc⟩ := exists_code.mp (Partrec.nat_iff.mp hs)
  refine ⟨fun e => encode (c.curry e),
    Computable.encode.comp ((primrec₂_curry.comp (Primrec.const c) Primrec.id).to_comp),?_⟩
  intro e
  rw [hP,Total,ofNat_encode]
  apply forall_congr'
  intro i
  rw [eval_curry,hc]
  simp [Nat.rfind_dom,B]

theorem total_complete : Complete Pi2 Total := ⟨total_pi,total_hard⟩

theorem complement {P : ℕ → Prop} (hp : Complete Pi2 P) :
    Complete Sigma2 (fun e => ¬P e) := by
  refine ⟨by simpa [Sigma2] using hp.1,?_⟩
  intro Q hQ
  obtain ⟨r,hr,e⟩ := hp.2 (fun e => ¬Q e) hQ
  exact ⟨r,hr,fun x => by simpa using not_congr (e x)⟩

theorem not_total_complete : Complete Sigma2 (fun e => ¬Total e) :=
  complement total_complete

/-- (3.2) uses an inclusive upper endpoint, including N = 0. -/
def Prefix (e N : ℕ) : Prop := ∀ i ≤ N, ((ofNat Code e).eval i).Dom

theorem prefix_bound (e N : ℕ) : Prefix e N ↔
    ∃ k, ∀ i < N.succ, (evaln k (ofNat Code e) i).isSome = true := by
  constructor
  · intro h
    induction N with
    | zero =>
      obtain ⟨x,hx⟩ := Part.dom_iff_mem.mp (h 0 le_rfl)
      obtain ⟨k,hk⟩ := evaln_complete.mp hx
      refine ⟨k,fun i hi => ?_⟩
      rw [show i = 0 by omega]
      exact Option.isSome_iff_exists.mpr ⟨x,hk⟩
    | succ n ih =>
      obtain ⟨k,hk⟩ := ih (fun i hi => h i (by omega))
      obtain ⟨x,hx⟩ := Part.dom_iff_mem.mp (h (n+1) le_rfl)
      obtain ⟨l,hl⟩ := evaln_complete.mp hx
      refine ⟨max k l,fun i hi => Option.isSome_iff_exists.mpr ?_⟩
      by_cases he : i = n+1
      · subst i
        exact ⟨x,evaln_mono (le_max_right _ _) hl⟩
      · obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp (hk i (by omega))
        exact ⟨y,evaln_mono (le_max_left _ _) (show y ∈ evaln k (ofNat Code e) i from hy)⟩
  · rintro ⟨k,hk⟩ i hi
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (hk i (by omega))
    exact Part.dom_iff_mem.mpr ⟨x,evaln_sound (show x ∈ evaln k (ofNat Code e) i from hx)⟩

theorem unbounded_iff_total (e : ℕ) :
    (∀ B : ℕ, ∃ N > B, Prefix e N) ↔ Total e := by
  constructor
  · intro h i
    obtain ⟨N,hN,hp⟩ := h i
    exact hp i hN.le
  · exact fun h B => ⟨B+1,Nat.lt_succ_self B,fun i _ => h i⟩

/-- The relation to which the paper applies DPRM really is r.e. -/
theorem prefix_re : REPred (fun a : ℕ × ℕ => Prefix a.1 a.2) := by
  let R := fun i b : ℕ =>
    (evaln b.unpair.1 (ofNat Code b.unpair.2) i).isSome = true
  have hr : PrimrecRel R := by
    have hu : Primrec (fun p : ℕ × ℕ => p.2.unpair) := Primrec.unpair.comp Primrec.snd
    exact Primrec.eq.comp (Primrec.option_isSome.comp (primrec_evaln.comp
      (((Primrec.fst.comp hu).pair ((Primrec.ofNat Code).comp (Primrec.snd.comp hu))).pair
        Primrec.fst))) (Primrec.const true)
  have hk : PrimrecPred (fun z : (ℕ × ℕ) × ℕ =>
      ∀ i < z.1.2.succ, R i (Nat.pair z.2 z.1.1)) :=
    hr.forall_lt.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
      (Primrec₂.natPair.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
  obtain ⟨b,hb,eb⟩ := ComputablePred.computable_iff.mp hk.computablePred
  have ht : Computable₂ (fun a k => b (a,k)) := hb
  refine (Partrec.rfind ht.partrec₂).dom_re.of_eq ?_
  intro a
  rw [prefix_bound,Nat.rfind_dom]
  have e (k : ℕ) : (b (a,k) = true) ↔ ∀ i < a.2.succ,
      (evaln k (ofNat Code a.1) i).isSome = true := by
    simpa [R] using (congrFun eb (a,k)).symm.to_iff
  simp [e]

/-- Both completeness results for unboundedness of the inclusive initial
segments, before their representation by integer quadratic equations. -/
theorem initial_complete :
    Complete Pi2 (fun e => ∀ B : ℕ, ∃ N > B, Prefix e N) ∧
    Complete Sigma2 (fun e => ¬∀ B : ℕ, ∃ N > B, Prefix e N) := by
  have h : (fun e => ∀ B : ℕ, ∃ N > B, Prefix e N) = Total := by
    funext e; exact propext (unbounded_iff_total e)
  have hp : Complete Pi2 (fun e => ∀ B : ℕ, ∃ N > B, Prefix e N) := by rw [h]; exact total_complete
  exact ⟨hp,complement hp⟩

end GC.Arithmetic
