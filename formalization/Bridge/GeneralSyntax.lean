module

public import Bridge.Expansion
public import Mathlib.Algebra.MvPolynomial.Eval

/-! Exact coverage of arbitrary multivariate rational polynomial vector
fields by the general input format. Variables are the disjoint sum of
state and input coordinates. There is no degree bound. -/
@[expose] public section
noncomputable section
namespace GC.Target
open MvPolynomial Denumerable
variable {n m : ℕ}

abbrev QForm (n m : ℕ) := MvPolynomial (Fin n ⊕ Fin m) ℚ

def termValue (x : Vec n) (u : Vec m) (a : Term) :=
  (a.1:ℝ) / a.2.1 * factors x a.2.2.1 * factors u a.2.2.2

def rowValue (x : Vec n) (u : Vec m) (l : List Term) :=
  (l.map (termValue x u)).sum

def goodTerm (n m : ℕ) (a : Term) :=
  0 < a.2.1 ∧ (∀ i ∈ a.2.2.1, i < n) ∧ ∀ i ∈ a.2.2.2, i < m

private def bump (i : Fin n ⊕ Fin m) (a : Term) : Term :=
  match i with
  | .inl j => (a.1,a.2.1,j.val :: a.2.2.1,a.2.2.2)
  | .inr j => (a.1,a.2.1,a.2.2.1,j.val :: a.2.2.2)

private theorem bump_ok {a : Term} (h : goodTerm n m a) (i : Fin n ⊕ Fin m) :
    goodTerm n m (bump i a) := by
  cases i <;> simpa [bump,goodTerm] using h

private theorem bump_value (x : Vec n) (u : Vec m) (a : Term) (i : Fin n ⊕ Fin m) :
    termValue x u (bump i a) = termValue x u a * Sum.elim x u i := by
  cases i <;> simp [termValue,bump,factors] <;> ring

theorem normalize_rational (p : QForm n m) :
    ∃ l : List Term, (∀ a ∈ l, goodTerm n m a) ∧
      ∀ x u, rowValue x u l = aeval (Sum.elim x u) p := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    refine ⟨[(q.num,q.den,[],[])],by simp [goodTerm,q.den_pos],fun x u => ?_⟩
    simp [rowValue,termValue,factors,Rat.cast_def]
  | add p q hp hq =>
    obtain ⟨a,ha,ea⟩ := hp
    obtain ⟨b,hb,eb⟩ := hq
    refine ⟨a++b,fun t ht => (List.mem_append.mp ht).elim (ha t) (hb t),fun x u => ?_⟩
    rw [map_add,← ea,← eb]
    simp [rowValue]
  | mul_X p i hp =>
    obtain ⟨l,hl,e⟩ := hp
    refine ⟨l.map (bump i),?_,fun x u => ?_⟩
    · intro t ht
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
      exact bump_ok (hl _ ha) _
    · rw [map_mul,aeval_X,← e]
      simp [rowValue,List.map_map,Function.comp_def,bump_value,List.sum_map_mul_right]

theorem encode_system (hn : 0 < n) (hm : 0 < m) (p : Fin n → QForm n m) :
    ∃ (e : ℕ) (l : List (List Term)), ofNat System e = (n,m,l) ∧ inputOK e ∧
      ∀ u x i, field (n,m,l) u x i = aeval (Sum.elim x u) (p i) := by
  choose a ha ea using fun i => normalize_rational (p i)
  let s : System := (n,m,List.ofFn a)
  refine ⟨Encodable.encode s,List.ofFn a,ofNat_encode s,?_,?_⟩
  · rw [inputOK,ofNat_encode]
    refine ⟨hn,hm,List.length_ofFn,?_⟩
    intro row hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact ha i
  · intro u x i
    change rowValue x u ((List.ofFn a).getD i.val []) = _
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt),
      List.getElem_ofFn]
    exact ea i x u

private theorem represent_factors {I : Type} (f : Fin n → I) (l : List ℕ) :
    ∃ p : MvPolynomial I ℚ, ∀ x : I → ℝ, aeval x p = factors (x ∘ f) l := by
  induction l with
  | nil => exact ⟨1,by simp [factors]⟩
  | cons i l ih =>
    obtain ⟨p,hp⟩ := ih
    by_cases hi : i < n
    · exact ⟨X (f ⟨i,hi⟩) * p,fun x => by simp [hp,factors,hi]⟩
    · exact ⟨0,by simp [factors,hi]⟩

private theorem represent_row (n m : ℕ) (l : List Term) :
    ∃ p : QForm n m, ∀ x u, rowValue x u l = aeval (Sum.elim x u) p := by
  induction l with
  | nil => exact ⟨0,by simp [rowValue]⟩
  | cons a l ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨r,hr⟩ := represent_factors (Sum.inl : Fin n → Fin n ⊕ Fin m) a.2.2.1
    obtain ⟨s,hs⟩ := represent_factors (Sum.inr : Fin m → Fin n ⊕ Fin m) a.2.2.2
    refine ⟨C ((a.1:ℚ) / a.2.1) * r * s + p,fun x u => ?_⟩
    change termValue x u a + rowValue x u l = _
    simp [termValue,hp,hr,hs,Function.comp_def]

theorem decode_system (s : System) :
    ∃ p : Fin s.1 → QForm s.1 s.2.1, ∀ u x i, field s u x i = aeval (Sum.elim x u) (p i) := by
  choose p hp using fun i : Fin s.1 => represent_row s.1 s.2.1 (s.2.2.getD i.val [])
  exact ⟨p,fun u x i => hp i x u⟩

end GC.Target
