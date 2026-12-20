module

public import Bridge.GeneralSyntax
public import Mathlib.Algebra.MvPolynomial.Degrees

/-! Equivalence of the integer drift syntax to the usual total-degree
bound in Mathlib. Constants, linear terms and non-square products are
all permitted. -/
@[expose] public section
noncomputable section
namespace GC.Target
open MvPolynomial Denumerable
variable {n d k : ℕ}

abbrev ZForm (n : ℕ) := MvPolynomial (Fin n) ℤ

theorem to_form {f : Vec n → ℝ} (h : ZPoly n d f) :
    ∃ p : ZForm n, p.totalDegree ≤ d ∧ ∀ x, f x = aeval x p := by
  induction h with
  | const h =>
    obtain ⟨a,rfl⟩ := h
    exact ⟨C a,by rw [totalDegree_C]; exact Nat.zero_le _,by simp⟩
  | var i => exact ⟨X i,by simp,by simp⟩
  | add _ _ h g =>
    obtain ⟨p,hp,ep⟩ := h
    obtain ⟨q,hq,eq⟩ := g
    exact ⟨p+q,(totalDegree_add _ _).trans (max_le hp hq),by simp [ep,eq]⟩
  | mul _ _ h g =>
    obtain ⟨p,hp,ep⟩ := h
    obtain ⟨q,hq,eq⟩ := g
    exact ⟨p*q,(totalDegree_mul _ _).trans (Nat.add_le_add hp hq),by simp [ep,eq]⟩
  | mono _ h g =>
    obtain ⟨p,hp,ep⟩ := g
    exact ⟨p,hp.trans h,ep⟩

private theorem power_z (i : Fin n) (a : ℕ) : ZPoly n a (fun x => x i ^ a) := by
  induction a with
  | zero =>
    simp only [pow_zero]
    exact .const ⟨1,by simp⟩
  | succ a ih =>
    simp only [pow_succ]
    exact ih.mul (.var i)

private theorem mono_z (s : Fin n →₀ ℕ) (a : ℤ) :
    ZPoly n (s.sum fun _ e => e) (fun x => aeval x (monomial s a)) := by
  induction s using Finsupp.induction₂ with
  | zero =>
    simp only [Finsupp.sum_zero_index,monomial_zero',aeval_C]
    exact .const ⟨a,by simp⟩
  | add_single i e s _ _ ih =>
    rw [Finsupp.sum_add_index' (by simp) (by simp),Finsupp.sum_single_index (by simp)]
    simp only [monomial_add_single,map_mul,map_pow,aeval_X]
    exact ih.mul (power_z i e)

theorem of_form {p : ZForm n} (hp : p.totalDegree ≤ d) :
    ZPoly n d (fun x => aeval x p) := by
  rw [p.as_sum]
  apply Finset.sum_induction (p := fun q : ZForm n => ZPoly n d (fun x => aeval x q))
  · intro a b ha hb
    simp only [map_add]
    exact ha.add hb
  · simp only [map_zero]; exact .const ⟨0,by simp⟩
  · intro s hs
    exact (mono_z s _).mono ((le_totalDegree hs).trans hp)

/-- A fixed dimension and an additive scalar input in the final coordinate.
Every valid code has this form, and every such field has a valid code. -/
theorem scalar_syntax (F : ℝ → Vec (k+1) → Vec (k+1)) :
    (∃ e, driftOK (k+1) e ∧ restricted k e = F) ↔
    ∃ g : Fin (k+1) → ZForm (k+1), (∀ i, (g i).totalDegree ≤ 2) ∧
      ∀ u x, F u x = (fun i => aeval x (g i)) + u • Pi.single (Fin.last k) 1 := by
  constructor
  · rintro ⟨e,he,rfl⟩
    choose g hg eg using fun i => to_form (decode_drift he i)
    refine ⟨g,hg,fun u x => ?_⟩
    have eq : drift (k+1) (ofNat Drift e) x = fun i => aeval x (g i) :=
      funext fun i => eg i x
    rw [restricted,lastSystem,eq]
  · rintro ⟨g,hg,h⟩
    obtain ⟨e,he,eg⟩ := encode_drift (g := fun x i => aeval x (g i)) (fun i => of_form (hg i))
    exact ⟨e,he,by funext u x; rw [restricted,lastSystem,eg,h]⟩

/-- The general representation has no input-affinity or degree constraint. -/
theorem general_syntax {m : ℕ} (hn : 0 < n) (hm : 0 < m) (F : Vec m → Vec n → Vec n) :
    (∃ (e : ℕ) (l : List (List Term)), ofNat System e = (n,m,l) ∧ inputOK e ∧
      field (n,m,l) = F) ↔
    ∃ g : Fin n → QForm n m, ∀ u x i, F u x i = aeval (Sum.elim x u) (g i) := by
  constructor
  · rintro ⟨_,l,_,_,rfl⟩
    exact decode_system (n,m,l)
  · rintro ⟨g,hg⟩
    obtain ⟨e,l,he,hv,h⟩ := encode_system hn hm g
    exact ⟨e,l,he,hv,funext fun u => funext fun x => funext fun i => (h u x i).trans (hg u x i).symm⟩

end GC.Target
