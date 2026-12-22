module

public import Bridge.Path

/-! Finite polynomial expressions with a total degree bound. Every
constant must be a cast from the indicated coefficient type. -/
@[expose] public section
noncomputable section
open Set
namespace GC
abbrev Vec (n : ℕ) := Fin n → ℝ

inductive Poly (C : Set ℝ) (n : ℕ) : ℕ → (Vec n → ℝ) → Prop
  | const {d : ℕ} {c : ℝ} : c ∈ C → Poly C n d (fun _ => c)
  | var (i : Fin n) : Poly C n 1 (fun x => x i)
  | add {d f g} : Poly C n d f → Poly C n d g → Poly C n d (fun x => f x + g x)
  | mul {i j f g} : Poly C n i f → Poly C n j g → Poly C n (i+j) (fun x => f x * g x)
  | mono {d k f} : Poly C n d f → d ≤ k → Poly C n k f

abbrev QPoly (n : ℕ) := Poly (range (fun a : ℚ => (a : ℝ))) n
abbrev ZPoly (n : ℕ) := Poly (range (fun a : ℤ => (a : ℝ))) n

variable {C : Set ℝ} {n d k : ℕ} {f g : Vec n → ℝ}

theorem QPoly.rat (q : ℚ) : QPoly n d (fun _ => (q:ℝ)) := .const ⟨q,rfl⟩
theorem QPoly.zero : QPoly n d (fun _ => (0:ℝ)) := .const ⟨0,by simp⟩
theorem QPoly.neg (h : QPoly n d f) : QPoly n d (fun x => -f x) := by
  simpa using h.mul (QPoly.rat (d := 0) (-1))
theorem QPoly.sub (h : QPoly n d f) (l : QPoly n d g) : QPoly n d (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using h.add (QPoly.neg l)

theorem QPoly.sum {ι : Type*} [Fintype ι] {u : Vec n → ι → ℝ}
    (h : ∀ i, QPoly n d (fun x => u x i)) : QPoly n d (fun x => ∑ i, u x i) := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simpa using (QPoly.zero (n := n) (d := d))
  | @insert i s hi ih => simpa [Finset.sum_insert hi] using (h i).add ih

theorem ZPoly.times (h : ZPoly n d f) (a : ℤ) :
    ZPoly n d (fun x => (a:ℝ)*f x) := by
  simpa using (Poly.const (n := n) (d := 0)
    (show (a:ℝ) ∈ range (fun z : ℤ => (z : ℝ)) from ⟨a,rfl⟩)).mul h

theorem QPoly.clear (h : QPoly n d f) :
    ∃ a : ℕ, 0 < a ∧ ZPoly n d (fun x => (a:ℝ)*f x) := by
  induction h with
  | @const d c hc =>
    obtain ⟨q,rfl⟩ := hc
    refine ⟨q.den,q.den_pos,.const ⟨q.num,?_⟩⟩
    change (q.num:ℝ) = (q.den:ℝ) * (q:ℝ)
    rw [Rat.cast_def]
    have hp : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    field_simp
  | var i => exact ⟨1,one_pos,by simpa using (Poly.var (n := n) (C := range (fun a : ℤ => (a:ℝ))) i)⟩
  | @add d f g _ _ hf hg =>
    obtain ⟨a,ha,fa⟩ := hf
    obtain ⟨b,hb,gb⟩ := hg
    refine ⟨a*b,mul_pos ha hb,?_⟩
    convert (ZPoly.times fa b).add (ZPoly.times gb a) using 1
    ext x
    push_cast
    ring
  | @mul i j f g _ _ hf hg =>
    obtain ⟨a,ha,fa⟩ := hf
    obtain ⟨b,hb,gb⟩ := hg
    refine ⟨a*b,mul_pos ha hb,?_⟩
    convert fa.mul gb using 1
    ext x
    push_cast
    ring
  | mono _ h ih =>
    obtain ⟨a,ha,fa⟩ := ih
    exact ⟨a,ha,fa.mono h⟩

theorem QPoly.common {G : Vec n → Vec k}
    (h : ∀ i, QPoly n d (fun x => G x i)) :
    ∃ a : ℕ, 0 < a ∧ ∀ i, ZPoly n d (fun x => (a:ℝ)*G x i) := by
  choose b hb H using fun i => QPoly.clear (h i)
  refine ⟨∏ i, b i, Finset.prod_pos fun i _ => hb i,?_⟩
  intro i
  obtain ⟨m,e⟩ := Finset.dvd_prod_of_mem b (Finset.mem_univ i)
  rw [e]
  convert ZPoly.times (H i) m using 1
  ext x
  push_cast
  ring

theorem Poly.paths (h : Poly C n d f) : OnPaths f := by
  induction h with
  | const => exact OnPaths.const _
  | var i => exact OnPaths.linear (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)
  | add _ _ hf hg => exact hf.add hg
  | mul _ _ hf hg => exact hf.smul hg
  | mono _ _ ih => exact ih

theorem Poly.paths_vec {G : Vec n → Vec k} (h : ∀ i, Poly C n d (fun x => G x i)) :
    OnPaths G := by
  let L := fun i : Fin k => ContinuousLinearMap.single ℝ (fun _ : Fin k => ℝ) i
  have hd (s : Finset (Fin k)) : OnPaths (fun x => ∑ i ∈ s, L i (G x i)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (OnPaths.const (E := Vec n) (0 : Vec k))
    | @insert i s hi ih =>
      simpa [Finset.sum_insert hi] using ((OnPaths.linear (L i)).comp (h i).paths).add ih
  have e : G = fun x => ∑ i, L i (G x i) := by
    funext x j
    simp [L,Finset.sum_apply,Pi.single_apply]
  rw [e]
  exact hd _

theorem OnPaths.smooth {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {g : E → D} (h : OnPaths g) :
    ContDiff ℝ 1 g := by
  obtain ⟨H,hH,eH⟩ := h
  let c : E →L[ℝ] PathSpace E := ContinuousLinearMap.const ℝ unitInterval
  let e : PathSpace D →L[ℝ] D := ContinuousMap.evalCLM ℝ 0
  have eq : g = e ∘ H ∘ c := by funext x; exact (eH (c x) 0).symm
  rw [eq]
  exact e.contDiff.comp ((hH.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).comp c.contDiff)

end GC
