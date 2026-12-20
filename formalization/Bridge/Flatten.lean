module

public import Bridge.UniformFold

/-! Coordinate permutations for finite products. All dimensions are
explicit. Projection and reconstruction preserve pointwise row properties. -/
@[expose] public section
noncomputable section
namespace GC.Flat
variable {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {n m : ℕ}

def pair (e : E ≃L[ℝ] Vec n) (d : D ≃L[ℝ] Vec m) : (E × D) ≃L[ℝ] Vec (n+m) where
  toFun z := Fin.append (e z.1) (d z.2)
  invFun x := (e.symm (fun i => x (i.castAdd m)), d.symm (fun i => x (i.natAdd n)))
  left_inv z := by simp [Fin.append_left,Fin.append_right]
  right_inv z := by
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    funext i
    refine Fin.addCases (m := n) (n := m) (fun i => ?_) (fun j => ?_) i <;> simp
  map_add' x y := by
    funext i
    refine Fin.addCases (m := n) (n := m) (fun i => ?_) (fun j => ?_) i <;> simp
  map_smul' a x := by
    funext i
    refine Fin.addCases (m := n) (n := m) (fun i => ?_) (fun j => ?_) i <;> simp
  continuous_toFun := by
    apply continuous_pi
    intro i
    refine Fin.addCases (m := n) (n := m) (fun i => ?_) (fun j => ?_) i <;>
      simp only [Fin.append_left,Fin.append_right] <;> fun_prop
  continuous_invFun := by fun_prop

def one : ℝ ≃L[ℝ] Vec 1 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x _ => x
      invFun := fun x => x 0
      left_inv := fun _ => rfl
      right_inv := fun x => funext fun i => congrArg x (Subsingleton.elim 0 i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def pi (I : Type) [Fintype I] : (I → ℝ) ≃L[ℝ] Vec (Fintype.card I) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x i => x ((Fintype.equivFin I).symm i)
      invFun := fun x i => x (Fintype.equivFin I i)
      left_inv := by intro x; simp
      right_inv := by intro x; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def vec (n : ℕ) : Vec n ≃L[ℝ] Vec n := ContinuousLinearEquiv.refl _ _

def All {T : Type} (P : (T → ℝ) → Prop) (e : E ≃L[ℝ] Vec n) (f : T → E) :=
  ∀ i, P (fun t => e (f t) i)

namespace All
variable {T : Type} {P : (T → ℝ) → Prop} {f : T → E × D} {I : Type} [Fintype I]
    {e : E ≃L[ℝ] Vec n} {d : D ≃L[ℝ] Vec m}

theorem fst (h : All P (pair e d) f) : All P e (fun t => (f t).1) := by
  intro i
  have k := h (i.castAdd m)
  change P (fun t => Fin.append (e (f t).1) (d (f t).2) (i.castAdd m)) at k
  simpa only [Fin.append_left] using k

theorem snd (h : All P (pair e d) f) : All P d (fun t => (f t).2) := by
  intro i
  have k := h (i.natAdd n)
  change P (fun t => Fin.append (e (f t).1) (d (f t).2) (i.natAdd n)) at k
  simpa only [Fin.append_right] using k

theorem join (hl : All P e (fun t => (f t).1)) (hr : All P d (fun t => (f t).2)) :
    All P (pair e d) f := by
  intro i
  refine Fin.addCases (m := n) (n := m) (fun i => ?_) (fun j => ?_) i
  · change P (fun t => Fin.append (e (f t).1) (d (f t).2) (i.castAdd m))
    simp only [Fin.append_left]
    exact hl i
  · change P (fun t => Fin.append (e (f t).1) (d (f t).2) (j.natAdd n))
    simp only [Fin.append_right]
    exact hr j

theorem app {g : T → I → ℝ} (h : All P (pi I) g) (i : I) : P (fun t => g t i) := by
  have q := h (Fintype.equivFin I i)
  change P (fun t => g t ((Fintype.equivFin I).symm (Fintype.equivFin I i))) at q
  simpa using q

theorem make {g : T → I → ℝ} (h : ∀ i, P (fun t => g t i)) : All P (pi I) g :=
  fun j => h ((Fintype.equivFin I).symm j)

theorem scalar {g : T → ℝ} (h : All P one g) : P g := h 0
theorem real {g : T → ℝ} (h : P g) : All P one g := fun _ => h

theorem vars {P' : (Vec n → ℝ) → Prop} (e : E ≃L[ℝ] Vec n) (h : ∀ i, P' (fun x : Vec n => x i)) :
    All P' e e.symm := by
  intro j
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h j

end All

def state (n : ℕ) (g : Vec n → ℝ) := Param n 1 (fun _ => g)
def control (m : ℕ) (g : Vec m → ℝ) := ∀ n d, AffRow n m d (fun _ w _ => g w)
def rows (n m : ℕ) (g : ℕ × Vec m × Vec n → ℝ) :=
  AffRow n m 1 (fun e w x => g (e,w,x))

theorem state_vars (e : E ≃L[ℝ] Vec n) : All (state n) e e.symm :=
  All.vars e (fun i => Param.coord i)

theorem control_vars (e : E ≃L[ℝ] Vec m) : All (control m) e e.symm :=
  All.vars e (fun i _ _ => AffRow.input i)

theorem compile {F : ℕ → D → E → E} {P : ℕ → Prop} (e : E ≃L[ℝ] Vec n) (v : D ≃L[ℝ] Vec m)
    (ht : ∀ a, Transfer (P a) (F a))
    (h : All (rows n m) e (fun z => F z.1 (v.symm z.2.1) (e.symm z.2.2))) :
    ∃ c, Target.Implements (n+pairs m*2) P c ∧ Target.ByTemplate c ∧
      ∃ b, 0 < b ∧ Target.CompiledDrift c b (fun a w x => e (F a (v.symm w) (e.symm x))) := by
  let G := fun a w x => e (F a (v.symm w) (e.symm x))
  obtain ⟨S,u,s⟩ := Multi.ofRows (F := G) h
  have f (a) : Transfer (P a) (S a).field := by
    rw [s]
    exact (ht a).linear e.symm v.symm.toEquiv v.symm.continuous
      (fun w x => e.symm_apply_apply _)
  obtain ⟨c,hc,hy,b,hb,he⟩ := Target.compile_fold u f
  refine ⟨c,hc,hy,b,hb,?_⟩
  simpa only [s] using he

end GC.Flat
