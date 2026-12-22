module

public import Bridge.AnalyticFlow

/-! The open domain of a finite word and its analytic endpoint. Values of
`finish` outside this domain never witness a reachability statement. -/
@[expose] public section
noncomputable section
open Set Filter Function
open scoped Topology ContDiff
namespace GC
abbrev Params (U : Type*) (k : ℕ) := Fin k → U × ℝ
variable {E U X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : U → E → E} {p q r : E} {w : Word U}

open Classical in
def finish (F : U → E → E) (p : E) (w : Word U) : E :=
  if h : ∃ q, Run F p w q then h.choose else p

theorem Run.split {a : U × ℝ} (h : Run F p (a :: w) r) :
    0 < a.2 ∧ ∃ q, Segment (F a.1) p a.2 q ∧ Run F q w r := by
  cases h with
  | cons hd hs ht => exact ⟨hd,_,hs,ht⟩

theorem Run.duration_nonneg (h : Run F p w q) : 0 ≤ duration w := by
  induction h with
  | nil => exact le_rfl
  | cons hd _ _ ih => exact add_nonneg hd.le ih

variable [FiniteDimensional ℝ E]

theorem Run.unique (hf : ∀ u, ContDiff ℝ 1 (F u)) (h : Run F p w q)
    (h' : Run F p w r) : q = r := by
  induction h with
  | nil => cases h'; rfl
  | cons _ hs _ ih =>
    obtain ⟨_,_,ht,hw⟩ := h'.split
    cases hs.unique (hf _) ht
    exact ih hw

theorem Run.finish_eq (hf : ∀ u, ContDiff ℝ 1 (F u)) (h : Run F p w q) :
    finish F p w = q := by
  have hex : ∃ q, Run F p w q := ⟨_,h⟩
  rw [finish, dite_eq_left hex]
  exact hex.choose_spec.unique hf h

variable [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ}

/-- Both the starting state and every entry of the word may vary. -/
theorem JointAnalytic.family (hf : JointAnalytic F) {a : X}
    {x : X → E} {W : X → Params U k} (dx : ContDiffAt ℝ ω x a)
    (dW : ContDiffAt ℝ ω W a) (h : Run F (x a) (List.ofFn (W a)) q) :
    ContDiffAt ℝ ω (fun b => finish F (x b) (List.ofFn (W b))) a ∧
    ∀ᶠ b in 𝓝 a, Run F (x b) (List.ofFn (W b)) (finish F (x b) (List.ofFn (W b))) := by
  induction k generalizing x with
  | zero =>
    have z (b : X) : Run F (x b) (List.ofFn (W b)) (x b) := by simp; exact .nil _
    have e (b) := (z b).finish_eq hf.fixed
    simp_rw [e]
    exact ⟨dx,Eventually.of_forall z⟩
  | succ k ih =>
    rw [List.ofFn_succ] at h
    obtain ⟨hd,y,hs,hw⟩ := h.split
    obtain ⟨g,dg,hg,he⟩ := hf.piece hd hs
    let A := fun b => (W b 0,x b)
    have da : ContDiffAt ℝ ω A a := (contDiffAt_pi.mp dW 0).prodMk dx
    let v := fun b (i : Fin k) => W b i.succ
    have dv : ContDiffAt ℝ ω v a := contDiffAt_pi.mpr fun i => contDiffAt_pi.mp dW _
    obtain ⟨df,hr⟩ := ih (x := g ∘ A) (dg.comp a da) dv (by
      change Run _ (g (W a 0,x a)) _ _
      rwa [hg])
    let Y := fun b => finish F (g (A b)) (List.ofFn (v b))
    have hall : ∀ᶠ b in 𝓝 a, Run F (x b) (List.ofFn (W b)) (Y b) := by
      filter_upwards [hr,da.continuousAt.tendsto.eventually he] with b hb hb'
      rw [List.ofFn_succ]
      exact .cons hb'.1 hb'.2 hb
    refine ⟨df.congr_of_eventuallyEq (hall.mono fun b hb => hb.finish_eq hf.fixed),?_⟩
    filter_upwards [hall] with b hb
    rwa [hb.finish_eq hf.fixed]

def endpoint (F : U → E → E) (x : E) (a : Params U k) := finish F x (List.ofFn a)

theorem JointAnalytic.word (hf : JointAnalytic F) {a : Params U k}
    (h : Run F p (List.ofFn a) q) :
    ContDiffAt ℝ ω (endpoint F p) a ∧
      ∀ᶠ b in 𝓝 a, Run F p (List.ofFn b) (endpoint F p b) :=
  hf.family contDiffAt_const contDiffAt_id h

theorem JointAnalytic.start (hf : JointAnalytic F) (h : Run F p w q) :
    ContDiffAt ℝ ω (fun x => finish F x w) p ∧
      ∀ᶠ x in 𝓝 p, Run F x w (finish F x w) := by
  simpa using hf.family (W := fun _ => w.get) contDiffAt_id contDiffAt_const
    (by simpa using h : Run F p (List.ofFn w.get) q)

/-- Time reversal gives a local left inverse, hence an invertible state
differential. No global backwards completeness is required. -/
theorem JointAnalytic.invertible (hf : JointAnalytic F) (h : Run F p w q) :
    Surjective (fderiv ℝ (fun x => finish F x w) p) := by
  let f := fun x => finish F x w
  let g := fun y => finish (back F) y w.reverse
  obtain ⟨df,hr⟩ := hf.start h
  have dg : ContDiffAt ℝ ω g (f p) := by
    change ContDiffAt ℝ ω g (finish F p w)
    rw [h.finish_eq hf.fixed]
    exact (hf.neg.start h.reverse).1
  have eq : id =ᶠ[𝓝 p] g ∘ f :=
    hr.mono fun x hx => (hx.reverse.finish_eq hf.neg.fixed).symm
  have d := (dg.differentiableAt (by decide)).hasFDerivAt.comp p
    (df.differentiableAt (by decide)).hasFDerivAt
  have he := (d.congr_of_eventuallyEq eq).unique (hasFDerivAt_id (𝕜 := ℝ) p)
  have hl : LeftInverse (fderiv ℝ g (f p)) (fderiv ℝ f p) :=
    fun x => DFunLike.congr_fun he x
  exact LinearMap.surjective_of_injective (f := (fderiv ℝ f p).toLinearMap) hl.injective

end GC
