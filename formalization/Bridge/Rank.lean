module

public import Bridge.Endpoint
public import Bridge.Sard

/-! A full-rank word for any pair with an open set of intermediate states.
In the time-constrained case the intermediate states include a clock. -/
@[expose] public section
noncomputable section
open Set Filter Function
open scoped Topology ContDiff
namespace GC
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : U → E → E} {p q : E} {k : ℕ}

def Cross (F : U → E → E) (p q : E) : Prop :=
  ∃ z : E, ∀ᶠ y in 𝓝 z, (∃ w, Run F p w y) ∧ ∃ w, Run F y w q

theorem Global.cross (h : Global F) (p q : E) : Cross F p q := by
  refine ⟨p,Eventually.of_forall fun y => ?_⟩
  obtain ⟨_,_,w,_,hw⟩ := h p y
  obtain ⟨_,_,v,_,hv⟩ := h y q
  exact ⟨⟨w,hw⟩,v,hv⟩

theorem word_append (a : Params U k) (w : Word U) :
    List.ofFn (Fin.append a w.get) = List.ofFn a ++ w := by
  rw [List.ofFn_add]
  change List.ofFn (fun i => Fin.append a w.get (Fin.castAdd w.length i)) ++ _ = _
  simp [Fin.append_left,Fin.append_right]

variable [FiniteDimensional ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]

theorem JointAnalytic.append_rank (hf : JointAnalytic F) {a : Params U k} {w : Word U}
    (h : Run F p (List.ofFn a) (endpoint F p a))
    (hr : Surjective (fderiv ℝ (endpoint F p) a)) (hw : Run F (endpoint F p a) w q) :
    Surjective (fderiv ℝ (endpoint F p) (Fin.append a w.get)) := by
  let A : Params U k → Params U (k+w.length) := fun b => Fin.append b w.get
  have da : ContDiffAt ℝ ω A a := by
    apply contDiffAt_pi.mpr
    intro i
    induction i using Fin.addCases with
    | left i => simp only [A,Fin.append_left]; fun_prop
    | right i => simp only [A,Fin.append_right]; exact contDiffAt_const
  let f := endpoint (k := k) F p
  let g := fun x => finish F x w
  let H := endpoint (k := k+w.length) F p
  have hA : Run F p (List.ofFn (A a)) q := by
    unfold A
    rw [word_append]
    exact h.append hw
  obtain ⟨df,rf⟩ := hf.word h
  obtain ⟨dg,rg⟩ := hf.start hw
  have eq : H ∘ A =ᶠ[𝓝 a] g ∘ f := by
    filter_upwards [rf,df.continuousAt.tendsto.eventually rg] with b hb hb'
    change finish F p (List.ofFn (Fin.append b w.get)) = _
    rw [word_append]
    exact (hb.append hb').finish_eq hf.fixed
  have d := (dg.differentiableAt (by decide)).hasFDerivAt.comp a
    (df.differentiableAt (by decide)).hasFDerivAt
  have dA := ((hf.word hA).1.differentiableAt (by decide)).hasFDerivAt.comp a
    (da.differentiableAt (by decide)).hasFDerivAt
  have he := (d.congr_of_eventuallyEq eq).unique dA
  intro y
  obtain ⟨v,hv⟩ := (hf.invertible hw).comp hr y
  exact ⟨fderiv ℝ A a v,(DFunLike.congr_fun he v).symm.trans hv⟩

theorem JointAnalytic.rank (hf : JointAnalytic F) (hc : Cross F p q) :
    ∃ k, ∃ a : Params U k, Run F p (List.ofFn a) q ∧ Surjective (fderiv ℝ (endpoint F p) a) := by
  obtain ⟨z,hz⟩ := hc
  let s := fun k => {a : Params U k | Run F p (List.ofFn a) (endpoint F p a) ∧
    ∃ w, Run F (endpoint F p a) w q}
  have cov : (⋃ k, endpoint (k := k) F p '' s k) ∈ 𝓝 z := by
    filter_upwards [hz] with y hy
    obtain ⟨⟨w,hw⟩,v,hv⟩ := hy
    have e : endpoint F p w.get = y := by
      rw [endpoint,List.ofFn_get]
      exact hw.finish_eq hf.fixed
    refine mem_iUnion.mpr ⟨w.length,w.get,?_,e⟩
    change Run _ _ _ (endpoint F p w.get) ∧ ∃ t, Run F (endpoint F p w.get) t q
    rw [e,List.ofFn_get]
    exact ⟨hw,v,hv⟩
  obtain ⟨k,a,⟨ha,w,hw⟩,hr⟩ := regular_point (D := Params U) s
    (fun k => endpoint (k := k) F p) (fun _ _ h => (hf.word h.1).1) cov
  refine ⟨_,Fin.append a w.get,?_,hf.append_rank ha hr hw⟩
  rw [word_append]
  exact ha.append hw

/-- A right inverse of the full endpoint derivative gives a real affine
family with an error of at most half the size of the displacement. -/
theorem JointAnalytic.slice (hf : JointAnalytic F) (hc : Cross F p q) :
    ∃ k, ∃ a : Params U k, ∃ L : E →L[ℝ] Params U k, ∀ᶠ v in 𝓝 (0 : E),
      ∃ y, Run F p (List.ofFn (a + L v)) y ∧ ‖y - q - v‖ ≤ (1/2:ℝ) * ‖v‖ := by
  obtain ⟨k,a,h,hr⟩ := hf.rank hc
  let D := fderiv ℝ (endpoint F p) a
  obtain ⟨l,hl⟩ := D.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hr)
  let L : E →L[ℝ] Params U k := l.toContinuousLinearMap
  let A := fun v => a + L v
  have h0 : A 0 = a := by simp [A]
  have ha : HasFDerivAt A L 0 := L.hasFDerivAt.const_add _
  have h' : Run F p (List.ofFn (A 0)) q := by rwa [h0]
  obtain ⟨df,hf'⟩ := hf.word h'
  have d := (df.differentiableAt (by decide)).hasFDerivAt.comp 0 ha
  have hlin : (fderiv ℝ (endpoint F p) (A 0)).comp L = ContinuousLinearMap.id ℝ E := by
    rw [h0]
    ext1 v
    exact DFunLike.congr_fun hl v
  rw [hlin] at d
  have he : endpoint F p (A 0) = q := h'.finish_eq hf.fixed
  refine ⟨k,a,L,?_⟩
  filter_upwards [ha.continuousAt.tendsto.eventually hf',
    d.isLittleO.def (show (0:ℝ) < 1/2 by norm_num)] with v hv he'
  exact ⟨_,hv,by simpa only [comp_apply,he,sub_zero,ContinuousLinearMap.id_apply] using he'⟩

end GC
