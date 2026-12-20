import Bridge.BoxGuarantees
import Bridge.Classification

/-! The two different ranks in v1.1.0, in the order (state, time).
The derivative is on the open parameter domain of actual words. In the
prescribed-time statement it acts on all parameters, before restricting
to the requested value of the duration. -/
noncomputable section
namespace GC.Cert
open Target Function Filter
open scoped Topology

variable {n k : ℕ} {s : System} {p q : Vec s.1}

theorem sum_lengths {U : Type*} (a : Params U k) :
    duration (List.ofFn a) = ∑ i, (a i).2 := by
  induction k with
  | zero => simp [duration]
  | succ k ih => rw [List.ofFn_succ,duration,Fin.sum_univ_succ,ih]

theorem positive_lengths {a : Params (Vec s.2.1) k}
    (h : Run (field s) p (List.ofFn a) q) : ∀ i, 0 < (a i).2 := by
  induction k generalizing p with
  | zero => exact fun i => Fin.elim0 i
  | succ k ih =>
    rw [List.ofFn_succ] at h
    obtain ⟨hd,_,_,ht⟩ := h.split
    exact Fin.cases hd (ih ht)

def OnDomain (s : System) (p : Vec s.1) (a : Params (Vec s.2.1) k) :=
  ∀ᶠ b in 𝓝 a, (∀ i, 0 < (b i).2) ∧
    Run (field s) p (List.ofFn b) (endpoint (field s) p b)

theorem on_domain {a : Params (Vec s.2.1) k} (h : Run (field s) p (List.ofFn a) q) :
    OnDomain s p a := ((field_joint s).word h).2.mono fun _ hb => ⟨positive_lengths hb,hb⟩

theorem free_endpoint_rank (hs : valid s) (h : FreeAC (field s)) (p q : Vec s.1) :
    ∃ k : ℕ, 0 < k ∧ ∃ a : Params (Vec s.2.1) k, OnDomain s p a ∧
      endpoint (field s) p a = q ∧
      Surjective (fderiv ℝ (endpoint (field s) p) a) := by
  have hg : Global (field s) := by
    intro x y
    obtain ⟨t,ht,he⟩ := h x y
    exact ⟨t,ht,(general_trajectory _ _ _ _).mpr he⟩
  obtain ⟨k,hk,a,ha,hr⟩ := ordinary_rank hs hg p q
  exact ⟨k,hk,a,on_domain ha,ha.finish_eq (field_joint s).fixed,hr⟩

private def unpack (n : ℕ) : Vec (n+1) →L[ℝ] Vec n × ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => (base x,x 0)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private theorem unpack_surjective (n : ℕ) : Surjective (unpack n) := by
  rintro ⟨x,t⟩
  refine ⟨stamp t x,?_⟩
  change (base (stamp t x),stamp t x 0) = (x,t)
  simp

theorem joint_endpoint_rank (h : TimedAC (field s)) (p q : Vec s.1) {T : ℝ} (ht : 0 < T) :
    ∃ k : ℕ, 0 < k ∧ ∃ a : Params (Vec s.2.1) k, OnDomain s p a ∧
      endpoint (field s) p a = q ∧ (∑ i, (a i).2) = T ∧
      Surjective (fderiv ℝ (fun b : Params (Vec s.2.1) k =>
        (endpoint (field s) p b, ∑ i, (b i).2)) a) := by
  have hg : Prescribed (field s) :=
    fun x y t ht => (general_trajectory _ _ _ _).mpr (h x y t ht)
  obtain ⟨k,hk,a,ha,hr⟩ := clock_rank hg p q ht
  obtain ⟨hp,he⟩ := run_project ha
  simp only [stamp_zero,base_stamp,zero_add,sum_lengths] at hp he
  refine ⟨k,hk,a,on_domain hp,hp.finish_eq (field_joint s).fixed,he.symm,?_⟩
  let f := endpoint (k := k) (field (tick s)) (stamp 0 p)
  let g := fun b : Params (Vec s.2.1) k => (endpoint (field s) p b,∑ i, (b i).2)
  obtain ⟨df,hf⟩ := (field_joint (tick s)).word ha
  have eq : g =ᶠ[𝓝 a] unpack s.1 ∘ f := by
    filter_upwards [hf] with b hb
    obtain ⟨hx,hd⟩ := run_project hb
    change Run (field s) (base (stamp 0 p)) _ (base (f b)) at hx
    change f b 0 = stamp 0 p 0 + duration (List.ofFn b) at hd
    rw [base_stamp] at hx
    rw [stamp_zero,zero_add,sum_lengths] at hd
    exact Prod.ext (hx.finish_eq (field_joint s).fixed) hd.symm
  have d := (unpack s.1).hasFDerivAt.comp a
    (df.differentiableAt (by decide)).hasFDerivAt
  rw [(d.congr_of_eventuallyEq eq).fderiv]
  exact (unpack_surjective _).comp hr

end GC.Cert
