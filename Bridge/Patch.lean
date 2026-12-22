module

public import Bridge.Path
public import Bridge.Simulation
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Positive-time part of Lemma 5.1 as needed in A.1. Maximize the
dimension of an immersed patch *inside* the actual set of backward endpoints.
An extra duration transverse at zero stays transverse at small positive times. -/
@[expose] public section
noncomputable section
open Filter Function Set Module
open scoped Topology
namespace GC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]

def Touch (φ : D → E) (a : D) (v : E) := ∃ w, fderiv ℝ φ a w = v

def Tangent (φ : D → E) (a : D) (f : E → E) :=
  ∀ᶠ b in 𝓝 a, Touch φ b (f (φ b))

/-- Parametric C² formulation of the obstruction to a proper tangent patch.
There is no mention of local reachability. -/
def NoPatch {U : Type*} (F : U → E → E) :=
  ∀ (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    (φ : D → E) (a : D), ContDiffAt ℝ 2 φ a → Injective (fderiv ℝ φ a) →
    (∀ u, Tangent φ a (F u)) → Surjective (fderiv ℝ φ a)

namespace Patch
def Good (S : Set E) (φ : D → E) (a : D) :=
  ContDiffAt ℝ 2 φ a ∧ Injective (fderiv ℝ φ a) ∧ ∀ᶠ b in 𝓝 a, φ b ∈ S

def HasDimension (S : Set E) (n : ℕ) : Prop :=
  ∃ (D : Type) (_ : NormedAddCommGroup D) (_ : NormedSpace ℝ D) (_ : FiniteDimensional ℝ D)
    (φ : D → E) (a : D), finrank ℝ D = n ∧ Good S φ a

variable {φ : D → E} {a : D} {S : Set E}

omit [FiniteDimensional ℝ D] in
theorem transverse (A : D →L[ℝ] E) (v : E) (hi : Injective A)
    (hv : ¬∃ w, A w = v) (B : D × ℝ →L[ℝ] E)
    (hb : ∀ z, B z = A z.1 + z.2 • v) : Injective B := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨w,t⟩ h
  rw [hb] at h
  change A w + t • v = 0 at h
  by_cases ht : t = 0
  · subst t
    have hw : w = 0 := hi (by simpa using h)
    subst w
    rfl
  · apply False.elim
    apply hv
    refine ⟨t⁻¹ • (-w),?_⟩
    rw [map_smul,map_neg,neg_eq_of_add_eq_zero_right h,inv_smul_smul₀ ht]

theorem persistent (h : Good S φ a) : ∀ᶠ b in 𝓝 a, Good S φ b := by
  have h1 := h.1.continuousAt_fderiv (by decide)
  have h2 : ∀ᶠ b in 𝓝 a, Injective (fderiv ℝ φ b) :=
    h1.preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds h.2.1)
  filter_upwards [h.1.eventually (by decide),h2,h.2.2.eventually_nhds]
    with b hb hi hs using ⟨hb,hi,hs⟩

theorem extend (h : Good S φ a) {V : E × ℝ → E}
    (hv : ContDiffAt ℝ 2 V (φ a,0))
    (htrans : ¬Touch φ a (V (φ a,0)))
    (hs : ∀ᶠ z in 𝓝 (φ a,(0:ℝ)), z.1 ∈ S → 0 < z.2 → z.1 + z.2 • V z ∈ S) :
    HasDimension S (finrank ℝ D + 1) := by
  let b : D × ℝ := (a,0)
  let j := fun z : D × ℝ => (φ z.1,z.2)
  let ψ := fun z : D × ℝ => φ z.1 + z.2 • V (j z)
  have dφ : ContDiffAt ℝ 2 (fun z : D × ℝ => φ z.1) b := h.1.comp b contDiffAt_fst
  have dj : ContDiffAt ℝ 2 j b := dφ.prodMk contDiffAt_snd
  have dv : ContDiffAt ℝ 2 (V ∘ j) b := hv.comp b dj
  have dψ : ContDiffAt ℝ 2 ψ b := dφ.add (contDiffAt_snd.smul dv)
  have hi : Injective (fderiv ℝ ψ b) := by
    apply transverse _ _ h.2.1 htrans
    have d := ((h.1.differentiableAt (by decide)).hasFDerivAt.comp b
      hasFDerivAt_fst).add (hasFDerivAt_snd.smul (dv.differentiableAt (by decide)).hasFDerivAt)
    intro z
    change fderiv ℝ ((φ ∘ Prod.fst) + (Prod.snd : D × ℝ → ℝ) • (V ∘ j)) b z = _
    rw [d.fderiv]
    simp [b,j]
  have ho : ∀ᶠ z in 𝓝 b, Injective (fderiv ℝ ψ z) :=
    (dψ.continuousAt_fderiv (by decide)).preimage_mem_nhds
      (ContinuousLinearMap.isOpen_injective.mem_nhds hi)
  have he : ∀ᶠ z in 𝓝 b, 0 < z.2 → ψ z ∈ S := by
    filter_upwards [dj.continuousAt.tendsto.eventually hs,
      (continuousAt_fst (p := b)).tendsto.eventually h.2.2] with z hz hw using hz hw
  have hp : ∀ᶠ z in 𝓝 b, 0 < z.2 → Good S ψ z := by
    filter_upwards [dψ.eventually (by decide),ho,he.eventually_nhds] with z hz hz' hnear
    intro hpos
    exact ⟨hz,hz',hnear.mp (by
      filter_upwards [(continuousAt_snd (p := z)).tendsto.eventually (lt_mem_nhds hpos)]
        with u hu H using H hu)⟩
  have hl : Tendsto (fun t : ℝ => (a,t)) (𝓝[>] 0) (𝓝 b) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  obtain ⟨t,ht,hpos⟩ := ((hl.eventually hp).and
    (eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0))).exists
  exact ⟨D × ℝ, inferInstance, inferInstance, inferInstance, ψ, (a,t),
    by rw [finrank_prod,finrank_self],ht hpos⟩

variable [FiniteDimensional ℝ E]

theorem maximum (h : S.Nonempty) :
    ∃ n, HasDimension S n ∧ ¬HasDimension S (n+1) := by
  let s := {n | HasDimension S n}
  have hn : s.Nonempty := by
    obtain ⟨x,hx⟩ := h
    refine ⟨_, Fin 0 → ℝ, inferInstance, inferInstance, inferInstance, fun _ => x, 0,
      rfl,contDiffAt_const,?_,Eventually.of_forall fun _ => hx⟩
    exact fun a b _ => Subsingleton.elim a b
  have hb : BddAbove s := by
    refine ⟨finrank ℝ E,?_⟩
    rintro n ⟨D,_,_,_,φ,a,rfl,ha⟩
    exact LinearMap.finrank_le_finrank_of_injective
      (f := (fderiv ℝ φ a).toLinearMap) ha.2.1
  exact ⟨sSup s,Nat.sSup_mem hn hb,fun he => Nat.not_succ_le_self _ (le_csSup hb he)⟩

/-- Every nonempty set locally preserved by the positive pieces contains
an open set, provided no lower dimensional patch is tangent to all fields. -/
theorem has_interior {U : Type*} {F : U → E → E} (hf : ∀ u, OnPaths (F u))
    (hn : NoPatch F) (hne : S.Nonempty)
    (hs : ∀ u x, x ∈ S → ∀ᶠ z in 𝓝 (x,(0:ℝ)), z.1 ∈ S → 0 < z.2 →
      ∀ y, Segment (F u) z.1 z.2 y → y ∈ S) : (interior S).Nonempty := by
  obtain ⟨_,⟨D,_,_,_,φ,a,rfl,ha⟩,hmax⟩ := maximum hne
  have tangent (u : U) : Tangent φ a (F u) := by
    filter_upwards [persistent ha] with b hb
    by_contra h
    obtain ⟨V,hv,e,hr⟩ := (hf u).flow (φ b)
    refine hmax (extend hb hv (by rwa [e]) ?_)
    filter_upwards [hr,hs u (φ b) hb.2.2.self_of_nhds] with z hz hz'
      using fun h₁ h₂ => hz' h₁ h₂ _ (hz h₂)
  have hsur := hn D φ a ha.1 ha.2.1 tangent
  have hD := ha.1.hasStrictFDerivAt (ha.1.differentiableAt (by decide)).hasFDerivAt (by decide)
  refine ⟨φ a,mem_interior_iff_mem_nhds.mpr ?_⟩
  rw [← hD.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hsur)]
  exact ha.2.2

end Patch

variable {U : Type*} {F : U → E → E}

/-- Clock augmentation, with the clock *last*. -/
def aug (F : U → E → E) (u : U) (x : E × ℝ) := (F u x.1,(1:ℝ))

def Past (F : U → E → E) (q : E) (T : ℝ) : Set (E × ℝ) :=
  {z | 0 < z.2 ∧ Reach (back F) q (T-z.2) z.1}

theorem reverse_piece {u : U} {x y : E × ℝ} {d : ℝ}
    (h : Segment (back (aug F) u) x d y) :
    y.2 = x.2 - d ∧ Segment (back F u) x.1 d y.1 := by
  obtain ⟨hd,γ,rfl,rfl,hγ⟩ := h
  refine ⟨?_,hd,fun s => (γ s).1,rfl,rfl,fun s hs => deriv_fst (hγ _ hs)⟩
  have k : Solves (fun _ : ℝ => -1) d (fun s => (γ s).2) :=
    fun s hs => deriv_snd (hγ _ hs)
  have l : Solves (fun _ : ℝ => -1) d (fun s => (γ 0).2 - s) :=
    fun s _ => ((hasDerivAt_id' s).const_sub _).hasDerivWithinAt
  exact Solves.unique contDiff_const k l (by simp) ⟨hd,le_rfl⟩

variable [FiniteDimensional ℝ E]

theorem past_open (hf : ∀ u, OnPaths (F u)) (hn : NoPatch (aug F))
    (q : E) (T : ℝ) (ht : 0 < T) : (interior (Past F q T)).Nonempty := by
  have hneg : NoPatch (back (aug F)) := by
    intro D _ _ _ φ a hd hi h
    apply hn D φ a hd hi
    intro u
    filter_upwards [h u] with b hb
    obtain ⟨w,hw⟩ := hb
    exact ⟨-w,by simp [hw,back]⟩
  have hpath (u : U) : OnPaths (back (aug F) u) :=
    (((hf u).comp OnPaths.fst).pair (OnPaths.const 1)).neg
  refine Patch.has_interior hpath hneg ⟨(q,T),ht,by simpa using Reach.refl (back F) q⟩ ?_
  intro u x hx
  have hc : Continuous (fun z : (E × ℝ) × ℝ => z.1.2 - z.2) := by fun_prop
  have hpos : 0 < x.2 - 0 := by simpa using hx.1
  filter_upwards [(hc.tendsto (x,0)).eventually (lt_mem_nhds hpos)] with z hz
  intro h _ y hy
  obtain ⟨he,hs⟩ := reverse_piece hy
  refine ⟨he.symm ▸ hz,?_⟩
  rw [he,show T - (z.1.2 - z.2) = T - z.1.2 + z.2 by ring]
  exact h.2.trans (Reach.single hs)

/-- The A.1 criterion with local reachability *derived*, not assumed. -/
theorem exact_arrival (hf : ∀ u, OnPaths (F u)) (hn : NoPatch (aug F))
    (p q : E) (T : ℝ) (ht : 0 < T)
    (hd : ∀ x s, 0 < s → (x,s) ∈ Joint F p) : Reach F p T q := by
  obtain ⟨⟨z,s⟩,hz⟩ := past_open hf hn q T ht
  have h := mem_closure_iff_frequently.mp (hd z s (interior_subset hz).1)
  obtain ⟨⟨x,t⟩,hx,hb⟩ := (h.and_eventually (mem_interior_iff_mem_nhds.mp hz)).exists
  have h₁ : Reach F p t x := hx
  have h₂ : Reach (back F) q (T-t) x := hb.2
  simpa using h₁.trans h₂.backwards

end GC
