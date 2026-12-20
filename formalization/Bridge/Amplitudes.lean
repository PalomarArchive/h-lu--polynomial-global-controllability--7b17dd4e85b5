module

public import Bridge.Integer

/-! A direct rational-amplitude upgrade for the folded family.
Positive real durations remain unrestricted. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace GC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : ℝ → E → E} {p q r : E} {t T : ℝ}

def rational (F : ℝ → E → E) (a : ℚ) := F a

/-- Approximate *one* amplitude without varying the duration, using
existence and continuous dependence, including around a finite-time arc. -/
theorem rational_append (hF : ContDiff ℝ 1 (Function.uncurry F))
    (h : (q,t) ∈ Joint (rational F) p) {u : ℝ} (hs : Segment (F u) q T r) :
    (r,t+T) ∈ Joint (rational F) p := by
  let H := fun ε x => F (u + ε) x
  have hc : ContDiff ℝ 1 (Function.uncurry H) :=
    hF.comp (show ContDiff ℝ 1 (fun z : ℝ × E => (u + z.1,z.2)) by fun_prop)
  have h0 : Segment (H 0) q T r := by simpa [H] using hs
  obtain ⟨w,hw,hseg⟩ := Segment.perturb hc h0 (z := fun _ => q) tendsto_const_nhds
  by_contra he
  have hop : IsOpen (Joint (rational F) p)ᶜ := isClosed_closure.isOpen_compl
  have hev := (hw.prodMk_nhds (tendsto_const_nhds (x := t+T))).eventually
    (hop.eventually_mem he)
  obtain ⟨b,hb,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hseg.and hev)
  obtain ⟨a,ha,hb'⟩ := exists_rat_btwn (lt_add_of_pos_right u (show 0 < b from hb))
  obtain ⟨h₁,h₂⟩ := hsub (show (a:ℝ)-u ∈ Ioo 0 b from ⟨by linarith,by linarith⟩)
  have hk : Segment (rational F a) q T (w (a-u)) := by
    simpa [H,rational] using h₁
  have hf : ContDiff ℝ 1 (rational F a) :=
    hF.comp (show ContDiff ℝ 1 (fun x : E => ((a:ℝ),x)) by fun_prop)
  exact h₂ (Joint.append h hf hk)

theorem rational_dense (hF : ContDiff ℝ 1 (Function.uncurry F)) (h : Reach F p T q) :
    (q,T) ∈ Joint (rational F) p := by
  obtain ⟨w,rfl,hw⟩ := h
  have start : (p,(0:ℝ)) ∈ Joint (rational F) p :=
    subset_closure (s := forward _ _) (Reach.refl _ _)
  suffices ∀ t, (p,t) ∈ Joint (rational F) p →
      (q,t + duration w) ∈ Joint (rational F) p by simpa using this 0 start
  suffices ∀ z t, (p,t) ∈ Joint (rational F) z →
      (q,t + duration w) ∈ Joint (rational F) z from this p
  clear start
  induction hw with
  | nil => simp [duration]
  | cons _ hs _ ih =>
    intro z t h
    simpa [duration,add_assoc] using ih z _ (rational_append hF h hs)

theorem rational_prescribed (hF : ContDiff ℝ 1 (Function.uncurry F))
    (hp : ∀ u, OnPaths (F u)) (hn : NoPatch (aug F))
    (ha : ∀ u x, F u x = F 0 x + u • (F 1 x - F 0 x))
    (h : Prescribed F) : Prescribed (rational F) := by
  have hpatch : NoPatch (aug (rational F)) := by
    intro D _ _ _ φ a hd hi ht
    apply hn D φ a hd hi
    intro u
    have hz : ∀ v : ℚ, aug (rational F) v = aug F v := fun _ => rfl
    have zero : Tangent φ a (aug F 0) := by simpa only [hz,Rat.cast_zero] using ht 0
    have one : Tangent φ a (aug F 1) := by simpa only [hz,Rat.cast_one] using ht 1
    filter_upwards [zero,one] with b hb hb'
    have e : aug F u (φ b) = aug F 0 (φ b) + u • (aug F 1 (φ b) - aug F 0 (φ b)) := by
      simp only [aug,Prod.mk_add_mk,Prod.mk_sub_mk,Prod.smul_mk,sub_self,smul_zero,add_zero]
      rw [ha u]
    rw [e]
    exact hb.add ((hb'.sub hb).smul u)
  exact fun x y t ht => exact_arrival (fun u => hp _) hpatch x y t ht
    (fun z s hs => rational_dense hF (h x z s hs))

namespace Multi
variable {n m p : ℕ} (S : Multi n m) (h : m ≤ p*2)

theorem rational_fold (hn : NoPatch (aug S.field)) (hc : Prescribed S.field) :
    Prescribed (rational (S.plant h).folded) := by
  let P := S.plant h
  have hp : ContDiff ℝ 1 (Function.uncurry P.folded) := by
    have hg := P.smooth
    unfold Function.uncurry Plant.folded Plant.coast Plant.multi Plant.B
    fun_prop
  have ht : NoPatch (aug P.multi) := by
    intro D _ _ _ φ a hd hi hs
    apply hn D φ a hd hi
    intro u
    obtain ⟨y,rfl⟩ := cut_surj h u
    exact hs y
  apply rational_prescribed hp (P.paths (Poly.paths_vec S.hg))
    (P.fold_noPatch rfl rfl ht) _ (S.fold_positive h hn hc)
  intro u x
  simp [Plant.folded,Prod.mk_add_mk,Prod.mk_sub_mk,Prod.smul_mk]

/-- Integerization preserves rational amplitudes. No bound on their
denominators, on the amplitudes, or on the number of pieces is used. -/
theorem scaled_rational {a : ℕ} (ha : 0 < a)
    (hn : NoPatch (aug S.field)) (hc : Prescribed S.field) :
    Prescribed (rational (lastSystem (S.scaled h a))) := by
  have hp : (0:ℝ) < a := by positivity
  let e := coords n p
  let H := rational (lastSystem (S.scaled h a))
  have he (v : ℚ) (z : Space n p) :
      H ((a:ℚ)*v) (e z) = (a:ℝ) • e (rational (S.plant h).folded v z) := by
    simpa [H,e,rational] using S.scaled_field h a v z
  intro x y T ht
  have k := (S.rational_fold h hn hc (e.symm x) (e.symm y) (T*a) (mul_pos ht hp)).scale
    e.toContinuousLinearMap hp (fun v => (a:ℚ)*v) he
  simpa [hp.ne',H] using k

end Multi
end GC
