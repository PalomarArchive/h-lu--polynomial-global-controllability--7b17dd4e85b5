module

public import Bridge.Fractions
public import Bridge.Brouwer

/-! The parameter radius can be chosen from the reciprocals of positive
integers. Compactness permits one simultaneous rational perturbation of
the intercept and all columns of the affine family. -/
@[expose] public section
noncomputable section
open Filter Function Set Metric
open scoped Topology
namespace GC.Cert
variable {n m k : ℕ}

abbrev FParams (m k : ℕ) := Fin k → (Fin m → Fr) × Fr
abbrev Coeff (n m k : ℕ) := Params (Vec m) k × (Fin n → Params (Vec m) k)
abbrev FCoeff (n m k : ℕ) := FParams m k × (Fin n → FParams m k)

def readParams : FParams m k → Params (Vec m) k :=
  Pi.map (fun _ => Prod.map (Pi.map (fun _ => Fr.val)) Fr.val)

def readCoeff : FCoeff n m k → Coeff n m k :=
  Prod.map readParams (Pi.map fun _ => readParams)

theorem dense_params : DenseRange (readParams (m := m) (k := k)) :=
  DenseRange.piMap fun _ => (DenseRange.piMap fun _ => Fr.dense).prodMap Fr.dense

theorem dense_coeff : DenseRange (readCoeff (n := n) (m := m) (k := k)) :=
  dense_params.prodMap (DenseRange.piMap fun _ => dense_params)

def affine (c : Coeff n m k) (w : Vec n) := c.1 + ∑ i, w i • c.2 i

theorem affine_cont : Continuous (fun a : Coeff n m k × Vec n => affine a.1 a.2) := by
  unfold affine
  fun_prop

theorem rational_slice {F : Vec m → Vec n → Vec n} {p q : Vec n} (hf : JointAnalytic F)
    (hc : Cross F p q) :
    ∃ j k, ∃ c : FCoeff n m k, ∀ w, ‖w‖ ≤ 1 →
      Tracks F p q (mesh j) (affine (readCoeff c) w) w := by
  obtain ⟨k,a,L,h⟩ := hf.slice hc
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hε
  let ρ := mesh j
  have hρ : 0 < ρ := mesh_pos _
  let c : Coeff n m k := (a, fun i => L (ρ • Pi.single i 1))
  have e (w : Vec n) : affine c w = a + L (ρ • w) := by
    have hw : ∑ i : Fin n, w i • (ρ • (Pi.single i 1 : Vec n)) = ρ • w := by
      funext t
      simp [Finset.sum_apply,Pi.single_apply,mul_ite,mul_comm]
    rw [← hw,map_sum]
    simp [affine,c]
  let U := closedBall (0 : Vec n) 1
  let O := {z : Coeff n m k × Vec n | Tracks F p q ρ (affine z.1 z.2) z.2}
  have ho : IsOpen O :=
    (hf.tracks_open p q ρ).preimage (affine_cont.prodMk continuous_snd)
  have sub : {c} ×ˢ U ⊆ O := by
    rintro ⟨b,w⟩ ⟨rfl : b = c,hw⟩
    have hle : ‖ρ • w‖ ≤ ρ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hρ]
      apply mul_le_of_le_one_right hρ.le
      simpa [U,mem_closedBall] using hw
    have hm : ρ • w ∈ ball (0 : Vec n) ε := by
      rw [mem_ball,dist_zero_right]
      exact hle.trans_lt hj
    obtain ⟨y,hr,he⟩ := hb hm
    change Tracks F p q ρ (affine c w) w
    rw [e]
    exact ⟨y,hr,by linarith⟩
  obtain ⟨V,W,hv,_,hV,hW,hVW⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) ho sub
  obtain ⟨d,hd⟩ := dense_coeff.exists_mem_open hv ⟨_,hV (mem_singleton _)⟩
  exact ⟨j,k,d,fun w hw => hVW (show (readCoeff d,w) ∈ V ×ˢ W from
    ⟨hd,hW (by simpa [U,mem_closedBall] using hw)⟩)⟩

end GC.Cert
