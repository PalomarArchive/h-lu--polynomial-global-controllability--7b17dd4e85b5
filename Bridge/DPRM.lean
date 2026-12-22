module

public import Bridge.ProjectionCode
public import Hilbert10.DPRM
public import Hilbert10.NormalForm

/-! Lemma 3.1. Use DPRM once for the entire binary initial-segment
relation. All choices of presentation precede specialization in the input. -/

@[expose] public section
namespace GC.Arithmetic
open Test Test.Codes

theorem prefix_presentation : GC.Quad.Presented (GC.Quad.fiber Prefix) := by
  have h (i : Fin 2) : Primrec fun v : Fin 2 → ℕ => v i :=
    Primrec.fin_app.comp Primrec.id (Primrec.const i)
  have re : REPred (fun v : Fin 2 → ℕ => Prefix (v 0) (v 1)) :=
    Partrec.comp prefix_re ((h 0).pair (h 1)).to_comp
  obtain ⟨m,p,hp⟩ := (Hilbert10.dioph_iff_exists_fin_mvPolynomial _).mp
    (Hilbert10.REPred.dioph re)
  exact GC.Quad.represent p hp

/-- Only the signed coefficient in slot zero depends on e. In particular
the off-diagonal convention is fixed before the bilinear test of §3.2. -/
theorem pinned_prefix :
    ∃ (d ℓ : ℕ) (r : Fin (d+1)) (tail : ℕ),
      r.val = 1 ∧ 0 < d ∧ 0 < ℓ ∧
      (∀ e j, GC.Quad.Triangular (matrices d ℓ (pinCode tail e) j)) ∧
      GC.Quad.Realizes Prefix (fun e => matrices d ℓ (pinCode tail e)) r := by
  obtain ⟨d,ℓ,r,b,hr,hA,h⟩ := GC.Quad.specialize prefix_presentation
  exact ⟨d,ℓ+1,r,b,hr,by omega,Nat.succ_pos _,hA,h⟩

/-- One primitive recursive function to matrix codes. The first
nonhomogeneous coordinate projects to exactly the valid prefix lengths. -/
theorem prefix_matrices :
    ∃ (d ℓ : ℕ) (r : Fin (d+1)) (a : ℕ → ℕ), r.val = 1 ∧ Primrec a ∧
    GC.Quad.Realizes Prefix (fun e => matrices d ℓ (a e)) r := by
  obtain ⟨d,ℓ,r,b,hr,_,_,_,h⟩ := pinned_prefix
  exact ⟨d,ℓ,r,_,hr,pinCode_prim b,h⟩

theorem total_of_prefix {d ℓ b : ℕ} {r : Fin (d+1)}
    (h : GC.Quad.Realizes Prefix (fun e => matrices d ℓ (pinCode b e)) r) (e : ℕ) :
    Total e ↔ Unbounded (matrices d ℓ (pinCode b e)) r := by
  rw [← unbounded_iff_total]
  apply forall_congr'
  intro B
  constructor
  · rintro ⟨N,hN,hp⟩
    obtain ⟨k,hk,e⟩ := (h e N).mpr ⟨N,rfl,hp⟩
    exact ⟨k,hk,by rw [e,abs_of_nonneg (by positivity)]; exact_mod_cast hN⟩
  · rintro ⟨k,hk,hl⟩
    obtain ⟨N,hn,hp⟩ := (h e _).mp ⟨k,hk,rfl⟩
    rw [hn,abs_of_nonneg (by positivity)] at hl
    exact ⟨N,by exact_mod_cast hl,hp⟩

theorem total_matrices :
    ∃ (d ℓ : ℕ) (r : Fin (d+1)) (a : ℕ → ℕ), r.val = 1 ∧ Primrec a ∧
    ∀ e, Total e ↔ Unbounded (matrices d ℓ (a e)) r := by
  obtain ⟨d,ℓ,r,b,hr,_,_,_,h⟩ := pinned_prefix
  exact ⟨d,ℓ,r,_,hr,pinCode_prim b,total_of_prefix h⟩

theorem lemma_3_1 :
    ∃ (d ℓ : ℕ) (r : Fin (d+1)), r.val = 1 ∧
      Complete Pi2 (fun e => Unbounded (matrices d ℓ e) r) ∧
      Complete Sigma2 (fun e => ¬Unbounded (matrices d ℓ e) r) := by
  obtain ⟨d,ℓ,r,a,hr,ha,h⟩ := total_matrices
  have hc : Complete Pi2 (fun e => Unbounded (matrices d ℓ e) r) :=
    ⟨projection_pi ℓ r,fun P hp => (total_hard P hp).trans ⟨a,ha.to_comp,h⟩⟩
  exact ⟨d,ℓ,r,hr,hc,complement hc⟩

/-- Both classifications on Construction 3.2 indexed by arbitrary
matrices of one fixed shape. -/
theorem damped_complete :
    ∃ (d ℓ : ℕ) (r : Fin (d+1)), r.val = 1 ∧
      Complete Pi2 (fun e => Global (damped (matrices d ℓ e) r)) ∧
      Complete Sigma2 (fun e => ¬Global (damped (matrices d ℓ e) r)) ∧
      Complete Pi2 (fun e => Prescribed (damped (matrices d ℓ e) r)) ∧
      Complete Sigma2 (fun e => ¬Prescribed (damped (matrices d ℓ e) r)) := by
  obtain ⟨d,ℓ,r,hr,yes,no⟩ := lemma_3_1
  refine ⟨d,ℓ,r,hr,?_⟩
  simp only [(proposition_3_4 _ _).1,(proposition_3_4 _ _).2]
  exact ⟨yes,no,yes,no⟩

end GC.Arithmetic
