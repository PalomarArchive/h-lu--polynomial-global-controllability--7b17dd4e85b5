module

public import Bridge.AC

/-! Linear coordinates and clearing denominators, A.4. The input is
rescaled along with time, so that the last coordinate vector stays fixed. -/
@[expose] public section
noncomputable section
open Set
namespace GC
variable {E G U V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : U → E → E} {H : V → G → G} {p q : E} {T a : ℝ}

theorem Segment.scale {f : E → E} {g : G → G} (e : E →L[ℝ] G) (ha : 0 < a)
    (he : ∀ x, g (e x) = a • e (f x)) (h : Segment f p T q) :
    Segment g (e p) (T/a) (e q) := by
  obtain ⟨ht,x,hp,hq,hx⟩ := h
  rw [div_eq_mul_inv]
  refine Segment.unscale (inv_pos.mpr ha) ⟨ht,e ∘ x,by simp [hp],by simp [hq],?_⟩
  intro s hs
  simpa only [Function.comp_apply,he,inv_smul_smul₀ ha.ne'] using
    e.hasFDerivAt.comp_hasDerivWithinAt s (hx _ hs)

theorem Reach.scale (e : E →L[ℝ] G) (ha : 0 < a) (r : U → V)
    (he : ∀ u x, H (r u) (e x) = a • e (F u x)) (h : Reach F p T q) :
    Reach H (e p) (T/a) (e q) := by
  obtain ⟨w,rfl,h⟩ := h
  induction h with
  | nil => simpa [duration] using Reach.refl H _
  | @cons x y z u d w _ hs _ ih =>
    rw [duration,add_div]
    exact (Reach.single (hs.scale e ha (he u))).trans ih

theorem scale_iff (e : E ≃L[ℝ] G) (ha : 0 < a) (r : U ≃ V)
    (he : ∀ u x, H (r u) (e x) = a • e (F u x)) :
    Reach H (e p) (T/a) (e q) ↔ Reach F p T q := by
  refine ⟨fun h => ?_, Reach.scale e.toContinuousLinearMap ha r he⟩
  have inv (u : V) (y : G) :
      F (r.symm u) (e.symm y) = a⁻¹ • e.symm (H u y) := by
    obtain ⟨v,rfl⟩ := r.surjective u
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [he,map_smul,inv_smul_smul₀ ha.ne']
    simp
  have k := h.scale e.symm.toContinuousLinearMap (inv_pos.mpr ha) r.symm inv
  simpa [div_inv_eq_mul,ha.ne'] using k

theorem time_properties (e : E ≃L[ℝ] G) (ha : 0 < a) (r : U ≃ V)
    (he : ∀ u x, H (r u) (e x) = a • e (F u x)) :
    (Global H ↔ Global F) ∧ (Prescribed H ↔ Prescribed F) := by
  have h (p q : E) (t : ℝ) := scale_iff (p := p) (q := q) (T := t) e ha r he
  constructor <;> constructor
  · intro k x y
    obtain ⟨s,hs,hxy⟩ := k (e x) (e y)
    exact ⟨s*a,mul_nonneg hs ha.le,(h _ _ _).mp (by rwa [mul_div_cancel_right₀ _ ha.ne'])⟩
  · intro k x y
    obtain ⟨u,rfl⟩ := e.surjective x
    obtain ⟨v,rfl⟩ := e.surjective y
    obtain ⟨s,hs,hxy⟩ := k u v
    exact ⟨s/a,div_nonneg hs ha.le,(h _ _ _).mpr hxy⟩
  · intro k x y t ht
    exact (h _ _ _).mp (k _ _ _ (div_pos ht ha))
  · intro k x y t ht
    obtain ⟨u,rfl⟩ := e.surjective x
    obtain ⟨v,rfl⟩ := e.surjective y
    simpa [ha.ne'] using (h u v _).mpr (k u v _ (mul_pos ht ha))

end GC
