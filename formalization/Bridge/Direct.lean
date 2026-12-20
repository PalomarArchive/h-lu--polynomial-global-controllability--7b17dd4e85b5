module

public import Bridge.DirectBounds
public import Bridge.BoxGuarantees

/-! Soundness of the short certificate. The bound on the derivative of
the deviation from a straight line is valid on a whole tube. We solve
the clipped equation, prove strict confinement there, and only then use
the endpoint map of the original system. -/
@[expose] public section
namespace GC.Cert.Direct
open Target Metric Set Denumerable

def horizon (b : Bool) (j : ℕ) := if b then j+1 else 1
def short (s : System) (b : Bool) (j : ℕ) (w : Witness) :=
  test s (j+1) (horizon b j) w.1 w.2.1 w.2.2.1 w.2.2.2

instance (s : System) (b : Bool) (j : ℕ) (w : Witness) : Decidable (short s b j w) := by
  unfold short; infer_instance

def trial (b : Bool) (q : Query) : Bool :=
  decide (short (ofNat System q.1) b q.2.1 (ofNat Witness q.2.2))

theorem trial_pr (b : Bool) : Primrec (trial b) := by
  apply PrimrecPred.decide
  unfold short horizon
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

noncomputable section
variable {s : System} {j J H R M a E n m : ℕ} {T : ℝ}

def input (M : ℕ) (w : Vec n) : Vec m :=
  fun i => if hi : i.val < n then (M:ℝ) * w ⟨i.val,hi⟩ else 0

theorem input_cont : Continuous (input (m := m) (n := n) M) := by
  apply continuous_pi
  intro i
  unfold input
  split_ifs <;> fun_prop

theorem input_bound {w : Vec n} (hw : ‖w‖ ≤ 1) : ‖input (m := m) M w‖ ≤ M := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  unfold input
  split
  · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    apply mul_le_of_le_one_right (by positivity)
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm w _).trans hw
  · simp

theorem estimate (h : test s J H R M a E)
    {w : Vec s.1} (hw : ‖w‖ ≤ 1) {x : Vec s.1} (hx : ‖x‖ ≤ R) :
    ‖field s (input M w) x - ((a:ℝ)*M) • w‖ ≤ E := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hc := h.2.2.2.2 i.val (List.mem_range.mpr i.isLt)
  have he := checked_row hx (input_bound (m := s.2.1) hw)
    (i.castLE h.1) hc
  have eq : input M w (i.castLE h.1) = (M:ℝ)*w i := by simp [input]
  rw [eq,← mul_assoc] at he
  rw [Real.norm_eq_abs]
  exact he

private theorem arc {p v : Vec n} {R B F : ℝ} {K : NNReal}
    {f : Vec n → Vec n} (hT : 0 ≤ T) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hl : LipschitzOnWith K f (closedBall 0 R))
    (he : ∀ z, ‖z‖ ≤ R → ‖f z - v‖ ≤ B) (hv : ‖v‖ ≤ F)
    (hi : ‖p‖ + T*(F+B) < R) :
    ∃ q, Segment f p T q ∧ ‖q - T • v - p‖ ≤ T*B := by
  let g := f ∘ Euler.clip hR
  obtain ⟨γ,hp,hγ⟩ := Euler.whole_arc (Euler.extension hR hl) hT p
  have hb (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖γ t - t • v - p‖ ≤ t*B := by
    have hd (u : ℝ) (hu : u ∈ Icc 0 T) :
        HasDerivWithinAt (fun s => γ s - s • v) (g (γ u) - v) (Icc 0 T) u := by
      apply (hγ u hu).sub
      simpa using ((hasDerivAt_id' u).smul_const v).hasDerivWithinAt (s := Icc 0 T)
    have hz (u : ℝ) (_ : u ∈ Icc 0 T) : ‖g (γ u) - v‖ ≤ B :=
      he _ (mem_closedBall_zero_iff.mp (Euler.clip_mem hR _))
    have hh := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le hd hz
      (left_mem_Icc.mpr hT) ht
    simpa only [hp,zero_smul,sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1,mul_comm] using hh
  have hstay (t : ℝ) (ht : t ∈ Icc 0 T) : ‖γ t‖ ≤ R := by
    have hF := (norm_nonneg v).trans hv
    have h₁ := norm_add_le (γ t - t • v - p) p
    rw [sub_add_cancel] at h₁
    have h₂ := norm_add_le (γ t - t • v) (t • v)
    rw [sub_add_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1] at h₂
    linarith [hb t ht, mul_le_mul_of_nonneg_left hv ht.1,
      mul_le_mul_of_nonneg_right ht.2 (add_nonneg hF hB)]
  refine ⟨γ T,⟨hT,γ,hp,rfl,fun t ht => ?_⟩,hb T (right_mem_Icc.mpr hT)⟩
  simpa only [Function.comp_apply,Euler.clip_eq hR (hstay t ht)] using hγ t ht

theorem one_piece (h : test s J H R M a E) (ht : 0 < T)
    (ht₀ : 1 ≤ T*H) (ht₁ : T ≤ H) {p q : Vec s.1}
    (hp : ‖p‖ ≤ J) (hq : ‖q‖ ≤ J) :
    ∃ u, Segment (field s u) p T q := by
  let A : ℝ := (a:ℝ)*M
  have hg : 2*(J:ℝ)*H + E < A := by unfold A; exact_mod_cast h.2.2.1
  have htube : (J:ℝ) + (H:ℝ)*(A+E) < R := by unfold A; exact_mod_cast h.2.2.2.1
  have hA : 0 < A := lt_of_le_of_lt (by positivity) hg
  have hR : 1 ≤ (R:ℝ) := by
    have h₀ : 0 < R := lt_of_le_of_lt (Nat.zero_le _) h.2.2.2.1
    exact_mod_cast h₀
  have hstrict : T*E + 2*J < T*A := by
    linarith [mul_lt_mul_of_pos_left hg ht, mul_le_mul_of_nonneg_left ht₀ (Nat.cast_nonneg J)]
  have inside : ‖p‖ + T*(A+E) < R := lt_of_le_of_lt
    (add_le_add hp (mul_le_mul_of_nonneg_right ht₁ (by positivity))) htube
  let W : Vec s.1 → Params (Vec s.2.1) 1 := fun w _ => (input M w,T)
  have hW : Continuous W := continuous_pi fun _ => input_cont.prodMk continuous_const
  have tracks (w : Vec s.1) (hw : ‖w‖ ≤ 1) : Tracks (field s) p q (T*A) (W w) w := by
    have hu : ‖input (m := s.2.1) M w‖ ≤ (R:ℝ) :=
      (input_bound hw).trans (Nat.cast_le.mpr h.2.1)
    have hl := (scaled_bounds (s := s) hu (d := 1) (by simpa using hR)).1
    simp only [one_smul] at hl
    have hv : ‖A • w‖ ≤ A := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hA]
      exact mul_le_of_le_one_right hA.le hw
    obtain ⟨z,hz,he⟩ := arc ht.le (Nat.cast_nonneg R) (Nat.cast_nonneg E) hl
      (fun _ hx => estimate h hw hx) hv inside
    refine ⟨z,?_,?_⟩
    · simp only [W,List.ofFn_succ,List.ofFn_zero]
      exact .cons ht hz (.nil _)
    · rw [mul_smul,show z-q-T • A • w = (z - T • A • w - p) + (p-q) by abel]
      exact lt_of_le_of_lt ((norm_add_le _ _).trans
        (add_le_add he ((norm_sub_le _ _).trans (add_le_add hp hq)))) (by linarith)
  obtain ⟨w,_,hw⟩ := (field_joint s).brouwer_parameter (mul_pos ht hA) hW tracks
  simp only [W,List.ofFn_succ,List.ofFn_zero] at hw
  obtain ⟨_,z,hz,hw⟩ := hw.split
  cases hw
  exact ⟨_,hz⟩


theorem short_transfer {b : Bool} {c : Witness}
    (h : short s b j c) {p q : Vec s.1} (hx : (p,q) ∈ Boxes.ordinary s.1 j)
    (ht : 1 / (horizon b j:ℝ) ≤ T) (ht' : T ≤ horizon b j) :
    ∃ u, Segment (field s u) p T q := by
  have hh : (0:ℝ) < horizon b j := by cases b <;> simp [horizon]; positivity
  have pos := lt_of_lt_of_le (one_div_pos.mpr hh) ht
  have he := mem_closedBall_zero_iff.mp hx
  rw [Prod.norm_def] at he
  have hbox : max ‖p‖ ‖q‖ ≤ (↑(j+1:ℕ):ℝ) := by simpa [Boxes.radius] using he
  exact one_piece h pos ((div_le_iff₀ hh).mp ht) ht' (max_le_iff.mp hbox).1 (max_le_iff.mp hbox).2

theorem trial_sound {b : Bool} {e j a : ℕ} (h : trial b (e,j,a) = true) :
    Covers (field (ofNat System e)) b j := by
  have hs : short (ofNat System e) b j (ofNat Witness a) := of_decide_eq_true h
  cases b
  · intro p q hx
    obtain ⟨u,hu⟩ := short_transfer hs hx (T := 1) (by simp [horizon]) (by simp [horizon])
    exact ⟨1,zero_le_one,(general_trajectory _ _ _ _).mp (Reach.single (u := u) hu)⟩
  · intro p q T hx
    obtain ⟨u,hu⟩ := short_transfer hs hx.1 (T := T)
      (by simpa [horizon,Boxes.radius] using hx.2.1)
      (by simpa [horizon,Boxes.radius] using hx.2.2)
    exact (general_trajectory _ _ _ _).mp (Reach.single (u := u) hu)

end
end GC.Cert.Direct
