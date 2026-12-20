module

public import Bridge.AC

/-! Definition 1.1 in terms of an explicit partition of a closed interval.
Each switch belongs to the piece on its right. The final endpoint belongs
to the last piece. The empty partition is available exactly at time zero.
All values at the finitely many switches can be normalized without
changing the differential equation almost everywhere. -/
@[expose] public section
noncomputable section
namespace GC.Frozen
open Set MeasureTheory Filter

variable {U E : Type*} {u : ℝ → U} {a T : ℝ} {w : Word U}

/-- The number of pieces, the real switching times and the
amplitudes can all vary with the requested transfer. -/
def Control (u : ℝ → U) (T : ℝ) :=
  ∃ (k : ℕ) (τ : Fin (k+1) → ℝ) (v : Fin k → U),
    τ 0 = 0 ∧ τ (Fin.last k) = T ∧ StrictMono τ ∧
    ∀ (i : Fin k) (t : ℝ),
      (t ∈ Ico (τ i.castSucc) (τ i.succ) ∨ (t = T ∧ i.succ = Fin.last k)) → u t = v i

theorem constant (v : U) (ht : 0 < T) : Control (fun _ => v) T := by
  refine ⟨1,![0,T],fun _ => v,rfl,rfl,Fin.strictMono_iff_lt_succ.mpr ?_,fun _ _ _ => rfl⟩
  intro i
  rw [Subsingleton.elim i 0]
  exact ht

theorem zero (u : ℝ → U) : Control u 0 := by
  refine ⟨0,fun _ => 0,Fin.elim0,rfl,rfl,Fin.strictMono_iff_lt_succ.mpr ?_,?_⟩
  · exact fun i => Fin.elim0 i
  · exact fun i => Fin.elim0 i

private def Half (u : ℝ → U) (a b : ℝ) (k : ℕ) :=
  ∃ (τ : Fin (k+1) → ℝ) (v : Fin k → U),
    τ 0 = a ∧ τ (Fin.last k) = b ∧ StrictMono τ ∧
    ∀ i, ∀ t ∈ Ico (τ i.castSucc) (τ i.succ), u t = v i

private theorem off_point (a : ℝ) : ∀ᵐ t : ℝ, t ≠ a := by rw [ae_iff]; simp

private theorem from_word (h : Plays u a w) :
    ∃ y, Half y a (a+duration w) w.length ∧ (∀ t < a, y t = u t) ∧ y =ᵐ[volume] u := by
  induction w generalizing a with
  | nil =>
    refine ⟨u,⟨fun _ => a,Fin.elim0,rfl,?_,Fin.strictMono_iff_lt_succ.mpr ?_,?_⟩,
      fun _ _ => rfl,EventuallyEq.rfl⟩
    · simp [duration]
    · exact fun i => Fin.elim0 i
    · exact fun i => Fin.elim0 i
  | cons z w ih =>
    rcases z with ⟨v,d⟩
    obtain ⟨hd,hu,hw⟩ := h
    obtain ⟨y,⟨τ,r,h₀,h₁,hm,hy⟩,hb,hae⟩ := ih hw
    let g (t : ℝ) := if t = a then v else y t
    let σ : Fin (w.length+1+1) → ℝ := Fin.cons a τ
    let s : Fin (w.length+1) → U := Fin.cons v r
    have had : a < a+d := lt_add_of_pos_right _ hd
    refine ⟨g,⟨σ,s,?_,?_,?_,?_⟩,?_,?_⟩
    · exact Fin.cons_zero _ _
    · change σ (Fin.last w.length).succ = a + (d + duration w)
      simp only [σ,Fin.cons_succ,h₁,add_assoc]
    · apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [σ,h₀] using had
      · simpa only [σ,← Fin.succ_castSucc,Fin.cons_succ] using Fin.strictMono_iff_lt_succ.mp hm j
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [σ,s,Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,h₀]
        intro t ht
        rcases ht.1.eq_or_lt with he | hl
        · simp [g,he]
        · rw [show g t = y t from ite_eq_right hl.ne',hb t ht.2,hu t ⟨hl,ht.2⟩]
      · simp only [σ,s,← Fin.succ_castSucc,Fin.cons_succ]
        intro t ht
        have hlt : a < t := had.trans_le (le_trans h₀.ge
          ((hm.monotone (Fin.zero_le j.castSucc)).trans ht.1))
        exact (show g t = y t from ite_eq_right hlt.ne').trans (hy j t ht)
    · intro t ht
      exact (show g t = y t from ite_eq_right ht.ne).trans (hb t (ht.trans had))
    · filter_upwards [hae,off_point a] with t he hne
      exact (show g t = y t from ite_eq_right hne).trans he

theorem control_of_plays (h : Plays u 0 w) :
    ∃ y, Control y (duration w) ∧ y =ᵐ[volume] u := by
  obtain ⟨y,hh,_,hae⟩ := from_word h
  rw [zero_add] at hh
  obtain ⟨τ,r,h₀,h₁,hm,hy⟩ := hh
  let last := if hk : 0 < w.length then r ⟨w.length-1,by omega⟩ else u 0
  let g (t : ℝ) := if t = duration w then last else y t
  refine ⟨g,⟨w.length,τ,r,h₀,h₁,hm,?_⟩,?_⟩
  · intro i t ht
    rcases ht with ht | ⟨rfl,hi⟩
    · have hlt := ht.2.trans_le ((hm.monotone (Fin.le_last i.succ)).trans h₁.le)
      exact (show g t = y t from ite_eq_right hlt.ne).trans (hy i t ht)
    · have hk : 0 < w.length := i.pos
      simp only [g,ite_true,last,dite_eq_left hk]
      have hlast : i.val+1 = w.length := congrArg Fin.val hi
      exact congrArg r (Fin.ext (show w.length-1 = i.val by omega))
  · filter_upwards [hae,off_point (duration w)] with t he hne
    exact (show g t = y t from ite_eq_right hne).trans he

private theorem from_partition {k : ℕ} {τ : Fin (k+1) → ℝ} {v : Fin k → U}
    (hm : StrictMono τ)
    (h : ∀ i, ∀ t ∈ Ico (τ i.castSucc) (τ i.succ), u t = v i) :
    ∃ w, w.length = k ∧ duration w = τ (Fin.last k) - τ 0 ∧ Plays u (τ 0) w := by
  induction k with
  | zero =>
    exact ⟨[],rfl,(sub_self (τ 0)).symm,trivial⟩
  | succ k ih =>
    let σ : Fin (k+1) → ℝ := fun i => τ i.succ
    let r : Fin k → U := fun i => v i.succ
    have hs : StrictMono σ := fun i j hij => hm (Fin.succ_lt_succ_iff.mpr hij)
    have hr : ∀ i, ∀ t ∈ Ico (σ i.castSucc) (σ i.succ), u t = r i := by
      intro i t ht
      apply h i.succ
      simpa only [σ,Fin.succ_castSucc] using ht
    obtain ⟨w,hl,hd,hp⟩ := ih hs hr
    have hpos : τ 0 < σ 0 := hm (Fin.succ_pos _)
    refine ⟨(v 0,σ 0 - τ 0)::w,by simp [hl],?_,sub_pos.mpr hpos,?_,?_⟩
    · simp only [duration,hd,σ,Fin.succ_last]; ring
    · rw [add_sub_cancel]
      exact fun t ht => h 0 t ⟨ht.1.le,ht.2⟩
    · rwa [add_sub_cancel]

theorem plays_of_control (h : Control u T) :
    ∃ w, duration w = T ∧ Plays u 0 w := by
  obtain ⟨k,τ,v,h₀,h₁,hm,hp⟩ := h
  obtain ⟨w,_,hd,hw⟩ := from_partition (v := v) hm (fun i t ht => hp i t (.inl ht))
  rw [h₁,h₀,sub_zero] at hd
  exact ⟨w,hd,h₀ ▸ hw⟩

theorem Control.nonneg (h : Control u T) : 0 ≤ T := by
  obtain ⟨_,hd,hp⟩ := plays_of_control h
  exact hd ▸ hp.nonneg

private theorem word_finite (h : Plays u a w) :
    (u '' Icc a (a + duration w)).Finite := by
  induction w generalizing a with
  | nil => simp [duration]
  | cons z w ih =>
    obtain ⟨hd,hu,hw⟩ := h
    refine (((ih hw).insert z.1).insert (u a)).subset ?_
    rintro _ ⟨t,ht,rfl⟩
    rcases ht.1.eq_or_lt with rfl | hl
    · exact mem_insert _ _
    apply mem_insert_of_mem
    rcases lt_or_ge t (a+z.2) with hlt|hle
    · rw [hu _ ⟨hl,hlt⟩]; exact mem_insert _ _
    · exact mem_insert_of_mem _ ⟨t,⟨hle,by simpa only [duration,add_assoc] using ht.2⟩,rfl⟩

theorem Control.finite (h : Control u T) : (u '' Icc 0 T).Finite := by
  obtain ⟨w,rfl,hw⟩ := plays_of_control h
  simpa using word_finite hw

theorem Control.bounded [Norm U] (h : Control u T) :
    ∃ M : ℝ, ∀ t ∈ Icc 0 T, ‖u t‖ ≤ M := by
  obtain ⟨M,hm⟩ := (h.finite.image (fun v => ‖v‖)).bddAbove
  exact ⟨M,fun t ht => hm ⟨u t,⟨t,ht,rfl⟩,rfl⟩⟩

/-- Already on any fixed nondegenerate interval the admissible
scalar amplitudes have no common upper bound. -/
theorem no_common_bound (ht : 0 < T) (M : ℝ) :
    ∃ u : ℝ → ℝ, Control u T ∧ ∀ t ∈ Icc 0 T, M < |u t| := by
  exact ⟨_,constant (M+1) ht,fun _ _ => (lt_add_one M).trans_le (le_abs_self _)⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def Steers (F : U → E → E) (p : E) (T : ℝ) (q : E) :=
  ∃ (u : ℝ → U) (γ : ℝ → E), Control u T ∧ γ 0 = p ∧ γ T = q ∧
    AbsolutelyContinuousOnInterval γ 0 T ∧
    ∀ᵐ t : ℝ ∂volume.restrict (Icc 0 T), HasDerivAt γ (F (u t) (γ t)) t

theorem steers_iff (F : U → E → E) (p : E) (T : ℝ) (q : E) :
    Steers F p T q ↔ Trajectory F p T q := by
  constructor
  · rintro ⟨u,γ,hu,hp,hq,hc,he⟩
    obtain ⟨w,hd,hw⟩ := plays_of_control hu
    exact ⟨w,u,γ,hd,hw,hp,hq,hc,(ae_restrict_iff' measurableSet_Icc).mp he⟩
  · rintro ⟨w,u,γ,rfl,hu,hp,hq,hc,he⟩
    obtain ⟨y,hy,hae⟩ := control_of_plays hu
    refine ⟨y,γ,hy,hp,hq,hc,(ae_restrict_iff' measurableSet_Icc).mpr ?_⟩
    filter_upwards [hae,he] with t ht hd
    rwa [ht]

end GC.Frozen
