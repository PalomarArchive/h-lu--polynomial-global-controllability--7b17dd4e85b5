module

public import Bridge.FamilyList

/-! The finite predicate used in the upper bound accepts a certificate
for a given radius iff the requested set of pairs has a finite cover by
interiors of rational boxes satisfying (4.2) with actual solutions on
the whole closed boxes. No restriction to relative interiors on a time
slice is needed, even for the singleton time interval. -/
@[expose] public section
noncomputable section
namespace GC.Cert
open Target Set Boxes Metric Denumerable
variable {s : System} {n j : ℕ}

/-- Each box has rational coordinates, nonempty interior and a fixed
rational affine family with a uniform strictly positive error margin. -/
def CoverUsing (s : System) (K : Set (PairSpace s.1)) (S : Set FamilyCode) :=
  ∃ L : Finset (Region s.1), (∀ d ∈ L, Supported s d ∧ d.2.2 ∈ S) ∧
    K ⊆ ⋃ d ∈ L, interior (outer d)

def FiniteCover (s : System) (K : Set (PairSpace s.1)) := CoverUsing s K univ

theorem cover_iff {K : Set (PairSpace s.1)} (hc : IsCompact K) (S : Set FamilyCode) :
    CoverUsing s K S ↔ ∀ z ∈ K, ∃ c : S, UniformFamily s c.val z 0 := by
  classical
  constructor
  · rintro ⟨L,hl,he⟩ z hz
    obtain ⟨d,hd,hz⟩ := mem_iUnion₂.mp (he hz)
    exact ⟨⟨_,(hl d hd).2⟩,supported_zero (hl d hd).1 (interior_subset hz)⟩
  · intro h
    let I := {d : Region s.1 // Supported s d ∧ d.2.2 ∈ S}
    let U : I → Set (PairSpace s.1) := fun d => interior (outer d.val)
    have hsub : K ⊆ ⋃ d, U d := by
      intro z hz
      obtain ⟨c,hc⟩ := h z hz
      obtain ⟨d,he,hi,hd⟩ := neighborhood hc
      exact mem_iUnion.mpr ⟨⟨d,hd,he.symm ▸ c.property⟩,inner_subset d hi⟩
    obtain ⟨t,ht⟩ := hc.elim_finite_subcover U (fun _ => isOpen_interior) hsub
    refine ⟨t.image Subtype.val,?_,?_⟩
    · intro d hd
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hd
      exact i.property
    · intro z hz
      obtain ⟨d,hd,hi⟩ := mem_iUnion₂.mp (ht hz)
      exact mem_iUnion₂.mpr ⟨d.val,Finset.mem_image_of_mem _ hd,hi⟩

theorem certificate_iff_cover (S : Set FamilyCode) {p q : PV} {A B : StreamR → Vec s.1} {K : Set (PairSpace s.1)}
    (ha : ∀ x w, vec (mix x w) s.1 p = A x) (hb : ∀ x w, vec (mix x w) s.1 q = B x)
    (hc : IsCompact K) (hk : (fun x => (A x,B x)) '' Cube = K) :
    (∃ d, certificate s p q d ∧ Uses S d) ↔ CoverUsing s K S := by
  rw [certificate_with,cover_iff hc,← hk]
  constructor
  · rintro h _ ⟨x,hx,rfl⟩
    obtain ⟨c,hh⟩ := h x hx
    refine ⟨c,(family_zero ..).mpr ?_⟩
    intro w hw
    have hm := (program_iff ..).mp (hh _ (extend_mem hw))
    rwa [ha,hb,take_extend] at hm
  · intro h x hx
    obtain ⟨c,hc⟩ := h _ ⟨x,hx,rfl⟩
    refine ⟨c,fun w hw => (program_iff ..).mpr ?_⟩
    rw [ha,hb]
    exact (family_zero ..).mp hc _ (take_mem hw _)

theorem sides_mem {x : StreamR} (hx : x ∈ Cube) :
    (side n j 0 x,side n j 1 x) ∈ ordinary n j := by
  have h (b : ℕ) : ‖side n j b x‖ ≤ radius j := by
    rw [pi_norm_le_iff_of_nonneg (radius_pos j).le]
    intro i
    rw [Real.norm_eq_abs,side,abs_mul,abs_of_pos (radius_pos _)]
    exact mul_le_of_le_one_right (radius_pos _).le (hx _)
  rw [ordinary,mem_closedBall_zero_iff,Prod.norm_def]
  exact max_le (h 0) (h 1)

theorem ordinary_using (s : System) (j : ℕ) (S : Set FamilyCode) :
    (∃ d, ordinaryTest s j d ∧ Uses S d) ↔ CoverUsing s (ordinary s.1 j) S := by
  apply certificate_iff_cover S (read_side _ _ _) (read_side _ _ _) (compact_ordinary _ _)
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact sides_mem hx
  · rintro ⟨p,q⟩ hz
    obtain ⟨x,hx,hp,hq,_⟩ := realize_pair hz (u := 0) (by simp)
    exact ⟨x,hx,Prod.ext hp hq⟩

def clocked (z : PairSpace n × ℝ) : PairSpace (n+1) :=
  (stamp 0 z.1.1,stamp z.2 z.1.2)

def timeSlice (n j : ℕ) := clocked '' Boxes.timed n j

theorem compact_slice (n j : ℕ) : IsCompact (timeSlice n j) := by
  have hs : Continuous (fun a : ℝ × Vec n => stamp a.1 a.2) := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [stamp_zero]; fun_prop
    · simp only [stamp_succ]; fun_prop
  exact (compact_timed _ _).image ((hs.comp (continuous_const.prodMk continuous_fst.fst)).prodMk
    (hs.comp (continuous_snd.prodMk continuous_fst.snd)))

theorem timed_using (s : System) (j : ℕ) (S : Set FamilyCode) :
    (∃ d, timedTest s j d ∧ Uses S d) ↔ CoverUsing (tick s) (timeSlice s.1 j) S := by
  apply certificate_iff_cover S (read_initial _ _) (read_final _ _) (compact_slice _ _)
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨((side s.1 j 0 x,side s.1 j 1 x),clock j (x (2*s.1))),
      ⟨sides_mem hx,?_⟩,rfl⟩
    exact clock_mem j (hx _)
  · rintro _ ⟨⟨⟨p,q⟩,t⟩,hz,rfl⟩
    obtain ⟨u,hu,ht⟩ := clock_onto (j := j) hz.2
    obtain ⟨x,hx,hp,hq,he⟩ := realize_pair hz.1 hu
    exact ⟨x,hx,by simp only [clocked,hp,hq,he,ht]⟩

theorem ordinary_finite_iff (s : System) (j : ℕ) :
    (∃ d, ordinaryTest s j d) ↔ FiniteCover s (ordinary s.1 j) := by
  rw [FiniteCover,← ordinary_using]
  exact exists_congr fun d => (and_iff_left (uses_all d)).symm

theorem timed_finite_iff (s : System) (j : ℕ) :
    (∃ d, timedTest s j d) ↔ FiniteCover (tick s) (timeSlice s.1 j) := by
  rw [FiniteCover,← timed_using]
  exact exists_congr fun d => (and_iff_left (uses_all d)).symm

theorem checked_covers :
    PrimrecPred freeCheck ∧ PrimrecPred timeCheck ∧ ∀ e j,
      let s := ofNat System e
      ((∃ d, freeCheck (e,j,d)) ↔ FiniteCover s (ordinary s.1 j)) ∧
      ((∃ d, timeCheck (e,j,d)) ↔ FiniteCover (tick s) (timeSlice s.1 j)) :=
  ⟨freeCheck_pr,timeCheck_pr,fun e j =>
    ⟨ordinary_finite_iff (ofNat System e) j,timed_finite_iff (ofNat System e) j⟩⟩

end GC.Cert
