module

public import Bridge.Certificate

/-! Section 4.2. A strict rational family at a single pair works on a
product of rational closed boxes, with a uniform positive margin and the
original pair in its interior. The ambient coordinates may include clocks. -/
@[expose] public section
noncomputable section
namespace GC.Cert
open Target Set Filter Metric Function
open scoped Topology ContDiff
variable {s : System} {n : ℕ}

abbrev PairSpace (n : ℕ) := Vec n × Vec n
abbrev Center (n : ℕ) := (Fin n → Fr) × (Fin n → Fr)
def centerVal (n : ℕ) : Center n → PairSpace n :=
  Prod.map (Pi.map fun _ => Fr.val) (Pi.map fun _ => Fr.val)

theorem center_dense (n : ℕ) : DenseRange (centerVal n) :=
  (DenseRange.piMap fun _ => Fr.dense).prodMap (DenseRange.piMap fun _ => Fr.dense)

abbrev Region (n : ℕ) := Center n × ℕ × FamilyCode

/-- In the product maximum norm this is a Cartesian product of closed
boxes with rational endpoints in each coordinate. -/
def outer (d : Region n) := closedBall (centerVal n d.1) (mesh d.2.1)
def inner (d : Region n) := ball (centerVal n d.1) (mesh d.2.1)

theorem inner_subset (d : Region n) : inner d ⊆ interior (outer d) :=
  interior_maximal ball_subset_closedBall isOpen_ball

theorem center_in (d : Region n) : centerVal n d.1 ∈ inner d :=
  mem_ball_self (mesh_pos _)

theorem outer_iff (d : Region n) (z : PairSpace n) :
    z ∈ outer d ↔ (∀ i, |z.1 i - (d.1.1 i).val| ≤ mesh d.2.1) ∧
      (∀ i, |z.2 i - (d.1.2 i).val| ≤ mesh d.2.1) := by
  simp only [outer,mem_closedBall,Prod.dist_eq,max_le_iff,dist_pi_le_iff (mesh_pos _).le,
    Real.dist_eq,centerVal,Prod.map,Pi.map]

def UniformFamily (s : System) (c : FamilyCode) (z : PairSpace s.1) (δ : ℝ) :=
  ∀ w : Vec s.1, ‖w‖ ≤ 1 →
    ∃ y, Run (field s) z.1 (play s.2.1 c.2 w) y ∧ ‖y - z.2 - mesh c.1 • w‖ + δ < mesh c.1

def Supported (s : System) (d : Region s.1) :=
  ∀ z ∈ outer d, UniformFamily s d.2.2 z (mesh d.2.1)

theorem family_zero (c : FamilyCode) (z : PairSpace s.1) :
    UniformFamily s c z 0 ↔ ∀ w, ‖w‖ ≤ 1 → Within (field s) z.1 z.2 c.1 c.2 w := by
  simp only [UniformFamily,Within,add_zero]

private abbrev ParamSpace (n : ℕ) := (PairSpace n × ℝ) × Vec n

private def validAt (s : System) (c : FamilyCode) (u : ParamSpace s.1) :=
  ∃ y, Run (field s) u.1.1.1 (play s.2.1 c.2 u.2) y ∧
    ‖y - u.1.1.2 - mesh c.1 • u.2‖ + u.1.2 < mesh c.1

private theorem valid_open (s : System) (c : FamilyCode) :
    IsOpen {u | validAt s c u} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro a ⟨y,hy,hlt⟩
  let x := fun u : ParamSpace s.1 => u.1.1.1
  let W : ParamSpace s.1 → Params (Vec s.2.1) c.2.length :=
    fun u i => letter s.2.1 u.2 (c.2.get i)
  have eq (u) : List.ofFn (W u) = play s.2.1 c.2 u.2 := by
    unfold W play
    rw [List.ofFn_comp' c.2.get (letter s.2.1 u.2),List.ofFn_get]
  let f := fun u => finish (field s) (x u) (List.ofFn (W u))
  have hh : Run (field s) (x a) (List.ofFn (W a)) y := by rw [eq]; exact hy
  have dx : ContDiffAt ℝ ω x a := by unfold x; fun_prop
  have dW : ContDiffAt ℝ ω W a := by unfold W letter lin; fun_prop
  obtain ⟨df,hr⟩ := (field_joint s).family dx dW hh
  have dy : f a = y := hh.finish_eq (field_joint s).fixed
  have hc : ContinuousAt f a := df.continuousAt
  have he : ContinuousAt (fun u => ‖f u - u.1.1.2 - mesh c.1 • u.2‖ + u.1.2) a := by
    fun_prop
  have hl := he.eventually_lt (continuousAt_const (y := mesh c.1))
    (by simpa only [dy] using hlt)
  filter_upwards [hr,hl] with u hu hw
  exact ⟨f u,by rw [← eq]; exact hu,hw⟩

theorem family_open (s : System) (c : FamilyCode) :
    IsOpen {z : PairSpace s.1 × ℝ | UniformFamily s c z.1 z.2} := by
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  let U := closedBall (0 : Vec s.1) 1
  have sub : {a} ×ˢ U ⊆ {u | validAt s c u} := by
    rintro ⟨z,w⟩ ⟨h : z = a,hw⟩
    subst z
    exact ha w (mem_closedBall_zero_iff.mp hw)
  obtain ⟨V,W,hv,_,hV,hW,h⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) (valid_open s c) sub
  apply Filter.mem_of_superset (hv.mem_nhds (hV (mem_singleton _)))
  exact fun z hz w hw => h (show (z,w) ∈ V ×ˢ W from ⟨hz,hW (mem_closedBall_zero_iff.mpr hw)⟩)

/-- Choose the rational radius to also serve as a strict tracking margin. -/
theorem neighborhood {c : FamilyCode} {z : PairSpace s.1} (h : UniformFamily s c z 0) :
    ∃ d : Region s.1, d.2.2 = c ∧ z ∈ inner d ∧ Supported s d := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp
    ((family_open s c).mem_nhds (x := (z,0)) h)
  obtain ⟨i,hi⟩ := exists_nat_one_div_lt (half_pos hε)
  have hm : mesh i < ε/2 := hi
  obtain ⟨v,hv⟩ := (center_dense _).exists_dist_lt z (mesh_pos i)
  refine ⟨(v,i,c),rfl,hv,fun y hy => ?_⟩
  have hc : dist y (centerVal _ v) ≤ mesh i := mem_closedBall.mp hy
  have hz : dist y z < ε := by
    rw [dist_comm] at hv
    linarith [dist_triangle y (centerVal _ v) z]
  apply he (show (y,mesh i) ∈ ball (z,0) ε from ?_)
  rw [mem_ball,Prod.dist_eq]
  exact max_lt hz (by simpa [Real.dist_eq,abs_of_pos (mesh_pos i)] using
    (hm.trans (half_lt_self hε)))

theorem supported_zero {z : PairSpace s.1} {d : Region s.1} (h : Supported s d)
    (hz : z ∈ outer d) : UniformFamily s d.2.2 z 0 := by
  intro w hw
  obtain ⟨y,hr,he⟩ := h z hz w hw
  exact ⟨_,hr,by linarith [mesh_pos d.2.1]⟩

theorem supported_sound {z : PairSpace s.1} {d : Region s.1} (h : Supported s d)
    (hz : z ∈ outer d) : ∃ w, Run (field s) z.1 w z.2 :=
  script_sound (field_joint _) ((family_zero ..).mp (supported_zero h hz))

/-- A positive-dimensional parameter cube cannot satisfy the strict
tracking test with an empty word, even for a coincident pair. -/
theorem family_nonempty {c : FamilyCode} {z : PairSpace s.1}
    (hn : 0 < s.1) (h : UniformFamily s c z 0) : 0 < c.2.length := by
  by_contra! he
  have hnil : c.2 = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero he)
  let i : Fin s.1 := ⟨0,hn⟩
  have ht (a : ℝ) (ha : |a| ≤ 1) : |z.1 i - z.2 i - mesh c.1*a| < mesh c.1 := by
    let w : Vec s.1 := fun _ => a
    have hw : ‖w‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by
      simpa [w,Real.norm_eq_abs] using ha
    obtain ⟨y,hr,hb⟩ := h w hw
    simp only [play,hnil,List.map_nil] at hr
    cases hr
    rw [add_zero] at hb
    exact lt_of_le_of_lt (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (z.1 - z.2 - mesh c.1 • w) i) hb
  have h₁ := (abs_lt.mp (ht 1 (by simp))).1
  have h₂ := (abs_lt.mp (ht (-1) (by simp))).2
  linarith

theorem supported_nonempty {d : Region s.1} (hn : 0 < s.1) (h : Supported s d) :
    0 < d.2.2.2.length :=
  family_nonempty hn (supported_zero h (interior_subset (inner_subset d (center_in d))))

end GC.Cert
