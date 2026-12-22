module

public import Bridge.Targets

/-! An exact syntax/semantics check for the integer format in (1.2).
The existence of a valid code is separate from compiling a reduction. -/
@[expose] public section
noncomputable section
open Denumerable
namespace GC.Target
variable {n d : ℕ}

def times (s t : ZTerm) : ZTerm := (s.1*t.1,s.2++t.2)
def expand (p q : List ZTerm) := p.flatMap (fun s => q.map (times s))
def eval (x : Vec n) (p : List ZTerm) := (p.map (value x)).sum

theorem expand_eval (x : Vec n) (p q : List ZTerm) :
    eval x (expand p q) = eval x p * eval x q := by
  have h (s t : ZTerm) : value x (times s t) = value x s * value x t := by
    simp [value,times,factors]
    ring
  induction p with
  | nil => simp [eval,expand]
  | cons s p ih =>
    have hu : eval x (q.map (times s)) = value x s * eval x q := by
      simp [eval,List.map_map,Function.comp_def,h,List.sum_map_mul_left]
    change eval x (q.map (times s) ++ expand p q) = _
    have he (u v) : eval x (u++v) = eval x u + eval x v := by simp [eval]
    rw [he,hu,ih,← add_mul]
    simp [eval]

def rowOK (n d : ℕ) (p : List ZTerm) :=
  ∀ t ∈ p, t.2.length ≤ d ∧ ∀ i ∈ t.2, i < n

theorem normalize {f : Vec n → ℝ} (h : ZPoly n d f) :
    ∃ p, rowOK n d p ∧ ∀ x, eval x p = f x := by
  induction h with
  | @const k c hc =>
    obtain ⟨a,rfl⟩ := hc
    exact ⟨[(a,[])],by simp [rowOK],by simp [eval,value,factors]⟩
  | var i =>
    exact ⟨[(1,[i.val])],by simp [rowOK],by simp [eval,value,factors]⟩
  | add _ _ ha hb =>
    obtain ⟨p,hp,ep⟩ := ha
    obtain ⟨q,hq,eq⟩ := hb
    refine ⟨p++q,fun t ht => (List.mem_append.mp ht).elim (hp t) (hq t),fun x => ?_⟩
    dsimp only
    rw [← ep,← eq]
    simp [eval]
  | mul _ _ ha hb =>
    obtain ⟨p,hp,ep⟩ := ha
    obtain ⟨q,hq,eq⟩ := hb
    refine ⟨expand p q,?_,fun x => by rw [expand_eval,ep,eq]⟩
    intro t ht
    obtain ⟨s,hs,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    rw [times,List.length_append]
    exact ⟨Nat.add_le_add (hp s hs).1 (hq u hu).1,
      fun i hi => (List.mem_append.mp hi).elim ((hp s hs).2 i) ((hq u hu).2 i)⟩
  | mono _ hk a =>
    obtain ⟨p,hp,ep⟩ := a
    exact ⟨p,fun t ht => ⟨(hp t ht).1.trans hk,(hp t ht).2⟩,ep⟩

theorem encode_drift {g : Vec n → Vec n}
    (h : ∀ i, ZPoly n 2 (fun x => g x i)) :
    ∃ e : ℕ, driftOK n e ∧ drift n (ofNat Drift e) = g := by
  choose p hp ep using fun i => normalize (h i)
  refine ⟨Encodable.encode (List.ofFn p),?_⟩
  rw [driftOK,ofNat_encode]
  refine ⟨⟨List.length_ofFn,?_⟩,?_⟩
  · intro row hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact hp i
  · funext x i
    unfold drift
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp),List.getElem_ofFn]
    exact ep i x

theorem factors_poly {l : List ℕ} (h : ∀ i ∈ l, i < n) :
    ZPoly n l.length (fun x => factors x l) := by
  induction l with
  | nil =>
    simp [factors]
    exact Poly.const ⟨1,by simp⟩
  | cons i l ih =>
    have hi := h i (by simp)
    have hl := ih (fun j hj => h j (by simp [hj]))
    simpa [factors,hi,Nat.add_comm] using
      (Poly.mul (Poly.var ⟨i,hi⟩) hl)

theorem row_poly {p : List ZTerm} (hp : rowOK n d p) :
    ZPoly n d (fun x => eval x p) := by
  induction p with
  | nil => simp only [eval,List.map_nil,List.sum_nil]; exact Poly.const ⟨0,by simp⟩
  | cons t p ih =>
    obtain ⟨ht,hv⟩ := hp t (by simp)
    have hs := (ZPoly.times (factors_poly hv) t.1).mono ht
    simpa [eval,value] using hs.add (ih (fun u hu => hp u (by simp [hu])))

theorem decode_drift {e : ℕ} (h : driftOK n e) (i : Fin n) :
    ZPoly n 2 (fun x => drift n (ofNat Drift e) x i) := by
  apply row_poly (p := (ofNat Drift e).getD i.val [])
  apply h.2
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw [h.1]; exact i.isLt)]
  exact List.getElem_mem _

theorem integer_codes {m : ℕ} (S : Multi n m) :
    ∃ e : ℕ, driftOK (fixedDim n m) e ∧
      (NoPatch (aug S.field) → Prescribed S.field →
        ∀ x y, ∀ T > 0, Trajectory (rational (restricted (n+pairs m*2) e)) x T y) ∧
      (Barrier S.field → ∃ x y, ∀ T ≥ 0, ¬AnyTransfer (restricted (n+pairs m*2) e) x T y) := by
  obtain ⟨g,hg,hpos,hneg⟩ := S.integer_bridge
  obtain ⟨e,he,eg⟩ := encode_drift hg
  change drift (n+pairs m*2+1) (ofNat Drift e) = g at eg
  exact ⟨e,he,by unfold restricted; rw [eg]; exact ⟨hpos,hneg⟩⟩

theorem factors_paths (l : List ℕ) : OnPaths (fun x : Vec n => factors x l) := by
  induction l with
  | nil => simpa [factors] using (OnPaths.const (E := Vec n) (1:ℝ))
  | cons i l ih =>
    by_cases hi : i < n
    · simpa [factors,hi] using (OnPaths.id.coord (ι := Fin n) ⟨i,hi⟩).mul ih
    · simpa [factors,hi] using (OnPaths.const (E := Vec n) (0:ℝ))

theorem field_paths (s : System) : OnPaths (fun z : Vec s.1 × Vec s.2.1 => field s z.2 z.1) := by
  apply OnPaths.components
  intro i
  unfold field
  generalize s.2.2.getD i.val [] = row
  induction row with
  | nil => simpa using (OnPaths.const (E := Vec s.1 × Vec s.2.1) (0:ℝ))
  | cons t l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (((OnPaths.const _).mul ((factors_paths t.2.2.1).comp OnPaths.fst)).mul
      ((factors_paths t.2.2.2).comp OnPaths.snd)).add ih

theorem general_trajectory (s : System) (p q : Vec s.1) (T : ℝ) :
    Reach (field s) p T q ↔ Trajectory (field s) p T q := by
  apply reach_iff_trajectory
  intro u
  exact (field_paths s).smooth.continuous.comp (continuous_id.prodMk continuous_const)

theorem restricted_trajectory {k e : ℕ} (he : driftOK (k+1) e)
    (p q : Vec (k+1)) (T : ℝ) :
    Reach (restricted k e) p T q ↔ Trajectory (restricted k e) p T q :=
  reach_iff_trajectory (fun _ => (Poly.paths_vec (decode_drift he)).smooth.continuous.add
    continuous_const)

/-- Both time conventions for the same restricted code, with no
converse claimed for an arbitrary noncontrollable multi-input field. -/
theorem restricted_cases {m : ℕ} (S : Multi n m) :
    ∃ e : ℕ, driftOK (fixedDim n m) e ∧
      (NoPatch (aug S.field) → Prescribed S.field →
        Global (restricted (n+pairs m*2) e) ∧ Prescribed (restricted (n+pairs m*2) e)) ∧
      (Barrier S.field →
        ¬Global (restricted (n+pairs m*2) e) ∧ ¬Prescribed (restricted (n+pairs m*2) e)) := by
  obtain ⟨g,hg,hpos,hneg⟩ := S.integer_fold
  obtain ⟨e,he,eg⟩ := encode_drift hg
  change drift (n+pairs m*2+1) (ofNat Drift e) = g at eg
  refine ⟨e,he,?_,by unfold restricted; rw [eg]; exact hneg⟩
  intro hn hp
  have hpres : Prescribed (restricted (n+pairs m*2) e) := by
    intro x y T ht
    apply (restricted_trajectory he x y T).mpr
    unfold restricted
    rw [eg]
    exact hpos hn hp x y T ht
  exact ⟨hpres.global,hpres⟩

end GC.Target
