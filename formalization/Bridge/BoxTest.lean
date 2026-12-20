module

public import Bridge.Direct

/-! Both certificate formats are available to a single complete test.
Tag zero selects the four-number certificate. Every other tag checks
the general compact cover. The same syntax checks guard both tags. -/
@[expose] public section
namespace GC.Cert
open Target Denumerable Boxes

def shortCode (c : Direct.Witness) := Nat.pair 0 (Encodable.encode c)
def coverCode (a : ℕ) := Nat.pair 1 a

def boxTest (b : Bool) (q : Query) :=
  let t := q.2.2.unpair
  let z := (q.1,q.2.1,t.2)
  if t.1 = 0 then Direct.trial b z else generalTest b z

def scalarBoxTest (k : ℕ) (b : Bool) (q : Query) :=
  boxTest b (includeCode k q.1,q.2)

theorem boxTest_pr (b : Bool) : Primrec (boxTest b) := by
  have t : Primrec (fun q : Query => q.2.2.unpair) :=
    Primrec.unpair.comp (Primrec.snd.comp Primrec.snd)
  have z : Primrec (fun q : Query => (q.1,q.2.1,q.2.2.unpair.2)) :=
    Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair (Primrec.snd.comp t))
  exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp t) (Primrec.const 0))
    ((Direct.trial_pr b).comp z) ((generalTest_pr b).comp z)

theorem scalarBoxTest_pr (k : ℕ) (b : Bool) : Primrec (scalarBoxTest k b) :=
  (boxTest_pr b).comp (((include_prim k).comp Primrec.fst).pair Primrec.snd)

theorem boxTest_short (b : Bool) (e j : ℕ) (w : Direct.Witness) :
    boxTest b (e,j,shortCode w) = true ↔ Direct.short (ofNat System e) b j w := by
  simp only [boxTest,shortCode,Nat.unpair_pair,↓reduceIte,Direct.trial,ofNat_encode,decide_eq_true_eq]

theorem boxTest_cover (b : Bool) (e j a : ℕ) :
    boxTest b (e,j,coverCode a) = generalTest b (e,j,a) := by
  simp [boxTest,coverCode]

theorem boxTest_covers {b : Bool} {e j a : ℕ} (h : boxTest b (e,j,a) = true) :
    Covers (field (ofNat System e)) b j := by
  simp only [boxTest] at h
  split at h
  · exact Direct.trial_sound h
  · exact generalTest_covers h

theorem general_boxTest {b : Bool} {e j a : ℕ}
    (h : accept generalValid (boxTest b) (e,j,a) = true) :
    inputOK e ∧ Covers (field (ofNat System e)) b j := by
  obtain ⟨hv,hb⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true hv,boxTest_covers hb⟩

theorem scalar_boxTest {k : ℕ} {b : Bool} {e j a : ℕ}
    (h : accept (scalarValid k) (scalarBoxTest k b) (e,j,a) = true) :
    driftOK (k+1) e ∧ Covers (restricted k e) b j := by
  obtain ⟨hv,hb⟩ := Bool.and_eq_true_iff.mp h
  have he : driftOK (k+1) e := of_decide_eq_true hv
  exact ⟨he,covers_embed he (boxTest_covers hb)⟩

theorem free_box_iff (e : ℕ) : free e ↔ ∀ j, ∃ a, boxTest false (e,j,a) = true := by
  constructor
  · intro h j
    obtain ⟨a,ha⟩ := (free_test e).mp h j
    exact ⟨coverCode a,(boxTest_cover _ _ _ _).trans ha⟩
  · intro h x y
    obtain ⟨j,hj⟩ := exhaust_pair (x,y)
    obtain ⟨a,ha⟩ := h j
    obtain ⟨T,ht,hty⟩ := boxTest_covers ha x y hj
    exact ⟨T,ht,(general_trajectory _ _ _ _).mpr hty⟩

theorem timed_box_iff (e : ℕ) : timed e ↔ ∀ j, ∃ a, boxTest true (e,j,a) = true := by
  constructor
  · intro h j
    obtain ⟨a,ha⟩ := (time_test e).mp h j
    exact ⟨coverCode a,(boxTest_cover _ _ _ _).trans ha⟩
  · intro h x y t ht
    obtain ⟨j,hj⟩ := (exhaust_clock (x,y) t).mpr ht
    obtain ⟨a,ha⟩ := h j
    exact (general_trajectory _ _ _ _).mpr (boxTest_covers ha x y t hj)

theorem box_specs (k : ℕ) :
    Verifies generalValid (boxTest false) inputOK free ∧
    Verifies generalValid (boxTest true) inputOK timed ∧
    Verifies (scalarValid k) (scalarBoxTest k false) (driftOK (k+1))
      (fun e => Global (restricted k e)) ∧
    Verifies (scalarValid k) (scalarBoxTest k true) (driftOK (k+1))
      (fun e => Prescribed (restricted k e)) :=
  ⟨verifies generalValid_pr (boxTest_pr _) (fun _ => decide_eq_true_iff) free_box_iff,
   verifies generalValid_pr (boxTest_pr _) (fun _ => decide_eq_true_iff) timed_box_iff,
   verifies (scalarValid_pr k) (scalarBoxTest_pr _ _) (fun _ => decide_eq_true_iff)
    (fun e => (include_free k e).symm.trans (free_box_iff _)),
   verifies (scalarValid_pr k) (scalarBoxTest_pr _ _) (fun _ => decide_eq_true_iff)
    (fun e => (include_timed k e).symm.trans (timed_box_iff _))⟩

end GC.Cert
