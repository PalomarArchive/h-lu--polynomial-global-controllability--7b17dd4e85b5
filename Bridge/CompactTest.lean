module

public import Bridge.Margins

/-! A finite rational test for two nested compact quantifiers. The first
choice is held fixed over the entire inner cube. The inner witnesses may
vary between cells, and every choice in the test is from a finite list. -/
@[expose] public section
open Set Filter
namespace GC.Cert
variable {C T : Type} {P : C → T → List Pol}

private theorem uniform_index (U : ℕ → Set StreamR) (ho : ∀ i, IsOpen (U i))
    (hm : Monotone U) (h : ∀ x ∈ Cube, ∃ i, x ∈ U i) :
    ∃ k, ∀ x ∈ Cube, x ∈ U k := by
  obtain ⟨s,hs⟩ := compact_cube.elim_finite_subcover U ho (fun x hx => mem_iUnion.mpr (h x hx))
  refine ⟨s.sup id,fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨hmem,hx'⟩ := mem_iUnion.mp hi
  exact hm (show i ≤ s.sup id from Finset.le_sup (f := id) hmem) hx'

private def Cells (P : C → T → List Pol) (c : C) (k : ℕ) : Set (StreamR × StreamR) :=
  {a | ∃ t, Tight k (P c t) (mix a.1 a.2)}

private def Outer (P : C → T → List Pol) (c : C) (k : ℕ) : Set StreamR :=
  {x | ∀ w ∈ Cube, (x,w) ∈ Cells P c k}

private theorem cells_open (P : C → T → List Pol) (c : C) (k : ℕ) :
    IsOpen (Cells P c k) := by
  rw [Cells,ofPred_exists]
  exact isOpen_iUnion fun t => (tight_open _ _).preimage continuous_mix

private theorem cells_mono (P : C → T → List Pol) (c : C) : Monotone (Cells P c) := by
  rintro i j h a ⟨t,ht⟩
  exact ⟨t,ht.mono h⟩

private theorem outer_open (P : C → T → List Pol) (c : C) (k : ℕ) :
    IsOpen (Outer P c k) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hsub : {x} ×ˢ Cube ⊆ Cells P c k := by
    rintro ⟨y,w⟩ ⟨h : y = x,hw⟩
    subst y
    exact hx w hw
  obtain ⟨V,W,hv,_,hV,hW,h⟩ := generalized_tube_lemma isCompact_singleton compact_cube
    (cells_open P c k) hsub
  exact Filter.mem_of_superset (hv.mem_nhds (hV (mem_singleton _)))
    (fun y hy w hw => h (show (y,w) ∈ V ×ˢ W from ⟨hy,hW hw⟩))

def Nested (P : C → T → List Pol) :=
  ∀ x ∈ Cube, ∃ c, ∀ w ∈ Cube, ∃ t, Signs (P c t) (mix x w)

theorem Nested.uniform (h : Nested P) :
    ∃ k, ∀ x ∈ Cube, ∃ c, ∀ w ∈ Cube, ∃ t, Tight k (P c t) (mix x w) := by
  have out : ∃ k, ∀ x ∈ Cube, x ∈ ⋃ c, Outer P c k := by
    apply uniform_index _ (fun k => isOpen_iUnion fun c => outer_open P c k)
    · intro i j hij
      apply iUnion_mono
      exact fun c x hx w hw => cells_mono P c hij (hx w hw)
    intro x hx
    obtain ⟨c,hc⟩ := h x hx
    let f := fun w : StreamR => (x,w)
    have hf : Continuous f := continuous_const.prodMk continuous_id
    have inn : ∃ k, ∀ w ∈ Cube, w ∈ f ⁻¹' Cells P c k := by
      apply uniform_index _ (fun k => (cells_open P c k).preimage hf)
      · exact fun _ _ hij => preimage_mono (cells_mono P c hij)
      intro w hw
      obtain ⟨t,ht⟩ := hc w hw
      obtain ⟨k,hk⟩ := (eventually_tight ht).exists
      exact ⟨k,t,hk⟩
    obtain ⟨k,hk⟩ := inn
    exact ⟨k,mem_iUnion.mpr ⟨c,hk⟩⟩
  obtain ⟨k,hk⟩ := out
  exact ⟨k,fun x hx => mem_iUnion.mp (hk x hx)⟩

private theorem list_choice {X Y : Type} {p : X → Y → Prop} {l : List X}
    (h : ∀ x ∈ l, ∃ y, p x y) :
    ∃ L : List Y, ∀ x ∈ l, ∃ y ∈ L, p x y := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons a l ih =>
    obtain ⟨y,hy⟩ := h a (by simp)
    obtain ⟨L,hL⟩ := ih (fun x hx => h x (by simp [hx]))
    refine ⟨y::L,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨y,by simp,hy⟩
    obtain ⟨b,hb,hb'⟩ := hL x hx
    exact ⟨b,by simp [hb],hb'⟩

abbrev CoverData (C T : Type) := ℕ × List (C × List T)

def passes (P : C → T → List Pol) (D : CoverData C T) :=
  ∀ u ∈ grid D.1, ∃ b ∈ D.2, ∀ v ∈ grid D.1, ∃ t ∈ b.2,
    checkAt D.1 u v (P b.1 t)

theorem passes_sound {D : CoverData C T} (h : passes P D) : Nested P := by
  intro x hx
  obtain ⟨u,hu,hx'⟩ := grid_near hx D.1
  obtain ⟨b,_,hb⟩ := h u hu
  refine ⟨b.1,fun w hw => ?_⟩
  obtain ⟨v,hv,hw'⟩ := grid_near hw D.1
  obtain ⟨t,_,ht⟩ := hb v hv
  exact ⟨t,Tight.sound hx hw hu hv hx' hw' ((checkAt_iff ..).mp ht)⟩

theorem passes_complete (h : Nested P) : ∃ D, passes P D := by
  obtain ⟨k,hk⟩ := h.uniform
  have hh (u) (hu : u ∈ grid k) :
      ∃ b : C × List T, ∀ v ∈ grid k, ∃ t ∈ b.2, checkAt k u v (P b.1 t) := by
    obtain ⟨c,hc⟩ := hk _ (vertex_mem hu)
    have aux (v) (hv : v ∈ grid k) : ∃ t, checkAt k u v (P c t) := by
      obtain ⟨t,ht⟩ := hc _ (vertex_mem hv)
      exact ⟨t,(checkAt_iff ..).mpr ht⟩
    obtain ⟨ts,hts⟩ := list_choice aux
    exact ⟨(c,ts),hts⟩
  obtain ⟨l,hl⟩ := list_choice hh
  exact ⟨(k,l),hl⟩

theorem compact_test (P : C → T → List Pol) : Nested P ↔ ∃ D, passes P D :=
  ⟨passes_complete,fun ⟨_,h⟩ => passes_sound h⟩

@[fun_prop] theorem exists_mem_pr {X Y : Type} [Primcodable X] [Primcodable Y]
    {f : X → List Y} {p : X → Y → Prop} (hf : Primrec f)
    (hp : PrimrecPred (fun z : X × Y => p z.1 z.2)) :
    PrimrecPred (fun x => ∃ y ∈ f x, p x y) := by
  apply (PR.forall_mem (p := fun x y => ¬p x y) hf hp.not).not.of_eq
  simp

theorem passes_pr {X : Type} [Primcodable X] [Primcodable C] [Primcodable T]
    {Q : X → C → T → List Pol} {D : X → CoverData C T} (hd : Primrec D)
    (hq : Primrec fun z : X × C × T => Q z.1 z.2.1 z.2.2) :
    PrimrecPred fun x => passes (Q x) (D x) := by
  unfold passes
  apply PR.forall_mem (by fun_prop)
  apply exists_mem_pr (by fun_prop)
  apply PR.forall_mem (by fun_prop)
  apply exists_mem_pr (by fun_prop)
  apply checkAt_pr (by fun_prop) (by fun_prop) (by fun_prop)
  exact hq.comp (by fun_prop : Primrec (fun z : (((X × Vertex) × (C × List T)) × Vertex) × T =>
    (z.1.1.1.1,z.1.1.2.1,z.2)))

end GC.Cert
