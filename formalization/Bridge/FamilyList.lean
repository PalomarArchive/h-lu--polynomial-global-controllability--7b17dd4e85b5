module

public import Bridge.Neighborhoods
public import Bridge.Upper

/-! The control family used for a transfer is selected from the actual
certificate. In the reverse direction the checker can use only families
from a prescribed set, even when more Euler subdivisions are needed.
A restriction on the allowed families is a specification. The unrestricted
checker never calls a test for membership of an arbitrary real set. -/
@[expose] public section
namespace GC.Cert
open Denumerable Target

/-- The exact list of codes (tracking scale and affine control script)
in the finite certificate, independent of the system and the radius. -/
def families (d : ℕ) : List FamilyCode := (ofNat Data d).2.map Prod.fst

theorem families_pr : Primrec families := by
  unfold families
  fun_prop

noncomputable section

variable {s : System} {p q : PV} {d : ℕ}

def Uses (S : Set FamilyCode) (d : ℕ) := ∀ c ∈ families d, c ∈ S

/-- Restricting witness codes commutes with the passage to the finite
grid test. Erasing subtype information leaves the same polynomials. -/
theorem certificate_with (s : System) (p q : PV) (S : Set FamilyCode) :
    (∃ d, certificate s p q d ∧ Uses S d) ↔
    Nested (fun c : S => program s p q c.val) := by
  constructor
  · rintro ⟨d,h,hs⟩ x hx
    let D := ofNat Data d
    obtain ⟨u,hu,hx'⟩ := grid_near hx D.1
    obtain ⟨b,hb,hc⟩ := h u hu
    refine ⟨⟨b.1,hs b.1 (List.mem_map_of_mem hb)⟩,fun w hw => ?_⟩
    obtain ⟨v,hv,hw'⟩ := grid_near hw D.1
    obtain ⟨t,_,ht⟩ := hc v hv
    exact ⟨t,Tight.sound hx hw hu hv hx' hw' ((checkAt_iff ..).mp ht)⟩
  · intro h
    obtain ⟨D,hd⟩ := passes_complete h
    let forget : S × List StepCode → FamilyCode × List StepCode := fun b => (b.1.val,b.2)
    let E : Data := (D.1,D.2.map forget)
    refine ⟨Encodable.encode E,?_,?_⟩
    · rw [certificate,ofNat_encode]
      intro u hu
      obtain ⟨b,hb,hc⟩ := hd u hu
      exact ⟨forget b,List.mem_map_of_mem hb,hc⟩
    · rw [Uses,families,ofNat_encode]
      intro c hc
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hb
      exact a.1.property

theorem uses_all (d : ℕ) : Uses Set.univ d := fun _ _ => Set.mem_univ _

theorem uses_own (d : ℕ) : Uses {c | c ∈ families d} d := fun _ hc => hc

/-- The hit retains the code of the selected family and its actual
parameter in the cube. -/
theorem family_hit {c : FamilyCode} {z : PairSpace s.1} (h : UniformFamily s c z 0) :
    ∃ w : Vec s.1, ‖w‖ ≤ 1 ∧ Run (field s) z.1 (play s.2.1 c.2 w) z.2 := by
  let W : Vec s.1 → Params (Vec s.2.1) c.2.length :=
    fun w i => letter s.2.1 w (c.2.get i)
  have hw : Continuous W := by
    unfold W letter lin
    fun_prop
  have eq (w) : List.ofFn (W w) = play s.2.1 c.2 w := by
    unfold W play
    rw [List.ofFn_comp' c.2.get (letter s.2.1 w),List.ofFn_get]
  have ht (w) (hle : ‖w‖ ≤ 1) : Tracks (field s) z.1 z.2 (mesh c.1) (W w) w := by
    rw [Tracks,eq]
    exact (family_zero ..).mp h w hle
  obtain ⟨w,hle,hr⟩ := (field_joint s).brouwer_parameter (mesh_pos c.1) hw ht
  exact ⟨w,hle,eq w ▸ hr⟩

end
end GC.Cert
