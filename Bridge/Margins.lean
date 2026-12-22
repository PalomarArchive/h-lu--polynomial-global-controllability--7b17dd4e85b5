module

public import Bridge.Grid

/-! A strict margin at a vertex, checked over fractions, suffices on the
whole cell. Every strict sign holds with this margin eventually. -/
@[expose] public section
open Set Filter
open scoped Topology
namespace GC.Cert

def Tight (k : ℕ) (l : List Pol) (x : StreamR) :=
  ∀ p ∈ l, Pol.uses k p ∧ Pol.size p * mesh k < Pol.ev x p

theorem tight_open (k : ℕ) (l : List Pol) : IsOpen {x | Tight k l x} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  apply (eventually_all_finite l.finite_toSet).mpr
  intro p hp
  obtain ⟨hu,he⟩ := hx p hp
  exact (Eventually.of_forall fun _ => hu).and
    ((Pol.continuous_ev p).tendsto x |>.eventually (lt_mem_nhds he))

theorem Tight.mono {j k : ℕ} (h : j ≤ k) {l : List Pol} {x : StreamR} (a : Tight j l x) :
    Tight k l x := by
  intro p hp
  obtain ⟨hu,he⟩ := a p hp
  exact ⟨fun t ht i hi => (hu t ht i hi).trans_le h,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mesh_anti h) (by positivity)) he⟩

theorem eventually_tight {l : List Pol} {x : StreamR} (h : Signs l x) :
    ∀ᶠ k : ℕ in atTop, Tight k l x := by
  apply (eventually_all_finite l.finite_toSet).mpr
  intro p hp
  have hu : ∀ᶠ k : ℕ in atTop, Pol.uses k p := by
    apply (eventually_all_finite p.finite_toSet).mpr
    intro t _
    exact (eventually_all_finite t.2.finite_toSet).mpr (fun i _ => eventually_gt_atTop i)
  have ht : Tendsto (fun k => (Pol.size p:ℝ) * mesh k) atTop (𝓝 0) := by
    simpa only [mul_zero] using!
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Pol.size p:ℝ)
  exact hu.and (ht.eventually (gt_mem_nhds (h p hp)))

theorem Tight.sound {k : ℕ} {l : List Pol} {x w : StreamR} {u v : Vertex}
    (hx : x ∈ Cube) (hw : w ∈ Cube) (hu : u ∈ grid k) (hv : v ∈ grid k)
    (hx' : Near k x u) (hw' : Near k w v)
    (ht : Tight k l (mix (vertex u) (vertex v))) : Signs l (mix x w) := by
  intro p hp
  obtain ⟨hc,he⟩ := ht p hp
  have hnear (i : ℕ) (hi : i < k) :
      |mix x w i - mix (vertex u) (vertex v) i| ≤ mesh k := by
    unfold mix
    split
    · exact hx' _ (by omega)
    · exact hw' _ (by omega)
  have b := Pol.variation hc (mix_cube hx hw) (mix_cube (vertex_mem hu) (vertex_mem hv)) hnear
  linarith [(abs_le.mp b).1]

def readFr (u v : Vertex) (i : ℕ) :=
  mix (fun j => u.getD j (Fr.nat 0)) (fun j => v.getD j (Fr.nat 0)) i

def evalFr (u v : Vertex) (p : Pol) :=
  (p.map fun a => Fr.mul a.1 ((a.2.map (readFr u v)).foldr Fr.mul (Fr.nat 1))).foldr
    Fr.add (Fr.nat 0)

def checkAt (k : ℕ) (u v : Vertex) (l : List Pol) : Prop :=
  ∀ p ∈ l, Pol.uses k p ∧
    Fr.positive (Fr.add (evalFr u v p) (Fr.neg ((Pol.size p:ℤ),k)))

section
variable {X : Type} [Primcodable X] {a b : X → Vertex}

@[fun_prop] theorem readFr_pr {i : X → ℕ} (ha : Primrec a) (hb : Primrec b) (hi : Primrec i) :
    Primrec fun x => readFr (a x) (b x) (i x) := by unfold readFr mix; fun_prop

@[fun_prop] theorem evalFr_pr {p : X → Pol} (ha : Primrec a) (hb : Primrec b) (hp : Primrec p) :
    Primrec fun x => evalFr (a x) (b x) (p x) := by unfold evalFr; fun_prop

@[fun_prop] theorem checkAt_pr {k : X → ℕ} {l : X → List Pol} (hk : Primrec k)
    (ha : Primrec a) (hb : Primrec b) (hl : Primrec l) :
    PrimrecPred fun x => checkAt (k x) (a x) (b x) (l x) := by unfold checkAt; fun_prop
end

theorem evalFr_val (u v : Vertex) (p : Pol) :
    Fr.val (evalFr u v p) = Pol.ev (mix (vertex u) (vertex v)) p := by
  have e (i : ℕ) : Fr.val (readFr u v i) = mix (vertex u) (vertex v) i := by
    unfold readFr mix
    split <;> rfl
  have prod (l : List ℕ) : Fr.val ((l.map (readFr u v)).foldr Fr.mul (Fr.nat 1)) =
      (l.map (mix (vertex u) (vertex v))).prod := by
    induction l with
    | nil => simp
    | cons i l ih => simp [e,ih]
  unfold evalFr Pol.ev
  induction p with
  | nil => simp
  | cons a p ih =>
    simp only [List.map_cons,List.foldr_cons,Fr.val_add,Fr.val_mul,prod,ih,List.sum_cons]
    rfl

theorem checkAt_iff (k : ℕ) (u v : Vertex) (l : List Pol) :
    checkAt k u v l ↔ Tight k l (mix (vertex u) (vertex v)) := by
  have he (p : Pol) : Fr.val ((Pol.size p:ℤ),k) = Pol.size p * mesh k := by
    simp [Fr.val,Fr.den,mesh,div_eq_mul_inv]
  simp only [checkAt,Tight,Fr.positive_iff,Fr.val_add,Fr.val_neg,he,
    evalFr_val,← sub_eq_add_neg,sub_pos]

end GC.Cert
