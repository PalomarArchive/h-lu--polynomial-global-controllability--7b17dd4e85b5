module

public import Bridge.Include

/-! Joint primitive recursiveness in the *finite template* and the
machine index. The general output is computed from the same list of
rows with a final column for one input. -/
@[expose] public section
namespace GC.Target
open Denumerable Encodable

/-- Same padding as embed, now with a variable number of rows. -/
def generalRows (k : ℕ) (p : Drift) := (List.range (k+1)).map fun i =>
  ((p.getD i []).map liftTerm) ++ (if i = k then [(1,1,[],[0])] else [])

theorem generalRows_eq (k : ℕ) (p : Drift) :
    embed k p = (k+1,1,generalRows k p) := by
  unfold embed
  congr 2
  apply List.ext_getElem
  · simp [generalRows]
  intro i hi h
  rw [List.getElem_ofFn]
  simp [generalRows,force,Fin.ext_iff]

theorem embed_joint : Primrec₂ embed := by
  change Primrec (fun z : ℕ × Drift => embed z.1 z.2)
  simp only [generalRows_eq]
  unfold generalRows liftTerm
  fun_prop

theorem include_joint : Primrec₂ includeCode :=
  Primrec.encode.comp (embed_joint.comp Primrec.fst ((Primrec.ofNat Drift).comp Primrec.snd))

def compilePair (a e : ℕ) : ℕ × ℕ :=
  let t := ofNat Template a
  let z := instantiate t e
  (z,includeCode (t.length-1) z)

theorem compilePair_prim : Primrec₂ compilePair := by
  have t : Primrec (fun z : ℕ × ℕ => ofNat Template z.1) :=
    (Primrec.ofNat Template).comp Primrec.fst
  have c := instantiate_pr.comp t Primrec.snd
  exact c.pair (include_joint.comp (Primrec.nat_sub.comp
    (Primrec.list_length.comp t) (Primrec.const 1)) c)

theorem compilePair_eq (t : Template) (e : ℕ) :
    compilePair (Encodable.encode t) e =
    (instantiate t e,includeCode (t.length-1) (instantiate t e)) := by
  simp only [compilePair,ofNat_encode]

end GC.Target
