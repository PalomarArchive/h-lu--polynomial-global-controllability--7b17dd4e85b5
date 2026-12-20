import Bridge.Frozen

/-! A closed program statement. All fixed data, including both output
programs, are bound before the code of the decision procedure. The
statement can be used without unfolding a classically chosen table. -/
noncomputable section
namespace GC.Frozen
open Target Arithmetic Nat.Partrec Denumerable

def Obstructed {U E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : U → E → E) :=
  ∃ x y, ∀ T ≥ 0, ¬AnyTransfer F x T y

theorem embed_obstruction {k i : ℕ} (h : Obstructed (restricted k i)) :
    Obstructed (generalField (includeCode k i)) := by
  obtain ⟨x,y,hxy⟩ := h
  unfold generalField includeCode
  rw [ofNat_encode]
  refine ⟨x,y,fun t ht => ?_⟩
  rintro ⟨u,γ,h₁,h₂,h₃,h₄⟩
  apply hxy t ht
  refine ⟨fun t => u t (0 : Fin 1),γ,h₁,h₂,h₃,?_⟩
  unfold restricted
  filter_upwards [h₄] with s hs
  intro hst
  rw [← embed_field (k := k) (ofNat Drift i) (u s) (γ s)]
  exact hs hst

/-- The second output is the syntactic embedding of the first. An
obstruction excludes even an arbitrary input admitting an absolutely
continuous solution. Both positive properties use finite partitions. -/
def Outputs (k : ℕ) (P : Prop) (z : ℕ × ℕ) :=
  z.2 = includeCode k z.1 ∧ driftOK (k+1) z.1 ∧ inputOK z.2 ∧
  (P ↔ FreeTime (restricted k z.1)) ∧ (P ↔ EveryTime (restricted k z.1)) ∧
  (P ↔ FreeTime (generalField z.2)) ∧ (P ↔ EveryTime (generalField z.2)) ∧
  (¬P → Obstructed (restricted k z.1) ∧ Obstructed (generalField z.2))

theorem outputs_of_implements {k : ℕ} {P : ℕ → Prop} {c : ℕ → ℕ}
    (h : Implements k P c) (e : ℕ) : Outputs k (P e) (c e,includeCode k (c e)) := by
  obtain ⟨hv,hf,ht⟩ := h.cases e
  obtain ⟨fs,ts⟩ := ac_congr (restricted_trajectory hv)
  obtain ⟨fg,tg⟩ := ac_congr (general_trajectory (ofNat System (includeCode k (c e))))
  refine ⟨rfl,hv,include_valid hv,(hf.trans fs).trans (free_iff _),
    (ht.trans ts).trans (every_iff _),
    ((hf.trans (include_free _ _).symm).trans fg).trans (free_iff _),
    ((ht.trans (include_timed _ _).symm).trans tg).trans (every_iff _),?_⟩
  intro hn
  have hb : Obstructed (restricted k (c e)) := (h.2 e).2.2 hn
  exact ⟨hb,embed_obstruction hb⟩

/-- The program input is the pair of the source decision code and
the source instance. Even for a partial source program both compilations
terminate, with correctness relative to totality of the search machine.
Every computable predicate admits a decision code by decision_code. -/
theorem one_compiler :
    ∃ (d ℓ : ℕ) (t : Template) (c g : Code),
      let k := Test.Height.beforeLast d ℓ
      let compile := compileSearch (Encodable.encode t)
      0 < k+1 ∧ t.length = k+1 ∧ FollowsPaper d ℓ t ∧ Primrec compile ∧
      ∀ a e : ℕ, let z := compile (a,e)
        c.eval (Nat.pair a e) = Part.some z.1 ∧
        g.eval (Nat.pair a e) = Part.some z.2 ∧
        Outputs k (Total (machine a e)) z ∧
        ∀ R : Relation, Decides (ofNat Code a) R → Outputs k (∀ i, ∃ j, R (e,i,j)) z := by
  obtain ⟨d,ℓ,t,ht,h⟩ := total_reduction
  let k := Test.Height.beforeLast d ℓ
  have len : t.length = k+1 := by
    have hv := (h.2 0).1
    rw [driftOK,instantiate,ofNat_encode] at hv
    simpa only [driftAt,List.length_map] using hv.1
  let compile := compileSearch (Encodable.encode t)
  have hp : Primrec compile := compileSearch_pr.comp (Primrec.const _) Primrec.id
  have hr : Primrec (fun n : ℕ => compile n.unpair) := hp.comp Primrec.unpair
  obtain ⟨c,hc⟩ := programs_of_computable (Primrec.fst.comp hr).to_comp
  obtain ⟨g,hg⟩ := programs_of_computable (Primrec.snd.comp hr).to_comp
  refine ⟨d,ℓ,t,c,g,Nat.succ_pos _,len,ht,hp,fun a e => ?_⟩
  have spec : Outputs k (Total (machine a e)) (compile (a,e)) := by
    dsimp only [compile,compileSearch]
    rw [compilePair_eq,len,Nat.add_sub_cancel]
    exact outputs_of_implements h _
  exact ⟨by simpa only [Nat.unpair_pair] using hc (Nat.pair a e),
    by simpa only [Nat.unpair_pair] using hg (Nat.pair a e),
    spec,fun R hR => by rw [← machine_iff hR]; exact spec⟩

end GC.Frozen
