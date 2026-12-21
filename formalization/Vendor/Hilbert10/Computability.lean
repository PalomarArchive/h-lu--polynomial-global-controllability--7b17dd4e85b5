/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import Mathlib.Computability.Reduce
public import Mathlib.Computability.RE

@[expose] public section

/-!
# Computability closure used before DPRM

Generic facts about recursively enumerable predicates that this development needs *below* the
DPRM theorem. Nothing here mentions `Dioph`, and nothing here may depend on `REPred.dioph`.

## Why this is its own module

The import direction is the point:

```
Computability  →  DPRM  →  DerivedDioph  →  endpoints and examples
```

`REPred.of_manyOneReducible` is pure computability theory: it is proved from `Partrec.comp`
and may be used anywhere, the DPRM proof included. What must *not* be used inside DPRM is its
Diophantine shadow, `Dioph.of_manyOneReducible`, since that goes through DPRM itself. Placing this
module below `DPRM` and the shadow in `DerivedDioph` above it makes the two directions visible in
the import graph rather than in a comment: the pre-DPRM closure sits here, the post-DPRM
consequences there.

Its consumers are the integer formulation (`rePred_intSolvable`) and that derived layer.

The other three results are the generic RE closure the development reaches for: projection
along an existential (`ComputablePred.rePred_exists`, which `Dioph.rePred` and
`rePred_natSolvable` use), composition with a computable map, and the fact that membership in a
partial recursive function is recursively enumerable — the step-indexed evaluator
`Nat.Partrec.Code.evaln` makes the search explicit.

## Main results

* `Hilbert10.REPred.of_manyOneReducible`
* `Hilbert10.ComputablePred.rePred_exists`
* `Hilbert10.REPred.comp_computable`
* `Hilbert10.Partrec.rePred_mem`
-/

namespace Hilbert10

/-- **Recursive enumerability transfers backwards along a many-one reduction.** -/
theorem REPred.of_manyOneReducible {α β : Type*} [Primcodable α] [Primcodable β] {p : α → Prop}
    {q : β → Prop} (h : p ≤₀ q) (hq : REPred q) : REPred p := by
  obtain ⟨f, hf, hfp⟩ := h
  refine (Partrec.comp hq hf).of_eq fun a => ?_
  rw [propext (hfp a)]

/-- Projecting a decidable predicate along an existential over a `Primcodable` type yields a
recursively enumerable predicate.

The search runs over encodings of witnesses: at stage `n` it decodes `n`, and succeeds if it
decodes to a witness satisfying `P`. Completeness comes from `Encodable.encodek`, since the
witness `b` is found at stage `encode b`. -/
theorem ComputablePred.rePred_exists {α β : Type*} [Primcodable α] [Primcodable β]
    {P : α × β → Prop} (hP : ComputablePred P) : REPred fun a => ∃ b, P (a, b) := by
  obtain ⟨_inst, hPc⟩ := hP
  classical
  have hg : Computable₂ fun (a : α) (n : ℕ) =>
      (Encodable.decode (α := β) n).bind fun b => if P (a, b) then some b else none := by
    refine Computable.option_bind (Computable.decode.comp Computable.snd) ?_
    have hdec : Computable fun z : (α × ℕ) × β => decide (P (z.1.1, z.2)) :=
      hPc.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)
    exact (Computable.cond hdec (Computable.option_some.comp Computable.snd)
      (Computable.const none)).of_eq fun z => by by_cases h : P (z.1.1, z.2) <;> simp [h]
  refine ((Partrec.rfindOpt hg).dom_re).of_eq fun a => ?_
  simp only [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨n, b, hb⟩
    cases hd : Encodable.decode (α := β) n with
    | none =>
      rw [hd] at hb
      simp at hb
    | some c =>
      rw [hd] at hb
      by_cases hP : P (a, c)
      · exact ⟨c, hP⟩
      · simp only [Option.bind, ite_eq_right hP] at hb
        simp at hb
  · rintro ⟨b, hb⟩
    exact ⟨Encodable.encode b, b, by simp [Encodable.encodek, hb]⟩

/-- A recursively enumerable predicate stays recursively enumerable along a computable map. -/
theorem REPred.comp_computable {α β : Type*} [Primcodable α] [Primcodable β] {p : β → Prop}
    {g : α → β} (hp : REPred p) (hg : Computable g) : REPred fun a => p (g a) :=
  Partrec.comp hp hg

/-- **Membership in a partial recursive function is recursively enumerable**: `y ∈ f x` holds
exactly when some stage of the step-indexed evaluator of a code for `f` returns `y` on `x`. -/
theorem Partrec.rePred_mem {α β : Type*} [Primcodable α] [Primcodable β] {f : α →. β}
    (hf : Partrec f) : REPred fun q : α × β => q.2 ∈ f q.1 := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hf
  have hP : ComputablePred fun z : (α × β) × ℕ =>
      Nat.Partrec.Code.evaln z.2 c (Encodable.encode z.1.1) = some (Encodable.encode z.1.2) := by
    refine PrimrecPred.computablePred (PrimrecRel.comp Primrec.eq ?_ ?_)
    · exact Nat.Partrec.Code.primrec_evaln.comp
        ((Primrec.snd.pair (Primrec.const c)).pair
          (Primrec.encode.comp (Primrec.fst.comp Primrec.fst)))
    · exact Primrec.option_some.comp (Primrec.encode.comp (Primrec.snd.comp Primrec.fst))
  refine (ComputablePred.rePred_exists hP).of_eq fun q => ?_
  have hmem : Encodable.encode q.2 ∈ c.eval (Encodable.encode q.1) ↔ q.2 ∈ f q.1 := by
    simp only [hc, Encodable.encodek, Part.coe_some, Part.bind_some, Part.mem_map_iff,
      Encodable.encode_inj, exists_eq_right]
  rw [← hmem, Nat.Partrec.Code.evaln_complete]
  simp only [Option.mem_def]

end Hilbert10
