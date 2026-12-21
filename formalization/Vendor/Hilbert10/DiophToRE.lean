/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import Hilbert10.Computability
public import Hilbert10.NormalForm
public import Hilbert10.Specialization
public import Mathlib.Computability.RE

@[expose] public section

/-!
# Diophantine implies recursively enumerable

Issue #14, the cheap half of the eventual `Dioph ↔ REPred` characterisation, and the
integration test for M1 and M2 together: it is the first result that needs the finite
normal form (#6), the wire format (#8), its computability (#9) and the coding theorem (#11)
to fit together.

## Architecture

Both endpoints are specializations of one closure lemma,

```lean
ComputablePred.rePred_exists : ComputablePred P → REPred fun a => ∃ b, P (a, b)
```

which is independently useful and has nothing to do with polynomials: projecting a
decidable predicate along an existential over any `Primcodable` type gives an RE predicate.
It is proved by searching the *encodings* of witnesses with `Nat.rfindOpt`, so the search
enumerates encoded witness tuples directly rather than boxes of naturals, and invalid codes
map to `none` rather than to some default.

## Why `decode` and not `decode₂`

The search needs a computable surjection onto candidate witnesses, and rechecks `P` on every
one, so canonicality of codes is irrelevant. `decode₂` additionally rejects non-canonical
codes — what an *injective* enumeration needs — which would add machinery without
strengthening soundness or completeness. Completeness here is exactly
`Encodable.encodek : decode (encode b) = some b`.
-/

namespace Hilbert10

open MvPolynomial PolynomialCode

/-- Evaluating a fixed code at a pair of `Fin`-indexed tuples is a computable predicate. -/
private theorem computablePred_eval_ofFn (q : PolynomialCode) (n m : ℕ) :
    ComputablePred fun z : (Fin n → ℕ) × (Fin m → ℕ) =>
      q.eval (List.ofFn z.1 ++ List.ofFn z.2) = 0 := by
  have hlist : Primrec fun z : (Fin n → ℕ) × (Fin m → ℕ) => List.ofFn z.1 ++ List.ofFn z.2 :=
    Primrec.list_append.comp (primrec_ofFn.comp Primrec.fst) (primrec_ofFn.comp Primrec.snd)
  exact PrimrecPred.computablePred
    (PrimrecRel.comp Primrec.eq (primrec₂_eval.comp (Primrec.const q) hlist) (Primrec.const 0))

/-- **Diophantine implies recursively enumerable.** -/
theorem Dioph.rePred {n : ℕ} {R : (Fin n → ℕ) → Prop} (h : Dioph {x : Fin n → ℕ | R x}) :
    REPred R := by
  obtain ⟨m, p, hp⟩ := (dioph_iff_exists_fin_mvPolynomial R).mp h
  obtain ⟨q, _, hq⟩ := exists_code_representsNat hp
  refine (ComputablePred.rePred_exists (computablePred_eval_ofFn q n m)).of_eq fun x => ?_
  exact (hq x).symm

/-- Evaluating a code at an assignment is a computable predicate, jointly in both. -/
private theorem computablePred_eval : ComputablePred fun z : PolynomialCode × List ℕ =>
    z.1.eval z.2 = 0 :=
  PrimrecPred.computablePred
    (PrimrecRel.comp Primrec.eq (primrec₂_eval.comp Primrec.fst Primrec.snd) (Primrec.const 0))

/-- **Hilbert's tenth problem over the naturals is recursively enumerable.** -/
theorem rePred_natSolvable : REPred NatSolvable :=
  (ComputablePred.rePred_exists computablePred_eval).of_eq fun _ => Iff.rfl

end Hilbert10
