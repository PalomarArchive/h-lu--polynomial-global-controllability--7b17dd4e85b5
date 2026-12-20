module

public import Bridge.Effective

/-! Closure rules for primitive recursive programs on lists. Registering
these with fun_prop keeps each algorithm and its effectivity proof together. -/
@[expose] public section
attribute [fun_prop] Primrec PrimrecPred
attribute [fun_prop] Primrec.id Primrec.const Primrec.fst Primrec.snd Primrec.comp Primrec.pair
attribute [fun_prop] Primrec.int_natCast Primrec.int_neg Primrec.int_natAbs Primrec.int_toNat
attribute [fun_prop] Primrec.list_range Primrec.list_length Primrec.list_sum Primrec.list_reverse
attribute [fun_prop] Primrec.ofNat Primrec.encode
attribute [fun_prop] PrimrecPred.and PrimrecPred.or PrimrecPred.not PrimrecPred.decide
attribute [fun_prop] PrimrecPred.comp Primrec.ite
namespace GC.PR
attribute [fun_prop] add mul sub
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]

section
variable {f g : X → ℕ}

@[fun_prop] theorem n_add (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f x + g x) := Primrec.nat_add.comp hf hg

@[fun_prop] theorem n_sub (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f x - g x) := Primrec.nat_sub.comp hf hg

@[fun_prop] theorem n_mul (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f x * g x) := Primrec.nat_mul.comp hf hg

@[fun_prop] theorem n_div (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f x / g x) := Primrec.nat_div.comp hf hg

@[fun_prop] theorem n_mod (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f x % g x) := Primrec.nat_mod.comp hf hg

@[fun_prop] theorem n_lt (hf : Primrec f) (hg : Primrec g) :
    PrimrecPred (fun x => f x < g x) := Primrec.nat_lt.comp hf hg

@[fun_prop] theorem n_le (hf : Primrec f) (hg : Primrec g) :
    PrimrecPred (fun x => f x ≤ g x) := Primrec.nat_le.comp hf hg

@[fun_prop] theorem n_pow (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f x ^ g x) := by
  refine (Primrec.nat_rec' (h := fun x p => p.2 * f x) hg (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (hf.comp Primrec.fst))).of_eq ?_
  intro x
  generalize g x = n
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ,ih]

end

@[fun_prop] theorem equal {f g : X → Y} (hf : Primrec f) (hg : Primrec g) :
    PrimrecPred (fun x => f x = g x) := Primrec.eq.comp hf hg

@[fun_prop] theorem cons {f : X → Y} {g : X → List Y} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f x :: g x) := Primrec.list_cons.comp hf hg

@[fun_prop] theorem append {f g : X → List Y} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f x ++ g x) := Primrec.list_append.comp hf hg

@[fun_prop] theorem get {f : X → List Y} {g : X → ℕ} (d : Y) (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => (f x).getD (g x) d) := (Primrec.list_getD d).comp hf hg

@[fun_prop] theorem replicate {f : X → ℕ} {g : X → Y} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => List.replicate (f x) (g x)) := by
  refine (Primrec.nat_rec' (h := fun x p => g x :: p.2) hf (Primrec.const [])
    (Primrec.list_cons.comp (hg.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))).of_eq ?_
  intro x
  generalize f x = n
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,ih]

@[fun_prop] theorem map {f : X → List Y} {g : X → Y → Z} (hf : Primrec f)
    (hg : Primrec fun z : X × Y => g z.1 z.2) :
    Primrec fun x => (f x).map (g x) := Primrec.list_map hf hg

@[fun_prop] theorem flatMap {f : X → List Y} {g : X → Y → List Z} (hf : Primrec f)
    (hg : Primrec fun z : X × Y => g z.1 z.2) :
    Primrec fun x => (f x).flatMap (g x) := Primrec.list_flatMap hf hg

@[fun_prop] theorem all {f : X → List Y} {g : X → Y → Bool} (hf : Primrec f)
    (hg : Primrec fun z : X × Y => g z.1 z.2) :
    Primrec fun x => (f x).all (g x) := Primrec.list_all hf hg

@[fun_prop] theorem foldl {f : X → List Y} {g : X → Z} {h : X → Z → Y → Z}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec fun z : X × Z × Y => h z.1 z.2.1 z.2.2) :
    Primrec fun x => (f x).foldl (h x) (g x) :=
  Primrec.list_foldl (h := fun x p => h x p.1 p.2) hf hg hh

@[fun_prop] theorem foldr {f : X → List Y} {g : X → Z} {h : X → Y → Z → Z}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec fun z : X × Y × Z => h z.1 z.2.1 z.2.2) :
    Primrec fun x => (f x).foldr (h x) (g x) :=
  Primrec.list_foldr (h := fun x p => h x p.1 p.2) hf hg hh

@[fun_prop] theorem forall_mem {f : X → List Y} {p : X → Y → Prop} (hf : Primrec f)
    (hp : PrimrecPred (fun z : X × Y => p z.1 z.2)) :
    PrimrecPred (fun x => ∀ y ∈ f x, p x y) := by
  classical
  obtain ⟨D,h⟩ := hp
  apply (Primrec.eq.comp (Primrec.list_all hf h.to₂) (Primrec.const true)).of_eq
  simp [List.all_eq_true]

end GC.PR
