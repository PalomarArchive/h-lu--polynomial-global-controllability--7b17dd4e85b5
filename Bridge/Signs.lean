module

public import Bridge.Bounds

/-! Programs returning finite conjunctions of strict polynomial signs.
Variables are indexed by natural numbers. Repeated indices give powers. -/
@[expose] public section
namespace GC.Cert
abbrev StreamR := ℕ → ℝ
abbrev Mon := Fr × List ℕ
abbrev Pol := List Mon

namespace Pol
def C (r : Fr) : Pol := [(r,[])]
def var (i : ℕ) : Pol := [(Fr.nat 1,[i])]
def add (p q : Pol) : Pol := p ++ q
def times (a b : Mon) : Mon := (Fr.mul a.1 b.1,a.2 ++ b.2)
def mul (p q : Pol) := p.flatMap fun a => q.map (times a)
def sub (p q : Pol) := add p (mul (C (Fr.neg (Fr.nat 1))) q)
def sum (l : List Pol) := l.foldr add []
def prod (l : List Pol) := l.foldr mul (C (Fr.nat 1))
def size (p : Pol) := (p.map fun a => 2 * a.1.1.natAbs * 2^a.2.length).sum
def uses (k : ℕ) (p : Pol) := ∀ a ∈ p, ∀ i ∈ a.2, i < k

section
variable {X : Type} [Primcodable X] {f g : X → Pol} {a b : X → Mon}

@[fun_prop] theorem C_pr : Primrec C := by unfold C; fun_prop
@[fun_prop] theorem var_pr : Primrec var := by unfold var; fun_prop
@[fun_prop] theorem add_pr (hf : Primrec f) (hg : Primrec g) :
    Primrec fun x => add (f x) (g x) := by unfold add; fun_prop
@[fun_prop] theorem times_pr (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => times (a x) (b x) := by unfold times; fun_prop
@[fun_prop] theorem mul_pr (hf : Primrec f) (hg : Primrec g) :
    Primrec fun x => mul (f x) (g x) := by unfold mul; fun_prop
@[fun_prop] theorem sub_pr (hf : Primrec f) (hg : Primrec g) :
    Primrec fun x => sub (f x) (g x) := by unfold sub; fun_prop
@[fun_prop] theorem sum_pr : Primrec sum := by unfold sum; fun_prop
@[fun_prop] theorem prod_pr : Primrec prod := by unfold prod; fun_prop
@[fun_prop] theorem size_pr : Primrec size := by unfold size; fun_prop
@[fun_prop] theorem uses_pr {k : X → ℕ} (hk : Primrec k) (hf : Primrec f) :
    PrimrecPred fun x => uses (k x) (f x) := by unfold uses; fun_prop
end

noncomputable section
def term (x : StreamR) (a : Mon) := Fr.val a.1 * (a.2.map x).prod
def ev (x : StreamR) (p : Pol) := (p.map (term x)).sum

variable (x : StreamR) (p q : Pol)
@[simp] theorem ev_nil : ev x [] = 0 := by simp [ev]
@[simp] theorem ev_C (r : Fr) : ev x (C r) = Fr.val r := by simp [ev,term,C]
@[simp] theorem ev_var (i : ℕ) : ev x (var i) = x i := by simp [ev,term,var]
@[simp] theorem ev_add : ev x (add p q) = ev x p + ev x q := by simp [ev,add]

@[simp] theorem ev_mul : ev x (mul p q) = ev x p * ev x q := by
  have h (a b : Mon) : term x (times a b) = term x a * term x b := by
    simp [term,times]
    ring
  induction p with
  | nil => simp [mul]
  | cons a p ih =>
    have e : ev x (q.map (times a)) = term x a * ev x q := by
      simp [ev,List.map_map,Function.comp_def,h,List.sum_map_mul_left]
    change ev x (add (q.map (times a)) (mul p q)) = _
    rw [ev_add,e,ih,← add_mul]
    simp [ev]

@[simp] theorem ev_sub : ev x (sub p q) = ev x p - ev x q := by simp [sub,sub_eq_add_neg]
@[simp] theorem ev_sum (l : List Pol) : ev x (sum l) = (l.map (ev x)).sum := by
  induction l with
  | nil => simp [sum]
  | cons a l ih => simp [sum] at ih ⊢; exact ih
@[simp] theorem ev_prod (l : List Pol) : ev x (prod l) = (l.map (ev x)).prod := by
  induction l with
  | nil => simp [prod]
  | cons a l ih =>
    change ev x (mul a (prod l)) = _
    rw [ev_mul,ih,List.map_cons,List.prod_cons]

theorem continuous_ev (p : Pol) : Continuous fun x => ev x p := by
  have h (a : Mon) : Continuous fun x => term x a := by
    unfold term
    have aux (l : List ℕ) : Continuous fun x : StreamR => (l.map x).prod := by
      induction l with
      | nil => simp; exact continuous_const
      | cons i l ih => simp only [List.map_cons,List.prod_cons]; exact (continuous_apply i).mul ih
    exact continuous_const.mul (aux _)
  unfold ev
  induction p with
  | nil => simp; exact continuous_const
  | cons a p ih => simp only [List.map_cons,List.sum_cons]; exact (h a).add ih

theorem variation {x y : StreamR} {k : ℕ} {p : Pol} (hp : uses k p)
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    (h : ∀ i < k, |x i - y i| ≤ mesh k) :
    |ev x p - ev y p| ≤ size p * mesh k := by
  have ht : Bound (mesh k) (ev x p) (ev y p) (size p) := by
    apply Bound.sum
    intro a ha
    have hv : Bound (mesh k) (a.2.map x).prod (a.2.map y).prod (2 ^ a.2.length) := by
      simpa only [mul_one] using Bound.prod (A := 1) (f := x) (g := y) (l := a.2)
        (mesh_pos k).le (fun i hi => by
          simpa [Bound] using And.intro (hx i) (And.intro (hy i) (h i (hp a ha i hi))))
    exact (Bound.const (mesh_pos k).le (Fr.abs_val a.1)).mul hv
  exact ht.2.2
end
end Pol

def Signs (l : List Pol) (x : StreamR) := ∀ p ∈ l, 0 < Pol.ev x p

@[simp] theorem signs_append (l m : List Pol) (x : StreamR) :
    Signs (l ++ m) x ↔ Signs l x ∧ Signs m x := by
  simp only [Signs,List.forall_mem_append]

@[simp] theorem signs_cons (p : Pol) (l : List Pol) (x : StreamR) :
    Signs (p :: l) x ↔ 0 < Pol.ev x p ∧ Signs l x := by simp [Signs]

@[simp] theorem signs_nil (x : StreamR) : Signs [] x := by simp [Signs]

theorem signs_flatMap {X : Type*} (l : List X) (f : X → List Pol) (x : StreamR) :
    Signs (l.flatMap f) x ↔ ∀ a ∈ l, Signs (f a) x := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

end GC.Cert
