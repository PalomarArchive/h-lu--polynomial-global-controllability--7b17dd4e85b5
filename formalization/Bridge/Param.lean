module

public import Bridge.Template

/-! Uniform polynomial families. The index is a natural number and
integer coefficients are primitive recursive and are computed by finite
integer programs when just the leading matrix entry varies.
Rational constants are independent of that index. -/
@[expose] public section
noncomputable section
open Finset
namespace GC

inductive Param (n : ℕ) : ℕ → (ℕ → Vec n → ℝ) → Prop
  | fixed {d : ℕ} {f : Vec n → ℝ} : QPoly n d f → Param n d (fun _ => f)
  | int {d : ℕ} {c : ℕ → ℤ} : Target.Basic c → Param n d (fun a _ => (c a : ℝ))
  | add {d f g} : Param n d f → Param n d g → Param n d (fun a x => f a x + g a x)
  | mul {d k f g} : Param n d f → Param n k g → Param n (d+k) (fun a x => f a x * g a x)
  | mono {d k f} : Param n d f → d ≤ k → Param n k f

variable {n d k m : ℕ} {f g : ℕ → Vec n → ℝ}

namespace Param
theorem coord (i : Fin n) : Param n 1 (fun _ x => x i) := .fixed (.var i)
theorem rat (q : ℚ) : Param n d (fun _ _ => (q:ℝ)) := .fixed (QPoly.rat q)
theorem zero : Param n d (fun _ _ => (0:ℝ)) := .fixed QPoly.zero

theorem neg (h : Param n d f) : Param n d (fun a x => -f a x) := by
  simpa using h.mul (rat (d := 0) (-1))

theorem sub (h : Param n d f) (k : Param n d g) : Param n d (fun a x => f a x - g a x) := by
  simpa [sub_eq_add_neg] using h.add k.neg

theorem square (h : Param n 1 f) : Param n 2 (fun a x => f a x ^ 2) := by
  simpa [sq] using h.mul h

theorem sum {I : Type} [Fintype I] {u : I → ℕ → Vec n → ℝ}
    (h : ∀ i, Param n d (u i)) : Param n d (fun a x => ∑ i, u i a x) := by
  classical
  generalize (univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simpa using (zero (n := n) (d := d))
  | @insert i s hi ih => simpa [sum_insert hi] using (h i).add ih

theorem poly (h : Param n d f) (a : ℕ) : QPoly n d (f a) := by
  induction h with
  | fixed h => exact h
  | @int d c h => simpa using (QPoly.rat (n := n) (d := d) (c a))
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k
  | mono _ h k => exact k.mono h

theorem subst (h : Param n d f) {s : Vec m → Vec n}
    (hs : ∀ i, QPoly m 1 (fun x => s x i)) :
    Param m d (fun a x => f a (s x)) := by
  induction h with
  | fixed h => exact .fixed (h.subst hs)
  | int h => exact .int h
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k
  | mono _ h k => exact k.mono h

end Param

theorem Poly.lowDegree {C : Set ℝ} {f : Vec n → ℝ} (h : Poly C n d f) :
    (d = 0 → ∀ x, f x = f 0) ∧
    (d ≤ 1 → ∃ L : Vec n →L[ℝ] ℝ, ∀ x, f x = f 0 + L x) := by
  induction h with
  | const h => exact ⟨fun _ _ => rfl, fun _ => ⟨0,by simp⟩⟩
  | var i => exact ⟨by simp, fun _ => ⟨ContinuousLinearMap.proj i,by simp⟩⟩
  | add _ _ h k =>
    refine ⟨fun e x => congrArg₂ (· + ·) (h.1 e x) (k.1 e x),fun e => ?_⟩
    obtain ⟨L,hL⟩ := h.2 e
    obtain ⟨M,hM⟩ := k.2 e
    exact ⟨L+M,fun x => by simp only [hL x,hM x,add_apply]; ring⟩
  | @mul d k f g _ _ h l =>
    refine ⟨fun e x => congrArg₂ (· * ·) (h.1 (by omega) x) (l.1 (by omega) x),fun e => ?_⟩
    obtain ⟨L,hL⟩ := h.2 (by omega)
    obtain ⟨M,hM⟩ := l.2 (by omega)
    by_cases hd : d = 0
    · exact ⟨f 0 • M,fun x => by simp only [h.1 hd x,hM x,smul_apply,smul_eq_mul]; ring⟩
    · exact ⟨g 0 • L,fun x => by simp only [l.1 (by omega) x,hL x,smul_apply,smul_eq_mul]; ring⟩
  | mono _ _ h => exact ⟨fun _ => h.1 (by omega),fun _ => h.2 (by omega)⟩

namespace Target
def constant (z : ℤ) : List ZTerm := [(z,[])]

theorem eval_constant (z : ℤ) (x : Vec n) : eval x (constant z) = (z:ℝ) := by
  simp [eval,constant,value,factors]

theorem prod_ok {p q : List ZTerm} (h : rowOK n d p) (l : rowOK n k q) :
    rowOK n (d+k) (expand p q) := by
  intro t ht
  obtain ⟨s,hs,ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  rw [times,List.length_append]
  exact ⟨Nat.add_le_add (h s hs).1 (l u hu).1,
    fun i hi => (List.mem_append.mp hi).elim ((h s hs).2 i) ((l u hu).2 i)⟩

def Row (n d : ℕ) (f : ℕ → Vec n → ℝ) :=
  ∃ p : ℕ → List ZTerm, Planned p ∧ ∀ a, rowOK n d (p a) ∧ ∀ x, eval x (p a) = f a x

theorem Row.times (h : Row n d f) (l : Row n k g) :
    Row n (d+k) (fun a x => f a x * g a x) := by
  obtain ⟨p,hp,e⟩ := h
  obtain ⟨q,hq,s⟩ := l
  exact ⟨_,hp.mul hq, fun a => ⟨prod_ok (e a).1 (s a).1,fun x =>
    by rw [expand_eval,(e a).2,(s a).2]⟩⟩

theorem Row.scale (h : Row n d f) (m : ℕ) :
    Row n d (fun a x => (m:ℝ) * f a x) := by
  have k : Row n 0 (fun _ _ => (m:ℝ)) :=
    ⟨_,Planned.fixed (constant m),fun a => ⟨by simp [rowOK,constant],by simp [eval_constant]⟩⟩
  simpa using k.times h

theorem clear (h : Param n d f) :
    ∃ m : ℕ, 0 < m ∧ Row n d (fun a x => (m:ℝ)*f a x) := by
  induction h with
  | fixed h =>
    obtain ⟨m,hm,g⟩ := QPoly.clear h
    obtain ⟨p,hp,ep⟩ := normalize g
    exact ⟨m,hm,_,Planned.fixed p,fun _ => ⟨hp,ep⟩⟩
  | @int d c h =>
    have k : Planned (fun a => constant (c a)) := Planned.singleton h
    exact ⟨1,one_pos,_,k,fun a => ⟨by simp [constant,rowOK],by simp [eval_constant]⟩⟩
  | add _ _ h k =>
    obtain ⟨u,hu,H⟩ := h
    obtain ⟨v,hv,K⟩ := k
    obtain ⟨p,hp,ep⟩ := H.scale v
    obtain ⟨q,hq,eq⟩ := K.scale u
    refine ⟨u*v,mul_pos hu hv,_,hp.add hq,fun a => ⟨?_,?_⟩⟩
    · exact fun t ht => (List.mem_append.mp ht).elim ((ep a).1 t) ((eq a).1 t)
    · intro x
      have ha (s t) : eval x (s++t) = eval x s + eval x t := by simp [eval]
      dsimp only
      rw [ha,(ep a).2,(eq a).2]
      push_cast
      ring
  | mul _ _ h k =>
    obtain ⟨u,hu,H⟩ := h
    obtain ⟨v,hv,K⟩ := k
    refine ⟨u*v,mul_pos hu hv,?_⟩
    convert H.times K using 1
    funext a x
    push_cast
    ring
  | @mono d k f _ he h =>
    obtain ⟨b,hb,p,hp,ep⟩ := h
    exact ⟨b,hb,p,hp,fun a => ⟨fun t ht =>
      ⟨((ep a).1 t ht).1.trans he, ((ep a).1 t ht).2⟩,(ep a).2⟩⟩

/-- One positive integer clears every row for all input indices. -/
theorem uniform_drift {G : ℕ → Vec n → Vec n}
    (h : ∀ i, Param n 2 (fun a x => G a x i)) :
    ∃ (m : ℕ) (c : ℕ → ℕ), 0 < m ∧ Primrec c ∧ ByTemplate c ∧ ∀ a, driftOK n (c a) ∧
      drift n (Denumerable.ofNat Drift (c a)) = fun x => (m:ℝ) • G a x := by
  choose b hb H using fun i => clear (h i)
  let m := ∏ i, b i
  have hk (i) : Row n 2 (fun a x => (m:ℝ) * G a x i) := by
    obtain ⟨k,e⟩ := Finset.dvd_prod_of_mem b (Finset.mem_univ i)
    dsimp [m]
    rw [e]
    convert (H i).scale k using 1
    funext a x
    push_cast
    ring
  choose p hp ep using hk
  refine ⟨m,_,prod_pos fun i _ => hb i,
    Primrec.encode.comp (Primrec.list_ofFn fun i => (hp i).1),?_,fun a => ?_⟩
  · intro tail
    choose t ht et using fun i => (hp i).2 tail
    refine ⟨List.ofFn t,?_,fun e => ?_⟩
    · intro r hr
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
      exact ht i
    · simp only [instantiate,driftAt,List.map_ofFn,Function.comp_def,et]
  dsimp only [driftOK,Function.comp_def]
  rw [Denumerable.ofNat_encode]
  refine ⟨⟨List.length_ofFn,?_⟩,?_⟩
  · intro row hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact (ep i a).1
  · funext x i
    unfold drift
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp),List.getElem_ofFn]
    exact (ep i a).2 x

end Target
end GC
