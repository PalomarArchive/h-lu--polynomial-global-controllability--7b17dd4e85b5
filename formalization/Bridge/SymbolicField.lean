module

public import Bridge.Vectors

/-! Algebraic compilation of a rational field and a single normalized
Euler update. An invalid denominator evaluates to zero on both sides. -/
@[expose] public section
namespace GC.Cert
open Target

def factorsP (n : ℕ) (x : PV) (l : List ℕ) :=
  Pol.prod (l.map fun i => if i < n then atP x i else [])

def termP (s : System) (x u : PV) (t : Term) :=
  Pol.mul (Pol.mul (Pol.C (Fr.frac t.1 t.2.1)) (factorsP s.1 x t.2.2.1))
    (factorsP s.2.1 u t.2.2.2)

def rowP (s : System) (x u : PV) (i : ℕ) :=
  Pol.sum ((s.2.2.getD i []).map (termP s x u))

def advanceP (s : System) (N : ℕ) (x : PV) (a : PA) :=
  tab s.1 fun i => Pol.add (atP x i)
    (Pol.mul (unitFrac N) (Pol.mul a.2 (rowP s x a.1 i)))

def readyP (s : System) (R : ℕ) (a : PA) :=
  a.2 :: Pol.sub (num R) a.2 :: inside s.2.1 a.1 (num R)

def residual (n j : ℕ) (x q w : PV) :=
  tab n fun i => Pol.sub (Pol.sub (atP x i) (atP q i)) (Pol.mul (unitFrac j) (atP w i))

section
variable {X : Type} [Primcodable X] {n j : X → ℕ} {x u w : X → PV}
  {s : X → System} {a : X → PA}
@[fun_prop] theorem factorsP_pr {l : X → List ℕ} (hn : Primrec n) (hx : Primrec x) (hl : Primrec l) :
    Primrec fun t => factorsP (n t) (x t) (l t) := by unfold factorsP; fun_prop
@[fun_prop] theorem termP_pr {a : X → Term} (hs : Primrec s) (hx : Primrec x) (hu : Primrec u)
    (ha : Primrec a) : Primrec fun t => termP (s t) (x t) (u t) (a t) := by
  unfold termP; fun_prop
@[fun_prop] theorem rowP_pr (hs : Primrec s) (hx : Primrec x) (hu : Primrec u) (hn : Primrec n) :
    Primrec fun t => rowP (s t) (x t) (u t) (n t) := by unfold rowP; fun_prop
@[fun_prop] theorem advanceP_pr (hs : Primrec s) (hn : Primrec n) (hx : Primrec x) (ha : Primrec a) :
    Primrec fun t => advanceP (s t) (n t) (x t) (a t) := by unfold advanceP; fun_prop
@[fun_prop] theorem readyP_pr (hs : Primrec s) (hn : Primrec n) (ha : Primrec a) :
    Primrec fun t => readyP (s t) (n t) (a t) := by unfold readyP; fun_prop
@[fun_prop] theorem residual_pr (hn : Primrec n) (hj : Primrec j) (hx : Primrec x)
    (hu : Primrec u) (hw : Primrec w) :
    Primrec fun t => residual (n t) (j t) (x t) (u t) (w t) := by unfold residual; fun_prop
end

variable (z : StreamR) (s : System)

@[simp] theorem ev_factorsP (n : ℕ) (x : PV) (l : List ℕ) :
    Pol.ev z (factorsP n x l) = factors (vec z n x) l := by
  rw [factorsP,Pol.ev_prod,List.map_map,factors]
  congr 2
  funext i
  by_cases h : i < n <;> simp [h,vec]

theorem ev_termP (x u : PV) (t : Term) :
    Pol.ev z (termP s x u t) = (t.1:ℝ) / t.2.1 * factors (vec z s.1 x) t.2.2.1 *
      factors (vec z s.2.1 u) t.2.2.2 := by simp [termP]

theorem ev_rowP (x u : PV) (i : Fin s.1) :
    Pol.ev z (rowP s x u i.val) = field s (vec z s.2.1 u) (vec z s.1 x) i := by
  simp [rowP,Pol.ev_sum,List.map_map,Function.comp_def,ev_termP,field]

@[simp] theorem ev_advanceP (N : ℕ) (x : PV) (a : PA) :
    vec z s.1 (advanceP s N x a) =
      advance s (mesh N) (vec z s.1 x) (interpret z s.2.1 a) := by
  funext i
  rw [advanceP,vec_tab,Pol.ev_add,Pol.ev_mul,Pol.ev_mul,ev_unitFrac,ev_rowP]
  rfl

@[simp] theorem readyP_iff (R : ℕ) (a : PA) :
    Signs (readyP s R a) z ↔ Ready R (interpret z s.2.1 a) := by
  simp [readyP,Ready,interpret]

@[simp] theorem ev_residual (n j : ℕ) (x q w : PV) :
    vec z n (residual n j x q w) = vec z n x - vec z n q - mesh j • vec z n w := by
  funext i
  rw [residual,vec_tab,Pol.ev_sub,Pol.ev_sub,Pol.ev_mul,ev_unitFrac]
  rfl

end GC.Cert
