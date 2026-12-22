module

public import Bridge.SymbolicField

/-! A primitive recursive compiler for every single-parameter Euler test,
including all vertices of all segments. -/
@[expose] public section
namespace GC.Cert
open Target

def vertexTest (s : System) (R : ℕ) (x : PV) :=
  inside s.1 x (Pol.sub (num R) (num 1))

def transition (s : System) (R N : ℕ) (b : PV × List Pol) (a : PA) :=
  (advanceP s N b.1 a,b.2 ++ vertexTest s R b.1 ++ readyP s R a)

def execute (s : System) (R N : ℕ) (x : PV) (l : List PA) :=
  l.foldl (transition s R N) (x,[])

def errorP (s : System) (R k N : ℕ) :=
  Pol.mul (num (numerator s R k)) (unitFrac N)

def checks (s : System) (x q w : PV) (j : ℕ) (l : List PA) (R N : ℕ) : List Pol :=
  let b := execute s R N x (chunks N l)
  let e := errorP s R l.length N
  [Pol.sub (num R) (num 1),Pol.sub (num 1) e] ++
    (b.2 ++ vertexTest s R b.1) ++
    inside s.1 (residual s.1 j b.1 q w) (Pol.sub (unitFrac j) e)

section
variable {X : Type} [Primcodable X] {s : X → System} {r k n j : X → ℕ}
    {x q w : X → PV} {l : X → List PA}

@[fun_prop] theorem vertexTest_pr (hs : Primrec s) (hr : Primrec r) (hx : Primrec x) :
    Primrec fun i => vertexTest (s i) (r i) (x i) := by unfold vertexTest; fun_prop

@[fun_prop] theorem transition_pr {b : X → PV × List Pol} {a : X → PA}
    (hs : Primrec s) (hr : Primrec r) (hn : Primrec n) (hb : Primrec b) (ha : Primrec a) :
    Primrec fun i => transition (s i) (r i) (n i) (b i) (a i) := by unfold transition; fun_prop

@[fun_prop] theorem execute_pr (hs : Primrec s) (hr : Primrec r) (hn : Primrec n)
    (hx : Primrec x) (hl : Primrec l) :
    Primrec fun i => execute (s i) (r i) (n i) (x i) (l i) := by unfold execute; fun_prop

@[fun_prop] theorem errorP_pr (hs : Primrec s) (hr : Primrec r) (hk : Primrec k)
    (hn : Primrec n) :
    Primrec fun i => errorP (s i) (r i) (k i) (n i) := by unfold errorP numerator; fun_prop

@[fun_prop] theorem checks_pr (hs : Primrec s) (hx : Primrec x) (hq : Primrec q) (hw : Primrec w)
    (hj : Primrec j) (hl : Primrec l) (hr : Primrec r) (hn : Primrec n) :
    Primrec fun i => checks (s i) (x i) (q i) (w i) (j i) (l i) (r i) (n i) := by
  unfold checks
  fun_prop
end

variable (z : StreamR) (s : System) (R N : ℕ)
@[simp] theorem vertexTest_iff (x : PV) :
    Signs (vertexTest s R x) z ↔ ‖vec z s.1 x‖ < (R:ℝ)-1 := by simp [vertexTest]

@[simp] theorem ev_errorP (k : ℕ) : Pol.ev z (errorP s R k N) = major s R k N := by
  simp [errorP,major]

theorem execute_loop (l : List PA) (b : PV × List Pol) :
    let y := l.foldl (transition s R N) b
    let L := l.map (interpret z s.2.1)
    vec z s.1 y.1 = endval s (mesh N) (vec z s.1 b.1) L ∧
    (Signs (y.2 ++ vertexTest s R y.1) z ↔
      Signs b.2 z ∧ Scan s R (mesh N) (vec z s.1 b.1) L) := by
  induction l generalizing b with
  | nil => simp [endval,Scan]
  | cons a l ih =>
    obtain ⟨he,hh⟩ := ih (transition s R N b a)
    simp only [List.foldl_cons,List.map_cons,Scan,he,hh]
    simp only [endval,List.foldl_cons,transition,ev_advanceP,
      signs_append,vertexTest_iff,readyP_iff,and_assoc,true_and]


theorem map_chunks {A B : Type} (f : A → B) (l : List A) :
    (chunks N l).map f = chunks N (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [chunks] at ih ⊢; exact ih

theorem checks_iff (x q w : PV) (j : ℕ) (l : List PA) :
    Signs (checks s x q w j l R N) z ↔
    pointTest s (vec z s.1 x) (vec z s.1 q) j (vec z s.1 w)
      (l.map (interpret z s.2.1)) R N := by
  obtain ⟨he,hh⟩ := execute_loop z s R N (chunks N l) (x,[])
  simp only [map_chunks,signs_nil,true_and] at he hh
  unfold checks execute pointTest
  simp only [signs_append,signs_cons,signs_nil,and_true,Pol.ev_sub,ev_num,Nat.cast_one,
    ev_errorP,inside_iff,ev_residual,ev_unitFrac,he,hh,List.length_map,zero_add,
    lt_sub_iff_add_lt,and_assoc]

end GC.Cert
