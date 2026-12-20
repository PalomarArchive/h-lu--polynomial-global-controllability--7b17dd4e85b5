module

public import Bridge.FieldBounds

/-! Exact subdivision and recombination of physical control pieces.
The time step is the reciprocal of N+1, including N=0. -/
@[expose] public section
noncomputable section
open Set Filter
namespace GC.Cert
variable {n m R N : ℕ} {F : Vec m → Vec n → Vec n} {x y z : Vec n}
    {l v : Word (Vec m)} {a : Vec m × ℝ} {h : ℝ}

def chunks {X : Type*} (N : ℕ) (l : List X) := l.flatMap (List.replicate (N+1))

@[fun_prop] theorem chunks_pr {X Y : Type} [Primcodable X] [Primcodable Y]
    {f : X → ℕ} {g : X → List Y} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => chunks (f x) (g x)) := by unfold chunks; fun_prop

@[simp] theorem length_chunks {X : Type*} (N : ℕ) (l : List X) :
    (chunks N l).length = l.length * (N+1) := by
  induction l with
  | nil => simp [chunks]
  | cons a l ih =>
    change (List.replicate (N+1) a ++ chunks N l).length = _
    rw [List.length_append,List.length_replicate,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

def Ready (R : ℕ) (a : Vec m × ℝ) := 0 < a.2 ∧ a.2 < R ∧ ‖a.1‖ < R

/-- The exact orbit for refined pieces, with strict room at each vertex. -/
inductive Safe (F : Vec m → Vec n → Vec n) (R : ℕ) (h : ℝ) :
    Vec n → Word (Vec m) → Vec n → Prop
  | nil (x : Vec n) : ‖x‖ < (R:ℝ)-3 → Safe F R h x [] x
  | cons {x y z : Vec n} {a : Vec m × ℝ} {l : Word (Vec m)} : ‖x‖ < (R:ℝ)-3 → Ready R a →
      Segment (F a.1) x (h*a.2) y → Safe F R h y l z → Safe F R h x (a :: l) z

theorem Safe.bound (hs : Safe F R h x l y) : ‖x‖ < (R:ℝ)-3 := by
  cases hs with
  | nil _ hx => exact hx
  | cons hx _ _ _ => exact hx

private theorem block (hh : 0 < h) (ha : Ready R a) {γ : ℝ → Vec n} {T : ℝ}
    (hs : Solves (F a.1) T γ) (hb : ∀ t ∈ Icc 0 T, ‖γ t‖ < (R:ℝ)-3)
    (ht : Safe F R h (γ T) l z)
    (M : ℕ) (t : ℝ) (hp : 0 ≤ t) (he : T = t + M*(h*a.2)) :
    Safe F R h (γ t) (List.replicate M a ++ l) z := by
  induction M generalizing t with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at he
    simpa [← he] using ht
  | succ M ih =>
    have hd := mul_pos hh ha.1
    rw [Nat.cast_succ,add_mul,one_mul] at he
    have hstep : t + h*a.2 ≤ T := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) M) hd.le]
    rw [List.replicate_succ,List.cons_append]
    refine .cons (hb t ⟨hp,by linarith⟩) ha ?_ (ih (t+h*a.2) (by linarith) (by linarith))
    have hcut := hs.cut hp hstep
    rw [add_sub_cancel_left] at hcut
    exact ⟨hd.le,_,by simp,by rw [add_comm],hcut⟩

theorem safe_eventually (hr : Run F x l z) :
    ∀ᶠ R : ℕ in atTop, ∀ N, Safe F R (mesh N) x (chunks N l) z := by
  have large (c : ℝ) : ∀ᶠ R : ℕ in atTop, c < (R:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop c)
  induction hr with
  | nil x =>
    filter_upwards [large (‖x‖+3)] with R hR
    exact fun _ => .nil _ (by linarith)
  | @cons p q r u d w hd hs _ ih =>
    obtain ⟨_,γ,rfl,rfl,hγ⟩ := hs
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ.cont
    filter_upwards [large (C+3), large ‖u‖,large d,ih] with R hR hu hd' ht
    intro N
    have hN : (0:ℝ) < N + 1 := by positivity
    exact block (a := (u,d)) (mesh_pos N) ⟨hd,hd',hu⟩ hγ
      (fun t h => by linarith [hC t h]) (ht N) (N+1) 0 le_rfl
      (by simp only [mesh,Nat.cast_add,Nat.cast_one,zero_add]; field_simp)

def physical (h : ℝ) (l : Word (Vec m)) := l.map (fun a => (a.1,h*a.2))

private theorem peel (M : ℕ) (hr : Run F x (List.replicate M a ++ v) z) :
    ∃ y, Segment (F a.1) x (M*a.2) y ∧ Run F y v z := by
  induction M generalizing x with
  | zero => exact ⟨_,by simp; exact Segment.zero _ _,hr⟩
  | succ M ih =>
    rw [List.replicate_succ,List.cons_append] at hr
    obtain ⟨_,y,h,ht⟩ := hr.split
    obtain ⟨q,hq,hv⟩ := ih ht
    exact ⟨q,by rw [Nat.cast_succ,add_mul,one_mul,add_comm]; exact h.join hq,hv⟩

theorem recombine (hr : Run F x (physical (mesh N) (chunks N l)) z) : Run F x l z := by
  induction l generalizing x with
  | nil => exact hr
  | cons a l ih =>
    have h : physical (mesh N) (chunks N (a :: l)) =
        List.replicate (N+1) (a.1,mesh N*a.2) ++ physical (mesh N) (chunks N l) := by
      simp [physical,chunks]
    rw [h] at hr
    obtain ⟨y,hy,ht⟩ := peel _ hr
    have e : (↑(N+1:ℕ):ℝ) * (mesh N * a.2) = a.2 := by
      simp only [mesh,Nat.cast_add,Nat.cast_one]
      have : (0:ℝ) < N + 1 := by positivity
      field_simp
    change Segment (F a.1) x (_ * (mesh N * a.2)) y at hy
    rw [e] at hy
    rw [List.replicate_succ,List.cons_append] at hr
    exact .cons (pos_of_mul_pos_right hr.split.1 (mesh_pos N).le) hy (ih ht)

end GC.Cert
