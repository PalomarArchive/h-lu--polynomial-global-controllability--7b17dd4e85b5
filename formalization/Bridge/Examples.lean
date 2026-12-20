module

public import Bridge.BoxGuarantees

/-! Independent boundary checks for the two verifiers. These examples
are downstream of the soundness and completeness proofs. No result in
the classification uses the examples. -/
@[expose] public section
namespace GC.Examples
open Target Cert Denumerable Set

def integratorCode := Encodable.encode ([[]] : Drift)

theorem integrator_valid : driftOK 1 integratorCode := by
  rw [driftOK,integratorCode,ofNat_encode]
  unfold validDrift
  decide

/-- A controllable system with a hard upper bound on positive velocity. -/
abbrev asymmetric : System := (1,1,[[(1,1,[],[]),(-1,1,[],[0,0])]])

def asymCode := Encodable.encode asymmetric

theorem asym_valid : inputOK asymCode := by
  rw [asymCode,inputOK,ofNat_encode]
  unfold valid
  decide

/-- Example 4.1 of the article, with its cubic control term. -/
abbrev escape : System := (1,1,[[(1,4096,[0,0],[]),(8,1,[],[0]),(1,1,[],[0,0,0])]])

theorem escape_valid : valid escape := by
  unfold valid
  decide

noncomputable section

theorem asym_field (u x : Vec 1) : field asymmetric u x = fun _ => 1 - (u 0)^2 := by
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  simp [asymmetric,field,factors,hi]
  ring

private theorem line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x v : E) {T : ℝ} (ht : 0 ≤ T) :
    Segment (fun _ => v) x T (x + T • v) := by
  refine ⟨ht,fun s => x + s • v,by simp,rfl,fun s _ => ?_⟩
  simpa using ((hasDerivAt_id' s).smul_const v).const_add x |>.hasDerivWithinAt
    (s := Icc (0:ℝ) T)

theorem integrator_prescribed : Prescribed (restricted 0 integratorCode) := by
  intro p q t ht
  let u := (q 0 - p 0) / t
  have eq : restricted 0 integratorCode u = fun _ _ => u := by
    funext x i
    have hi : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    rw [restricted,integratorCode,ofNat_encode,lastSystem]
    simp [drift,hi]
  apply Reach.single (u := u)
  rw [eq]
  suffices h : p + t • (fun _ : Fin 1 => u) = q from h ▸ line _ _ ht.le
  funext i
  have hi : i = 0 := Subsingleton.elim (α := Fin 1) i 0
  simp only [hi,Pi.add_apply,Pi.smul_apply,smul_eq_mul,u]
  field_simp
  ring

theorem integrator_certificates (b : Bool) (j : ℕ) :
    ∃ a, accept (scalarValid 0) (scalarTest 0 b) (integratorCode,j,a) = true := by
  cases b
  · exact ((scalar_free_spec 0).2.2 _).1.mp ⟨integrator_valid,integrator_prescribed.global⟩ j
  · exact ((scalar_timed_spec 0).2.2 _).1.mp ⟨integrator_valid,integrator_prescribed⟩ j

theorem asym_free : Global (field asymmetric) := by
  intro x y
  change Vec 1 at x y
  let t := max 1 (y 0 - x 0)
  have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hv : 0 ≤ 1 - (y 0 - x 0) / t :=
    sub_nonneg.mpr ((div_le_one ht).mpr (le_max_right _ _))
  let u : Vec 1 := fun _ => Real.sqrt (1 - (y 0 - x 0) / t)
  refine ⟨t,ht.le,Reach.single (u := u) ?_⟩
  have e : field asymmetric u = fun _ => fun _ => 1 - (u 0)^2 := funext (asym_field u)
  rw [e]
  suffices h : x + t • (fun _ : Fin 1 => 1 - (u 0)^2) = y from h ▸ line x _ ht.le
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  simp only [hi,Pi.add_apply,Pi.smul_apply,smul_eq_mul,u,Real.sq_sqrt hv]
  field_simp
  ring

theorem asym_speed {x y : Vec 1} {w : Word (Vec 1)} (h : Run (field asymmetric) x w y) :
    y 0 ≤ x 0 + duration w := by
  induction h with
  | nil => simp [duration]
  | @cons p z q u d w hd k _ ih =>
    have e : field asymmetric u = fun _ => fun _ => 1 - (u 0)^2 := funext (asym_field u)
    rw [e] at k
    obtain ⟨_,γ,hp,hz,hγ⟩ := k
    obtain ⟨_,δ,hδ,he,hd'⟩ := line p (fun _ => 1 - (u 0)^2) hd.le
    have eq := Solves.unique contDiff_const hγ hd' (hp.trans hδ.symm) (show d ∈ Icc 0 d from ⟨hd.le,le_rfl⟩)
    have h0 := congrFun (hz.symm.trans (eq.trans he)) 0
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h0
    rw [duration]
    nlinarith [mul_nonneg hd.le (sq_nonneg (u 0))]

/-- Every closed pair box has a free-time certificate. Already at the
singleton time 1, no certificate works for the very first timed box. -/
theorem asymmetric_certificates :
    (∀ j, ∃ a, accept generalValid (generalTest false) (asymCode,j,a) = true) ∧
      (∀ a, reject generalValid (generalTest true) (asymCode,0,a) = true) := by
  have hv : generalValid asymCode = true := decide_eq_true asym_valid
  refine ⟨(general_free_spec.2.2 asymCode).1.mp ⟨asym_valid,?_⟩,fun a => ?_⟩
  · rw [free,asymCode,ofNat_encode]
    exact asym_free
  · rw [reject,Bool.and_eq_true]
    refine ⟨hv,?_⟩
    simp only [Bool.not_eq_true',← Bool.not_eq_true]
    intro h
    have ha : timeCheck (asymCode,0,a) := of_decide_eq_true h
    simp only [timeCheck,asymCode,ofNat_encode] at ha
    have mem : (((-1,1) : Vec 1 × Vec 1),(1:ℝ)) ∈ Boxes.timed 1 0 := by
      simp [Boxes.timed,Boxes.ordinary,Boxes.radius,Metric.mem_closedBall,Prod.norm_def]
    obtain ⟨w,hw,hr⟩ := timed_sound ha mem
    have := asym_speed hr
    norm_num [hw] at this

theorem escape_field (u x : Vec 1) :
    field escape u x 0 = x 0 ^ 2 / 4096 + 8*u 0 + (u 0)^3 := by
  simp [escape,field,factors]
  ring

/-- A trajectory with input zero cannot exist through the escape time.
For a putative solution x, compare the second components of two lifted
solutions, (T-t)x(t)-4096 and zero, using uniqueness. -/
theorem finite_escape (p q : Vec 1) (hp : 0 < p 0) :
    ¬ Segment (field escape 0) p (4096 / p 0) q := by
  let T : ℝ := 4096 / p 0
  let f := fun z : ℝ × ℝ => (z.1^2/4096,z.1/4096*z.2)
  have hf : ContDiff ℝ 1 f := by unfold f; fun_prop
  rintro ⟨ht,γ,hp₀,_,hd⟩
  let x := fun t => γ t 0
  have dx (t) (h : t ∈ Icc 0 T) :
      HasDerivWithinAt x (x t ^ 2 / 4096) (Icc 0 T) t := by
    simpa only [escape_field,Pi.zero_apply,mul_zero,zero_pow (by decide : 3 ≠ 0),add_zero]
      using (hasDerivWithinAt_pi.mp (hd t h) 0)
  let y := fun t => (x t,(T-t)*x t-4096)
  let z := fun t => (x t,(0:ℝ))
  have hy : Solves f T y := by
    intro t h
    have h₂ := (((hasDerivAt_id' t).const_sub T).hasDerivWithinAt.mul (dx t h)).sub_const 4096
    have eq : f (y t) = (x t ^ 2 / 4096, -1 * x t + (T-t) * (x t ^ 2 / 4096)) := by
      simp only [f,y,Prod.mk.injEq,true_and]
      ring
    rw [eq]
    exact (dx t h).prodMk h₂
  have hz : Solves f T z := by
    intro t h
    simpa only [z,f,mul_zero] using
      (dx t h).prodMk (hasDerivWithinAt_const t (Icc 0 T) (0:ℝ))
  have e : y 0 = z 0 := by simp [y,z,T,x,hp₀,hp.ne']
  have h := congrArg Prod.snd (Solves.unique hf hy hz e (show T ∈ Icc 0 T from ⟨ht,le_rfl⟩))
  norm_num [y,z] at h

/-- Even a passing endpoint inequality alone cannot certify a solution
up to this time. Every choice of the radius and subdivision is ruled out. -/
theorem escape_rejected (p q w : Vec 1) (hp : 0 < p 0) (j R N : ℕ) :
    ¬ pointTest escape p q j w [(0,4096 / p 0)] R N := by
  intro h
  obtain ⟨_,hr,_⟩ := point_sound h
  obtain ⟨_,y,hy,_⟩ := hr.split
  exact finite_escape p y hp hy

end
end GC.Examples
