module

public import Bridge.Scan

/-! Strict finite tests equivalent to tracking at a parameter. The
exponential in Grönwall's estimate is majorized by an integer power of
three. Numerical tests involve only ordered ring operations and fractions. -/
@[expose] public section
noncomputable section
open Filter Metric Real
open scoped Topology NNReal
namespace GC.Cert
open Target
variable {s : System} {R N j : ℕ} {x q w z : Vec s.1} {l : Word (Vec s.2.1)}

def numerator (s : System) (R k : ℕ) := cap s R * 3^(k * cap s R)
def major (s : System) (R k N : ℕ) := (numerator s R k : ℝ) * mesh N

theorem major_small (s : System) (R k : ℕ) : Tendsto (major s R k) atTop (𝓝 0) := by
  simpa only [mul_zero] using!
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (numerator s R k : ℝ)

theorem base_le (s : System) (R k N : ℕ) : (cap s R : ℝ) * mesh N ≤ major s R k N := by
  apply mul_le_mul_of_nonneg_right _ (mesh_pos N).le
  exact_mod_cast (le_mul_of_one_le_right (Nat.zero_le (cap s R))
    (one_le_pow₀ (show 1 ≤ (3:ℕ) by decide) (n := k * cap s R)))

theorem error_lt (s : System) (R N : ℕ) (l : Word (Vec s.2.1)) :
    error s R (mesh N) (0+(chunks N l).length * mesh N) < major s R l.length N := by
  let K := cap s R
  have hk : (0:ℝ) < K := Nat.cast_pos.mpr (cap_pos _ _)
  have hn : (0:ℝ) < N+1 := by positivity
  have hn' : (0:ℝ) < mesh N := mesh_pos _
  have e : (K:ℝ)*(0+(chunks N l).length * mesh N) = ((l.length*K : ℕ):ℝ)*1 := by
    rw [length_chunks,mesh,zero_add]
    push_cast
    field_simp
  have he : exp ((K:ℝ)*(0+(chunks N l).length * mesh N)) ≤ 3^(l.length*K) := by
    rw [e,exp_nat_mul]
    exact pow_le_pow_left₀ (exp_nonneg 1) exp_one_lt_three.le _
  unfold error Euler.err major numerator
  rw [NNReal.coe_natCast,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  change (K:ℝ)*mesh N*(_-1) < K*3^(l.length*K)*mesh N
  rw [mul_right_comm (K:ℝ) (mesh N)]
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hk) hn'

def pointTest (s : System) (x q : Vec s.1) (j : ℕ) (w : Vec s.1) (l : Word (Vec s.2.1))
    (R N : ℕ) : Prop :=
  1 < (R:ℝ) ∧ major s R l.length N < 1 ∧ Scan s R (mesh N) x (chunks N l) ∧
    ‖endval s (mesh N) x (chunks N l) - q - mesh j • w‖ + major s R l.length N < mesh j

private theorem shift {a b c : Vec s.1} {ε : ℝ} (h : dist a b < ε) :
    ‖a - q - c‖ < ‖b - q - c‖ + ε := by
  have he := norm_sub_norm_le (a-q-c) (b-q-c)
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at he
  rw [dist_eq_norm] at h
  linarith

theorem point_sound (h : pointTest s x q j w l R N) :
    ∃ y, Run (field s) x l y ∧ ‖y - q - mesh j • w‖ < mesh j := by
  obtain ⟨hr,hm,hc,he⟩ := h
  have e := error_lt s R N l
  obtain ⟨y,hy,hy'⟩ := hc.sound (x := x) (t := 0) hr (mesh_pos N) (by simp [error,Euler.err])
    (e.trans hm)
  exact ⟨y,recombine hy,(shift (hy'.trans_lt e)).trans he⟩

theorem point_complete (h : Run (field s) x l z)
    (hz : ‖z - q - mesh j • w‖ < mesh j) :
    ∀ᶠ R : ℕ in atTop, ∀ᶠ N : ℕ in atTop, pointTest s x q j w l R N := by
  filter_upwards [safe_eventually h,eventually_gt_atTop 1] with R hs hr
  have hR : 1 < (R:ℝ) := by exact_mod_cast hr
  have hδ : 0 < (mesh j - ‖z - q - mesh j • w‖)/2 := by linarith
  filter_upwards [(major_small s R l.length).eventually (gt_mem_nhds zero_lt_one),
    (major_small s R l.length).eventually (gt_mem_nhds hδ)] with N hm hd
  have e := error_lt s R N l
  obtain ⟨hc,he⟩ := scan_complete (s := s) (y := x) (t := 0) hR (mesh_pos N)
    ((base_le s R l.length N).trans_lt hm) (hs N)
    (by simp [error,Euler.err]) (e.trans hm)
  have he' := he.trans_lt e
  rw [dist_comm] at he'
  have hs' := shift (s := s) (q := q) (c := mesh j • w) he'
  refine ⟨hR,hm,hc,?_⟩
  change major s R l.length N < _ at hd
  linarith

theorem point_iff :
    (∃ y, Run (field s) x l y ∧ ‖y - q - mesh j • w‖ < mesh j) ↔
      ∃ R N, pointTest s x q j w l R N := by
  constructor
  · rintro ⟨_,hy,hz⟩
    obtain ⟨R,hR⟩ := (point_complete hy hz).exists
    exact ⟨R,hR.exists⟩
  · rintro ⟨_,_,h⟩
    exact point_sound h

end GC.Cert
