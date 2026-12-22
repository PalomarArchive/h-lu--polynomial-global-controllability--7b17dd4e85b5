module

public import Bridge.Five
public import Bridge.Adjoin

/-! Apply (A.2) to (3.4) itself. The dependence on all inputs together
is at most quadratic along each affine line. -/
@[expose] public section
noncomputable section
open Finset
namespace GC
namespace OnPaths
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type} [Fintype ι]
theorem components {f : E → ι → ℝ} (h : ∀ i, OnPaths (fun z => f z i)) : OnPaths f := by
  classical
  let L := fun i : ι => ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i
  have hd (s : Finset ι) : OnPaths (fun x => ∑ i ∈ s, L i (f x i)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (OnPaths.const (E := E) (0 : ι → ℝ))
    | @insert i s hi ih =>
      simpa [Finset.sum_insert hi] using ((OnPaths.linear (L i)).comp (h i)).add ih
  have e : f = fun x => ∑ i, L i (f x i) := by
    funext x j
    simp [L,Finset.sum_apply,Pi.single_apply]
  rw [e]
  exact hd _

theorem coord {f : E → ι → ℝ} (hf : OnPaths f) (i : ι) : OnPaths (fun x => f x i) :=
  (OnPaths.linear (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i)).comp hf

theorem sum {u : ι → E → ℝ} (h : ∀ i, OnPaths (u i)) :
    OnPaths (fun x => ∑ i, u i x) := by
  classical
  generalize (univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simpa using (OnPaths.const (E := E) (0:ℝ))
  | @insert i s hi ih => simpa [sum_insert hi] using (h i).add ih

theorem mul {f g : E → ℝ} (hf : OnPaths f) (hg : OnPaths g) :
    OnPaths (fun x => f x * g x) := hf.smul hg

theorem square {f : E → ℝ} (hf : OnPaths f) : OnPaths (fun x => f x ^ 2) := by
  simpa [sq] using hf.mul hf
end OnPaths

namespace Test
variable {d ℓ : ℕ} {A : Family d ℓ} {r : Fin (d+1)}

theorem paths (A : Family d ℓ) (r : Fin (d+1)) :
    OnPaths (fun z : State d × Input d => damped A r z.2 z.1) := by
  have hx : OnPaths (fun z : State d × Input d => z.1.1.1) :=
    OnPaths.fst.comp (OnPaths.fst.comp OnPaths.fst)
  have hz : OnPaths (fun z : State d × Input d => z.1.1.2) :=
    OnPaths.snd.comp (OnPaths.fst.comp OnPaths.fst)
  have hu : OnPaths (fun z : State d × Input d => z.2.1.1) :=
    OnPaths.fst.comp (OnPaths.fst.comp OnPaths.snd)
  have hv : OnPaths (fun z : State d × Input d => z.2.1.2) :=
    OnPaths.snd.comp (OnPaths.fst.comp OnPaths.snd)
  have hb : OnPaths (fun z : State d × Input d => z.2.2.1) :=
    OnPaths.fst.comp (OnPaths.snd.comp OnPaths.snd)
  have hy : OnPaths (fun z : State d × Input d => z.2.2.2) :=
    OnPaths.snd.comp (OnPaths.snd.comp OnPaths.snd)
  unfold damped
  refine (hu.pair (OnPaths.components ?_)).pair ?_
  · intro i
    unfold planarField
    refine ((hz.coord i).neg.add ?_).add (hv.coord i)
    split_ifs
    · exact ((hu.coord i.1).neg.mul (hz.coord _)).add hb.square
    · exact (hu.coord i.1).mul (hz.coord _)
  have hs : OnPaths (fun z : State d × Input d => size z.1.1.1) :=
    OnPaths.sum (u := fun i (z : State d × Input d) => z.1.1.1 i ^ 2) fun i => (hx.coord i).square
  have hW : OnPaths (fun z : State d × Input d => W (z.1.1.1 0)) :=
    ((hx.coord 0).sub (.const 6)).mul ((OnPaths.const 7).sub (hx.coord 0))
  have hq (j : Fin ℓ) :
      OnPaths (fun z : State d × Input d => form A j z.1.1.1 z.2.2.2) := by
    unfold form
    refine OnPaths.sum (u := fun i (z : State d × Input d) => ∑ l, (A j i l : ℝ) * (z.1.1.1 i * z.2.2.2 l)) ?_
    intro i
    exact OnPaths.sum (u := fun l (z : State d × Input d) => (A j i l : ℝ) * (z.1.1.1 i * z.2.2.2 l))
      fun l => (OnPaths.const _).mul ((hx.coord i).mul (hy.coord l))
  have hl : OnPaths (fun z : State d × Input d => loss A z.1.1.1 z.2.2.1 z.2.2.2) := by
    simp only [loss,R_sq]
    refine (((hb.sub ((OnPaths.const _).mul ((OnPaths.const _).add hs))).square.add ?_).add ?_)
    · exact OnPaths.sum (u := fun i (z : State d × Input d) => (z.2.2.2 i - z.2.2.1 * z.1.1.1 i)^2)
        fun i => ((hy.coord i).sub (hb.mul (hx.coord i))).square
    · exact OnPaths.sum (u := fun j (z : State d × Input d) => form A j z.1.1.1 z.2.2.2 ^ 2) fun j => (hq j).square
  have hh : OnPaths (fun z : State d × Input d => z.1.2) := OnPaths.snd.comp OnPaths.fst
  unfold heightField
  refine (((((hh.neg.add ((hx.coord r).square.mul hW)).sub hl).sub (.const _)).sub
    ((OnPaths.const _).mul hb.square)).sub ?_).sub (((OnPaths.const _).mul hs).mul ?_)
  · exact OnPaths.sum (u := fun i (z : State d × Input d) => z.2.1.2 (i,true)) fun i => hv.coord (i,true)
  · exact OnPaths.sum (u := fun i (z : State d × Input d) => z.2.1.2 i ^ 2) fun i => (hv.coord i).square

section Lines
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {ι : Type} [Fintype ι]
    {f g : ℝ → E}

def Quad (f : ℝ → E) := ∃ b c : E, ∀ t : ℝ, f t = f 0 + t • b + t^2 • c

theorem Quad.line (a b : E) : Quad (fun t => a + t • b) := by
  exact ⟨b,0,by simp⟩

theorem Quad.const (a : E) : Quad (fun _ => a) := ⟨0,0,by simp⟩

theorem Quad.square (a b : ℝ) : Quad (fun t => (a + t*b)^2) := by
  refine ⟨2*a*b,b^2,fun t => ?_⟩
  simp only [smul_eq_mul]
  ring

theorem Quad.add (h : Quad f) (k : Quad g) : Quad (fun t => f t + g t) := by
  obtain ⟨a,b,ha⟩ := h
  obtain ⟨c,d,hc⟩ := k
  refine ⟨a+c,b+d,fun t => ?_⟩
  dsimp only
  rw [ha t,hc t]
  module

theorem Quad.sub (h : Quad f) (k : Quad g) : Quad (fun t => f t - g t) := by
  obtain ⟨a,b,ha⟩ := h
  obtain ⟨c,d,hc⟩ := k
  refine ⟨a-c,b-d,fun t => ?_⟩
  dsimp only
  rw [ha t,hc t]
  module

theorem Quad.mul {f : ℝ → ℝ} (a : ℝ) (h : Quad f) : Quad (fun t => a * f t) := by
  obtain ⟨b,c,hb⟩ := h
  refine ⟨a*b,a*c,fun t => ?_⟩
  dsimp only
  rw [hb t]
  simp only [smul_eq_mul]
  ring

theorem Quad.pair {g : ℝ → G} (h : Quad f) (k : Quad g) : Quad (fun t => (f t,g t)) := by
  obtain ⟨a,b,ha⟩ := h
  obtain ⟨c,d,hc⟩ := k
  exact ⟨(a,c),(b,d),fun t => Prod.ext (ha t) (hc t)⟩

theorem Quad.sum {f : ι → ℝ → ℝ} (h : ∀ i, Quad (f i)) :
    Quad (fun t => ∑ i, f i t) := by
  choose b c hc using h
  refine ⟨∑ i, b i,∑ i, c i,fun t => ?_⟩
  rw [Finset.smul_sum,Finset.smul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => hc i t

theorem Quad.components {f : ℝ → ι → ℝ} (h : ∀ i, Quad (fun t => f t i)) : Quad f := by
  choose b c hc using h
  exact ⟨b,c,fun t => funext fun i => hc i t⟩
end Lines

theorem form_line (A : Family d ℓ) (j : Fin ℓ) (x y v : Point d) (t : ℝ) :
    form A j x (y + t • v) = form A j x y + t * form A j x v := by
  unfold form
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem quadratic (A : Family d ℓ) (r : Fin (d+1)) : Integrator.QuadInput (damped A r) := by
  rintro ⟨⟨x,z⟩,h⟩ ⟨⟨u,v⟩,b,y⟩ ⟨⟨U,V⟩,B,Y⟩
  suffices Quad (fun t => damped A r (((u,v),b,y) + t • (((U,V),B,Y) : Input d)) ((x,z),h)) by
    simpa [Quad] using this
  simp only [damped,Prod.mk_add_mk,Prod.smul_mk,smul_eq_mul]
  refine ((Quad.line u U).pair (Quad.components ?_)).pair ?_
  · intro i
    simp only [planarField,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    refine ((Quad.const _).add ?_).add (Quad.line _ _)
    split_ifs
    · refine Quad.add ?_ (Quad.square b B)
      convert Quad.line (-u i.1 * z (i.1,false)) (-U i.1 * z (i.1,false)) using 1
      funext t
      simp only [smul_eq_mul]
      ring
    · convert Quad.line (u i.1 * z (i.1,true)) (U i.1 * z (i.1,true)) using 1
      funext t
      simp only [smul_eq_mul]
      ring
  have hl : Quad (fun t => loss A x (b+t*B) (y + t • Y)) := by
    unfold loss
    refine (Quad.add ?_ ?_).add ?_
    · convert Quad.square (b - (K A + 1)*R x^2) B using 1
      funext t
      ring
    · apply Quad.sum (f := fun i t => ((y+t • Y) i - (b+t*B)*x i)^2)
      intro i
      convert Quad.square (y i-b*x i) (Y i-B*x i) using 1
      funext t
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    · apply Quad.sum (f := fun j t => form A j x (y+t • Y)^2)
      intro j
      simp_rw [form_line]
      exact Quad.square _ _
  unfold heightField
  refine (((((Quad.const _).sub hl).sub (.const _)).sub (Quad.mul _ (Quad.square b B))).sub
    ?_).sub (Quad.mul _ ?_)
  · exact Quad.sum (f := fun i t => (v+t • V) (i,true)) fun i => Quad.line _ _
  · exact Quad.sum (f := fun i t => (v+t • V) i ^ 2) fun i => Quad.square _ _

/-- The hypotheses for (A.2) are discharged for Construction 3.2. -/
theorem extended (A : Family d ℓ) (r : Fin (d+1)) :
    NoPatch (aug (Integrator.extend (damped A r))) ∧
    (Unbounded A r → Prescribed (Integrator.extend (damped A r))) ∧
    (¬Unbounded A r → Barrier (Integrator.extend (damped A r))) := by
  refine ⟨Integrator.noPatch (paths A r) (quadratic A r) (noPatch A r),
    fun h => Integrator.prescribed (paths A r) (quadratic A r) (noPatch A r) (prescribed h),?_⟩
  intro h
  obtain ⟨S,⟨p,hp⟩,⟨q,hq⟩,hs⟩ := barrier h
  refine ⟨{z | z.1 ∈ S},⟨(p,0),hp⟩,⟨(q,0),hq⟩,?_⟩
  intro T ht u γ _ hd
  have hc : ContinuousOn γ (Set.Icc 0 T) := fun t hm => (hd t hm).continuousWithinAt
  exact hs T ht (fun t => (γ t).2) (fun t => (γ t).1)
    hc.snd (fun t hm => deriv_fst (hd t hm))

end Test
end GC
