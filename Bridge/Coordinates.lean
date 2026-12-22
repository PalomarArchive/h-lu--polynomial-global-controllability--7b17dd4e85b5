module

public import Bridge.FoldTangent
public import Bridge.Polynomial
public import Bridge.Scale

/-! Real coordinates for (A.8): X, the interleaved real and imaginary
parts of each plane, and finally α. C takes the first m real entries. -/
@[expose] public section
noncomputable section
open Set Function Complex
namespace GC
open Rotations

variable {p n m : ℕ}

def unpack (w : Vec (p*2)) : Planes p :=
  fun j => ⟨w (finProdFinEquiv (j,0)), w (finProdFinEquiv (j,1))⟩

def pack (y : Planes p) (i : Fin (p*2)) : ℝ :=
  let a := finProdFinEquiv.symm i
  if a.2 = 0 then (y a.1).re else (y a.1).im

@[simp] theorem unpack_pack (y : Planes p) : unpack (pack y) = y := by
  ext j; simp [pack,unpack]

@[simp] theorem pack_unpack (w : Vec (p*2)) : pack (unpack w) = w := by
  funext i
  obtain ⟨⟨j,k⟩,rfl⟩ := finProdFinEquiv.surjective i
  fin_cases k <;> simp [pack,unpack]

def packing (p : ℕ) : Planes p ≃L[ℝ] Vec (p*2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := pack
      invFun := unpack
      left_inv := unpack_pack
      right_inv := pack_unpack
      map_add' := by
        intro x y
        funext i
        simp [pack]
        split <;> rfl
      map_smul' := by
        intro r x
        funext i
        simp [pack]
        }

def cut (h : m ≤ p*2) : Planes p →L[ℝ] Vec m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y i => pack y (i.castLE h)
      map_add' := by
        intro x y
        funext i
        exact congrFun ((packing p).map_add x y) (i.castLE h)
      map_smul' := by
        intro r y
        funext i
        exact congrFun ((packing p).map_smul r y) (i.castLE h) }

theorem cut_surj (h : m ≤ p*2) : Surjective (cut h) := by
  intro w
  let v : Vec (p*2) := fun i => if hi : i.val < m then w ⟨i.val,hi⟩ else 0
  refine ⟨unpack v,?_⟩
  funext i
  change pack (unpack v) (i.castLE h) = w i
  simp [v]

abbrev Dim (n p : ℕ) := n + p*2 + 1
abbrev Space (n p : ℕ) := State (Vec n) (Planes p)

def encode (z : Space n p) : Vec (Dim n p) :=
  Fin.snoc (α := fun _ => ℝ) (Fin.append z.1.1 (pack z.1.2)) z.2

def decode (x : Vec (Dim n p)) : Space n p :=
  ((fun i => x (Fin.castAdd (p*2) i).castSucc,
    unpack (fun i => x (Fin.natAdd n i).castSucc)),x (Fin.last _))

theorem decode_encode (z : Space n p) : decode (encode z) = z := by
  simp only [decode,encode,Fin.snoc_castSucc,Fin.snoc_last,Fin.append_left,Fin.append_right,unpack_pack]

theorem encode_decode (x : Vec (Dim n p)) : encode (decode x) = x := by
  unfold encode decode
  simp only [pack_unpack]
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · rw [Fin.snoc_castSucc]
    refine Fin.addCases (m := n) (n := p*2) (fun l => ?_) (fun r => ?_) j <;> simp

def coords (n p : ℕ) : Space n p ≃L[ℝ] Vec (Dim n p) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := encode
      invFun := decode
      left_inv := decode_encode
      right_inv := encode_decode
      map_add' := by
        intro x y
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [encode]
        · refine Fin.addCases (m := n) (n := p*2) (fun l => ?_) (fun r => ?_) j
          · simp [encode]
          · simp only [encode,Prod.fst_add,Prod.snd_add,Pi.add_apply,Fin.snoc_castSucc,Fin.append_right]
            exact congrFun ((packing p).map_add x.1.2 y.1.2) r
      map_smul' := by
        intro c x
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [encode]
        · refine Fin.addCases (m := n) (n := p*2) (fun l => ?_) (fun r => ?_) j
          · simp [encode]
          · simp only [encode,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Fin.snoc_castSucc,Fin.append_right, RingHom.id_apply]
            exact congrFun ((packing p).map_smul c x.1.2) r }

def lastSystem {k : ℕ} (g : Vec (k+1) → Vec (k+1)) (u : ℝ) (x : Vec (k+1)) :=
  g x + u • Pi.single (Fin.last k) (1:ℝ)

theorem encode_input (u : ℝ) :
    encode (n := n) (p := p) ((0,0),u) = u • Pi.single (Fin.last (n+p*2)) (1:ℝ) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [encode]
  · simp only [encode,Fin.snoc_castSucc,Pi.smul_apply,Pi.single_apply,
      Fin.castSucc_ne_last,ite_false,smul_zero]
    refine Fin.addCases (m := n) (n := p*2) (fun l => ?_) (fun r => ?_) j <;> simp [pack]
end GC
