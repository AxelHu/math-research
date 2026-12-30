module

public import PricePlane.Control

/-!
# Exterior layers and the two summands of interpolation

The central layer has degree k+1. The two routes go through degrees
k+2 and k, respectively. Restricting the full-space identities to
these exact intermediate dimensions gives the operator splitting.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane

open Matrix

abbrev Layer (I : Type*) (k : ℕ) := {s : Finset I // s.card = k}
abbrev Wedge (I : Type*) (k : ℕ) := EuclideanSpace ℂ (Layer I k)

theorem layer_card (I : Type*) [Fintype I] (k : ℕ) :
    Fintype.card (Layer I k) = (Fintype.card I).choose k := Fintype.card_finset_len _

variable {I : Type*} [LinearOrder I] [Fintype I]

def up (k : ℕ) (i : I) : Matrix (Layer I (k+1)) (Layer I k) ℂ :=
  (create i).submatrix Subtype.val Subtype.val

def down (k : ℕ) (i : I) : Matrix (Layer I k) (Layer I (k+1)) ℂ := (up k i)ᴴ

omit [LinearOrder I] in
private theorem through (A B : Fock I) (t s : Finset I) (r : ℕ)
    (zero : ∀ u : Finset I, u.card ≠ r → B u s = 0) :
    ∑ u : Layer I r, A t u.val * B u.val s = (A * B) t s := by
  rw [Matrix.mul_apply,← Fintype.sum_subtype_add_sum_subtype
    (fun u : Finset I => u.card = r)]
  have hz : ∑ u : {u : Finset I // ¬ u.card = r}, A t u.val * B u.val s = 0 :=
    Fintype.sum_eq_zero _ fun u => by rw [zero u.val u.property, mul_zero]
  rw [hz,add_zero]

theorem down_up (k : ℕ) (h i : I) (t s : Layer I k) :
    (down k h * up k i) t s = (remove h * create i) t.val s.val := by
  rw [Matrix.mul_apply,down,up,up,conjTranspose_submatrix,create_adj]
  refine through (remove h) (create i) t.val s.val (k+1) ?_
  intro u hu
  by_cases hi : i ∈ s.val
  · simp [create,hi]
  have hne : u ≠ insert i s.val := by
    rintro rfl
    exact hu (by rw [Finset.card_insert_of_notMem hi,s.property])
  simp [create,hne]

theorem up_down (k : ℕ) (h i : I) (t s : Layer I (k+1)) :
    (up k i * down k h) t s = (create i * remove h) t.val s.val := by
  rw [Matrix.mul_apply,down,up,up,conjTranspose_submatrix,create_adj]
  refine through (create i) (remove h) t.val s.val k ?_
  intro u hu
  by_cases hh : h ∈ s.val
  · have hne : u ≠ s.val.erase h := by
      rintro rfl
      exact hu (by rw [Finset.card_erase_of_mem hh,s.property,Nat.add_sub_cancel])
    simp [remove,hne]
  · simp [remove,hh]

/-- The two routes add to the identity on the old letter and the EPR
indices simultaneously. -/
theorem layer_split (k : ℕ) (h i : I) :
    down (k+1) h * up (k+1) i + up k i * down k h = if h = i then 1 else 0 := by
  ext t s
  rw [Matrix.add_apply,down_up,up_down,← Matrix.add_apply,remove_create]
  split <;> simp [Matrix.one_apply,Subtype.val_inj]

def raiseOp (k : ℕ) (i : I) : Wedge I k →ₗ[ℂ] Wedge I (k+1) :=
  Matrix.toEuclideanLin (up k i)

def lowerOp (k : ℕ) (i : I) : Wedge I (k+1) →ₗ[ℂ] Wedge I k :=
  Matrix.toEuclideanLin (down k i)

theorem lower_adjoint (k : ℕ) (i : I) :
    lowerOp k i = LinearMap.adjoint (raiseOp k i) :=
  Matrix.toEuclideanLin_conjTranspose_eq_adjoint _

theorem split_apply (k : ℕ) (h i : I) (v : Wedge I (k+1)) :
    lowerOp (k+1) h (raiseOp (k+1) i v) + raiseOp k i (lowerOp k h v) =
      if h = i then v else 0 := by
  have h₁ := DFunLike.congr_fun (Matrix.toLpLin_mul 2 2 2 (down (k+1) h) (up (k+1) i)) v
  have h₂ := DFunLike.congr_fun (Matrix.toLpLin_mul 2 2 2 (up k i) (down k h)) v
  refine (congrArg₂ (· + ·) h₁.symm h₂.symm).trans ?_
  rw [← LinearMap.add_apply,← map_add,layer_split]
  split
  · rw [Matrix.toLpLin_one,LinearMap.id_apply]
  · rw [map_zero,LinearMap.zero_apply]

theorem energy_split (k : ℕ) (i : I) (v : Wedge I (k+1)) :
    ‖raiseOp (k+1) i v‖ ^ 2 + ‖lowerOp k i v‖ ^ 2 = ‖v‖ ^ 2 := by
  have he := split_apply k i i v
  rw [ite_eq_left rfl] at he
  have hi := congrArg (fun w => inner ℂ v w) he
  rw [inner_add_right, lower_adjoint, LinearMap.adjoint_inner_right,
    ← LinearMap.adjoint_adjoint (raiseOp k i), LinearMap.adjoint_inner_right,
    ← lower_adjoint] at hi
  simp only [inner_self_eq_norm_sq_to_K] at hi
  apply Complex.ofReal_injective
  push_cast
  exact hi

theorem lower_bound (k : ℕ) (i : I) (v : Wedge I (k+1)) :
    ‖lowerOp k i v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [← energy_split k i v]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem raise_bound (k : ℕ) (i : I) (v : Wedge I k) :
    ‖raiseOp k i v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  let u := raiseOp k i v
  have h := norm_inner_le_norm (𝕜 := ℂ) (lowerOp k i u) v
  rw [lower_adjoint,LinearMap.adjoint_inner_left,
    show raiseOp k i v = u from rfl,inner_self_eq_norm_sq_to_K,norm_pow,
    RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),← lower_adjoint] at h
  have hle := (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
    (lower_bound k i u)
  have hmul := h.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg v))
  rcases (norm_nonneg u).eq_or_lt with hu|hu
  · rw [show raiseOp k i v = u from rfl,← hu]
    exact pow_le_pow_left₀ le_rfl (norm_nonneg _) _
  · rw [sq] at hmul
    exact pow_le_pow_left₀ (norm_nonneg _) (le_of_mul_le_mul_left hmul hu) _

end PhasePrices.Plane
