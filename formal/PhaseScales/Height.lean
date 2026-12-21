import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Integral heights for the quadratic order of discriminant eight

A weighted coefficient norm avoids any choice of real embedding.
The Leibniz expansion bounds the height of each minor by the product
of the column sums, without a factorial loss or an extra power of the size.
-/

namespace PhaseScales

open Matrix Finset

abbrev OrderTwo := Zsqrtd 2

/-- Weighted coefficient height. -/
def weight (x : OrderTwo) : ℕ := x.re.natAbs + 2 * x.im.natAbs

@[simp] theorem weight_zero : weight 0 = 0 := rfl
@[simp] theorem weight_one : weight 1 = 1 := rfl

@[simp] theorem weight_intCast (n : ℤ) : weight ↑n = n.natAbs := by
  simp [weight]

@[simp] theorem weight_neg (x : OrderTwo) : weight (-x) = weight x := by
  simp [weight]

theorem weight_add (x y : OrderTwo) : weight (x + y) ≤ weight x + weight y := by
  simp only [weight, Zsqrtd.re_add, Zsqrtd.im_add]
  have := Int.natAbs_add_le x.re y.re
  have := Int.natAbs_add_le x.im y.im
  omega

theorem weight_mul (x y : OrderTwo) : weight (x * y) ≤ weight x * weight y := by
  simp only [weight, Zsqrtd.re_mul, Zsqrtd.im_mul]
  apply le_trans (Nat.add_le_add (Int.natAbs_add_le _ _)
    (Nat.mul_le_mul_left _ (Int.natAbs_add_le _ _)))
  simp only [Int.natAbs_mul]
  norm_num
  nlinarith [Nat.zero_le (x.im.natAbs * y.im.natAbs)]

theorem norm_le_sq_weight (x : OrderTwo) : x.norm.natAbs ≤ weight x ^ 2 := by
  rw [Zsqrtd.norm_def]
  apply le_trans (Int.natAbs_sub_le _ _)
  simp only [weight, Int.natAbs_mul]
  norm_num
  nlinarith [Nat.zero_le (x.im.natAbs * x.im.natAbs), Nat.zero_le (x.re.natAbs * x.im.natAbs)]

variable {I J : Type*}

theorem weight_sum (s : Finset I) (f : I → OrderTwo) :
    weight (∑ i ∈ s, f i) ≤ ∑ i ∈ s, weight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (weight_add _ _).trans (Nat.add_le_add_left ih _)

theorem weight_prod (s : Finset I) (f : I → OrderTwo) :
    weight (∏ i ∈ s, f i) ≤ ∏ i ∈ s, weight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (weight_mul _ _).trans (Nat.mul_le_mul_left _ ih)

private theorem weight_sign (u : ℤˣ) (x : OrderTwo) : weight (u • x) = weight x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Units.smul_def]

variable [Fintype I]

theorem sum_nat_embedding [Fintype J] (f : I → J) (hf : Function.Injective f) (g : J → ℕ) :
    ∑ i, g (f i) ≤ ∑ j, g j := by
  classical
  rw [← sum_image hf.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

/-- The constant in the exponent depends on the column bounds alone. -/
theorem weight_det [DecidableEq I] (A : Matrix I I OrderTwo) :
    weight A.det ≤ ∏ j, ∑ i, weight (A i j) := by
  rw [Matrix.det_apply, Fintype.prod_sum (fun j i => weight (A i j))]
  apply le_trans (weight_sum _ _)
  let f : Equiv.Perm I → I → I := fun σ => σ
  have hf : Function.Injective f := fun _ _ h => Equiv.ext (congrFun h)
  apply le_trans _ (sum_nat_embedding f hf (fun g => ∏ i, weight (A (g i) i)))
  apply sum_le_sum
  intro σ _
  rw [weight_sign]
  exact weight_prod _ _

/-- The height bound depends on the size of the minor. -/
theorem weight_minor_card [Fintype J] [DecidableEq J] (A : Matrix I I OrderTwo)
    {C : ℕ} (h : ∀ j, ∑ i, weight (A i j) ≤ C)
    (f g : J → I) (hf : Function.Injective f) :
    weight (A.submatrix f g).det ≤ C ^ Fintype.card J := by
  apply le_trans (weight_det _)
  rw [← Finset.card_univ, ← Finset.prod_const]
  apply Finset.prod_le_prod'
  intro j _
  exact (sum_nat_embedding f hf (fun i => weight (A i (g j)))).trans (h _)

/-- Uniform control of all minors, including the empty minor. -/
theorem weight_minor [Fintype J] [DecidableEq J] (A : Matrix I I OrderTwo)
    {C : ℕ} (hC : 0 < C) (h : ∀ j, ∑ i, weight (A i j) ≤ C)
    (f g : J → I) (hf : Function.Injective f) :
    weight (A.submatrix f g).det ≤ C ^ Fintype.card I :=
  (weight_minor_card A h f g hf).trans
    (Nat.pow_le_pow_right hC (Fintype.card_le_of_injective _ hf))

end PhaseScales
