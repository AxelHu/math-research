import RareLevels.Delete

/-!
Pointwise majorization within one region. Every positive ratio has a
fixed allowance across all regions, including those where its coefficient
is zero. All columns may use the same finite index type by zero padding.
-/

noncomputable section
namespace RareLevels
open Finset

variable {p q A : ℝ} {I J : Type*} [Fintype I] [Fintype J]

def hinge (s x y : ℝ) := max (y-s*x) 0

theorem split_hinge {s x y L d : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    d * hinge s x y ≤ max (d-L) 0 * y + L * hinge s x y := by
  have h₁ : hinge s x y ≤ y := max_le (sub_le_self _ (mul_nonneg hs hx)) hy
  have h₂ : 0 ≤ hinge s x y := le_max_right _ _
  have h₃ := mul_le_mul_of_nonneg_right (le_max_left (d-L) 0) h₂
  have h₄ := mul_le_mul_of_nonneg_left h₁ (le_max_right (d-L) 0)
  linarith only [h₃,h₄]

def localValue (A : ℝ) (s d : J → I → ℝ) (x : ℝ) (y : J → ℝ) :=
  A*x + ∑ j, ∑ i, d j i * hinge (s j i) x (y j)

def allowance (p q A : ℝ) (s : J → I → ℝ) (x : ℝ) (y : J → ℝ) :=
  ∑ j, ∑ i, cap p q A (s j i) * hinge (s j i) x (y j)

theorem local_bound (p q A : ℝ) {s : J → I → ℝ} (hs : ∀ j i, 0 ≤ s j i)
    (d : J → I → ℝ) {x : ℝ} (hx : 0 ≤ x) {y : J → ℝ} (hy : ∀ j, 0 ≤ y j) :
    localValue A s d x y ≤ A*x + allowance p q A s x y +
      ∑ j, residual p q A (s j) (d j) * y j := by
  rw [localValue,allowance,add_assoc,add_comm (∑ j, ∑ i, _),← sum_add_distrib]
  apply add_le_add_right
  refine sum_le_sum fun j _ => ?_
  rw [residual,sum_mul,← sum_add_distrib]
  exact sum_le_sum fun i _ => split_hinge (hs j i) hx (hy j)

theorem residual_nonneg (p q A : ℝ) (s d : I → ℝ) :
    0 ≤ residual p q A s d := sum_nonneg fun _ _ => le_max_right _ _

theorem cap_charge (hpq : p.HolderConjugate q) {s : ℝ} (hs : 0 < s) (A t : ℝ) :
    cap p q A s * (t * s^(1-p)) = A * (q^(p-1) * t) := by
  rw [cap,Real.mul_rpow hpq.symm.pos.le hs.le,show 1-p=-(p-1) by ring,
    Real.rpow_neg hs.le]
  have h : 0 < s^(p-1) := Real.rpow_pos_of_pos hs _
  field_simp

theorem cap_zero (hpq : p.HolderConjugate q) (A : ℝ) :
    cap p q A 0 = 0 := by
  rw [cap,mul_zero,Real.zero_rpow (sub_pos.mpr hpq.lt).ne',mul_zero]

end RareLevels
