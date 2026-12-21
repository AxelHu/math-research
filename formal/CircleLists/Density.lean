import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Common weights for the two families of witnesses in the frequency list. -/

noncomputable section
open Finset
namespace CircleLists

variable {I X : Type*} [Fintype I]

/-- A positive weight agreed on by all witnesses on one side. -/
def density (f : I → X → ℂ) (x : X) : ℝ :=
  1 + (∑ i, ‖f i x‖ ^ 2) / Fintype.card I

theorem one_le_density (f : I → X → ℂ) (x : X) : 1 ≤ density f x := by
  have hs : 0 ≤ ∑ i, ‖f i x‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  exact le_add_of_nonneg_right (div_nonneg hs (Nat.cast_nonneg _))

theorem density_pos (f : I → X → ℂ) (x : X) : 0 < density f x :=
  lt_of_lt_of_le zero_lt_one (one_le_density f x)

/-- The weighted common test has at most twice the original mass budget. -/
theorem density_mass [Fintype X] [Nonempty I] (f : I → X → ℂ) (w : X → ℝ)
    (hw : ∑ x, w x ≤ 1)
    (hf : ∀ i, ∑ x, w x * ‖f i x‖ ^ 2 ≤ 1) :
    ∑ x, w x * density f x ≤ 2 := by
  have hi : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hu : ∑ i, ∑ x, w x * ‖f i x‖ ^ 2 ≤ (Fintype.card I : ℝ) :=
    calc
      _ ≤ ∑ _i : I, (1 : ℝ) := sum_le_sum fun i _ => hf i
      _ = _ := by simp
  simp_rw [density, mul_add, mul_one, ← mul_div_assoc, mul_sum]
  rw [sum_add_distrib, ← sum_div, sum_comm (s := univ) (t := univ)
    (f := fun x i => w x * ‖f i x‖ ^ 2)]
  have h := (div_le_one hi).mpr hu
  linarith only [hw, h]

/-- At each point, the normalized Gram square is bounded by the square
of the number of witnesses, regardless of how concentrated they are. -/
theorem normalized_sum [Nonempty I] (f : I → X → ℂ) (x : X) :
    ∑ i, ∑ j, (‖f i x‖ ^ 2 * ‖f j x‖ ^ 2) / (density f x) ^ 2 ≤
        (Fintype.card I : ℝ) ^ 2 := by
  have hi : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hp := density_pos f x
  have hs : 0 ≤ ∑ i, ‖f i x‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hu : ∑ i, ‖f i x‖ ^ 2 ≤ (Fintype.card I : ℝ) * density f x := by
    rw [density, mul_add, mul_one, mul_div_cancel₀ _ hi.ne']
    exact le_add_of_nonneg_left hi.le
  simp_rw [← sum_div, ← mul_sum, ← sum_mul]
  rw [div_le_iff₀ (pow_pos hp 2), ← pow_two, ← mul_pow]
  exact pow_le_pow_left₀ hs hu 2
end CircleLists
