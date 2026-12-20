import VariationTests.Geometric

/-! Digit removal on a finite word. Every increment is computed by
averaging the next digit with the suffix held fixed. -/

noncomputable section
namespace VariationTests
open Finset Real
open scoped InnerProductSpace

variable {D E : Type*} [Fintype D] [Nonempty D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def centered (f : D → E) (a : D) := f a - blend (uniform D) f

theorem centered_sum (f : D → E) : (∑ a, centered f a) = 0 := by
  have hn : (Fintype.card D : ℝ) ≠ 0 := by positivity
  simp only [centered, sum_sub_distrib, sum_const, card_univ, blend, uniform,
    ← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn,
    one_smul, sub_self]

theorem avg_inner {K : ℝ} (f : D → E) (y : E)
    (h : ∀ a, |⟪f a, y⟫_ℝ| ≤ K) : |⟪blend (uniform D) f, y⟫_ℝ| ≤ K := by
  rw [blend, sum_inner]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ a : D, uniform D a * K := by
      refine sum_le_sum fun a _ => ?_
      rw [real_inner_smul_left, abs_mul, abs_of_pos (uniform_pos a)]
      exact mul_le_mul_of_nonneg_left (h a) (uniform_pos a).le
    _ = K := by rw [← sum_mul, uniform_sum, one_mul]

theorem centered_left {K : ℝ} (f : D → E) (y : E) (h : ∀ a, |⟪f a, y⟫_ℝ| ≤ K)
    (d : D) : |⟪centered f d, y⟫_ℝ| ≤ K + K := by
  rw [centered, inner_sub_left]
  exact (abs_sub _ _).trans (add_le_add (h d) (avg_inner f y h))

theorem centered_gram {K : ℝ} (f g : D → E) (d e : D)
    (h : ∀ a b, |⟪f a, g b⟫_ℝ| ≤ K) :
    |⟪centered f d, centered g e⟫_ℝ| ≤ 4 * K := by
  rw [real_inner_comm, show 4 * K = K + K + (K + K) by ring]
  refine centered_left g _ (fun b => ?_) e
  rw [real_inner_comm]
  exact centered_left f _ (fun a => h a b) d

end VariationTests
