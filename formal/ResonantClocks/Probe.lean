import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
A finite affine-probe estimate followed by a suffix contraction.
Work in coordinates of a spanning simplex whose first vertex is zero.
This permits differing terminal rotations: an affine, rather than
translation-only, coefficient test is what makes a swap detectable.
-/

namespace ResonantClocks
open scoped Classical

variable {ι E F G : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem simplex_probe (x : ι → E) (z : F) (L : E →L[ℝ] F)
    (r : ℝ) (h : (1 + 2 * Fintype.card ι : ℝ) * r < ‖z‖ + ∑ i, ‖L (x i)‖) :
    ∃ y : E, (y = 0 ∨ ∃ i, y = x i) ∧ r < ‖z + L y‖ := by
  by_contra! hn
  have hz : ‖z‖ ≤ r := by simpa using hn 0 (Or.inl rfl)
  have hu : ∑ i, ‖L (x i)‖ ≤ ∑ _i : ι, 2 * r := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := hn (x i) (Or.inr ⟨i,rfl⟩)
    have htri := norm_sub_le (z + L (x i)) z
    rw [add_sub_cancel_left] at htri
    linarith
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hu
  linarith

theorem robust_probe (z : F) (L : E →L[ℝ] F) (y y' : E) (r : ℝ)
    (hh : 2 * r < ‖z + L y‖) (he : ‖L‖ * ‖y - y'‖ ≤ r) : r < ‖z + L y'‖ := by
  have hd := (L.le_opNorm (y-y')).trans he
  rw [map_sub] at hd
  have h := norm_le_norm_sub_add (z+L y) (z+L y')
  rw [add_sub_add_left_eq_sub] at h
  linarith

/-- An affine difference composed with a common suffix. The translated
part is tested at its center and the linear part becomes small uniformly. -/
theorem terminal_test (z : F) (L : E →L[ℝ] F) (y : E) (A : G →L[ℝ] E)
    (u : G) (r η : ℝ)
    (hc : r < ‖z + L y‖)
    (h : ‖L‖ * ‖A‖ * ‖u‖ ≤ η) :
    ‖(z + L (y + A u)) - (z + L y)‖ ≤ η ∧ r - η < ‖z + L (y + A u)‖ := by
  have hsmall : ‖(z + L (y + A u)) - (z + L y)‖ ≤ η := by
    rw [map_add, add_sub_add_left_eq_sub, add_sub_cancel_left]
    refine (L.le_opNorm _).trans ?_
    have hc' := mul_le_mul_of_nonneg_left (A.le_opNorm u) (norm_nonneg L)
    rw [← mul_assoc] at hc'
    exact hc'.trans h
  refine ⟨hsmall, ?_⟩
  have ht := norm_le_norm_sub_add (z + L y) (z + L (y+A u))
  rw [norm_sub_rev] at ht
  linarith

theorem composed_difference (z z' : F) (L L' : E →L[ℝ] F)
    (y : E) (A : G →L[ℝ] E) (u : G) :
    (z + L (y+A u)) - (z' + L' (y+A u)) =
    (z-z'+(L-L') y) + ((L-L').comp A) u := by
  simp only [map_add, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply]
  abel

end ResonantClocks
