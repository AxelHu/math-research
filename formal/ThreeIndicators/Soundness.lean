import ThreeIndicators.Rounding
import ThreeIndicators.Coefficients

/-! Soundness of the integer check for all real arguments in the first quadrant. -/

namespace ThreeIndicators
open Finset

theorem valid_sound {w s : ℕ} {p q : Formula}
    (hc : valid w s p q = true) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    q.eval u v ≤ p.eval u v := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hp,hq⟩,bp⟩,bq⟩,hs⟩ := hc
  have hf (i : ℕ) (_ : i < s*s) :
      weightBound (p.expansion.coeff s i) < top w :=
    lt_of_le_of_lt (p.coefficient_bound s i) bp
  have hg (i : ℕ) (_ : i < s*s) :
      weightBound (q.expansion.coeff s i) < top w :=
    lt_of_le_of_lt (q.coefficient_bound s i) bq
  rw [Formula.packing w hp,Formula.packing w hq,
    (packing_bounds hf hg).1,(packing_bounds hg hf).2] at hs
  have h₁ (i : ℕ) (hi : i < s*s) :
      lower (p.expansion.coeff s i) (q.expansion.coeff s i) < top w :=
    lt_of_le_of_lt (lower_bound _ _) (hf i hi)
  have h₂ (i : ℕ) (hi : i < s*s) :
      upper (q.expansion.coeff s i) (p.expansion.coeff s i) < top w :=
    lt_of_le_of_lt (upper_bound _ _) (hg i hi)
  rw [Formula.evaluation u v hq,Formula.evaluation u v hp]
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_right
  · exact rounding_sound (validSlots_sound h₁ h₂ hs (mem_range.mp hi))
  · unfold monomial
    positivity

end ThreeIndicators
