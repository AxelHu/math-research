import LatticeStationarity.ExactFinite
import LatticeStationarity.ExactInfinite

/-! Combine all contracting places. The neutral archimedean degree
is the exact exponent of the interval length in the estimate. -/

noncomputable section

namespace LatticeStationarity

open NumberField Finset

variable {K : Type*} [Field K] [NumberField K] {β z : K} {n g : ℕ} {S : Finset K}

def contraction (β : K) := infiniteFactor β * finiteFactor β

theorem contraction_pos (hb : β ≠ 0) : 0 < contraction β :=
  mul_pos (infinite_pos hb) (finite_pos hb)

theorem contraction_lt (hb : β ≠ 0) (w : InfinitePlace K) (hw : w β < 1) :
    contraction β < 1 :=
  (mul_le_of_le_one_right (infinite_pos hb).le (finite_le_one hb)).trans_lt
    (infinite_lt_one w hw)

theorem Cancellation.lower (h : Cancellation S β n g z)
    (hi : IntegralDigits S) (hb : β ≠ 0) (hz : z ≠ 0) :
    1 ≤ contraction β ^ g * (((n : ℝ)+1) ^ neutralDegree β * digitLoss S β) := by
  have h₁ := h.infinite_sharp
  have h₂ := h.finite_sharp hi hb hz
  have h₃ : 0 ≤ ∏ᶠ v : FinitePlace K, v z := finprod_nonneg fun v => v.1.nonneg _
  have h₄ : 0 ≤ ∏ v : InfinitePlace K, v z ^ v.mult :=
    prod_nonneg fun v _ => pow_nonneg (v.1.nonneg _) _
  rw [contraction, mul_pow, mul_right_comm]
  conv_lhs => rw [← NumberField.prod_abs_eq_one hz]
  exact mul_le_mul h₁ h₂ h₃ (h₄.trans h₁)

/-- No integrality assumption is needed on the original digit set. -/
theorem obstruction (S : Finset K) (hb : β ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n g : ℕ) (z : K), Cancellation S β n g z → z ≠ 0 →
      1 ≤ contraction β ^ g * (((n : ℝ)+1) ^ neutralDegree β * C) := by
  classical
  obtain ⟨d,hd,hi⟩ := clear_denominators S
  exact ⟨_,digitLoss_one _ β, fun _ _ _ h hz =>
    (h.scale d).lower hi hb (mul_ne_zero hd hz)⟩

end LatticeStationarity
