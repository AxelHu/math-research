import JointCap.GridCeiling

/-! The entropy range in the concave interval, with support counting
at zero. The tangent is taken at the uniform mass on occupied labels. -/

noncomputable section

open Real MeasureTheory
open scoped Classical

namespace JointCap

variable {B : Type*} {m : B → ℝ} {q : ℝ}

theorem FiniteHistogram.entropy_nonneg_all (h : FiniteHistogram m) (hq : 0 ≤ q) :
    0 ≤ lawRenyi m q := by
  rcases lt_or_ge q 1 with hq' | hq'
  · have hs : 1 ≤ ∑ z ∈ occupiedLabels m, m z ^ q := by
      apply h.total.ge.trans
      apply Finset.sum_le_sum
      intro z _
      exact (rpow_one (m z)).ge.trans
        (rpow_le_rpow_of_exponent_ge' (h.nonneg z) (h.le_one z) hq hq'.le)
    rw [lawRenyi, if_neg hq'.ne]
    exact div_nonneg (log_nonneg hs) (sub_nonneg.mpr hq'.le)
  · exact h.entropy_nonneg hq'

theorem FiniteHistogram.entropy_le_log_card_all (h : FiniteHistogram m) (hq : 0 ≤ q) :
    lawRenyi m q ≤ log (occupiedLabels m).card := by
  rcases lt_or_ge q 1 with hq' | hq'
  · let N : ℝ := (occupiedLabels m).card
    let u := 1 / N
    have hN : 0 < N := h.card_pos
    have hu : 0 < u := div_pos zero_lt_one hN
    have hs : ∑ _ ∈ occupiedLabels m, u = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_div_cancel₀ _ hN.ne'
    let E := exp ((q - 1) * log u)
    have ht (z : B) (hz : z ∈ occupiedLabels m) :
        m z * ((q - 1) * E) + (q - 1)^2 * E * (m z - u) ≤ (q - 1) * m z ^ q := by
      have hp := (h.mem z).mp hz
      have he := grid_power_tangent hp zero_lt_one hu hq
      rw [mul_one, div_one, grid_mass_power hp q] at he
      exact he
    have he := Finset.sum_le_sum ht
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, hs, h.total, one_mul, sub_self, mul_zero,
      add_zero, ← Finset.mul_sum] at he
    have hp := (mul_le_mul_left_of_neg (sub_neg.mpr hq')).mp he
    have hl := log_le_log (h.power_pos q) hp
    rw [show E = exp ((q - 1) * log (1 / N)) from rfl, log_exp,
      log_div one_ne_zero hN.ne', log_one] at hl
    rw [lawRenyi, if_neg hq'.ne, div_le_iff₀ (sub_pos.mpr hq')]
    change _ ≤ log N * (1 - q)
    linarith only [hl]
  · exact h.entropy_le_log_card hq'

variable {V Y : Type*} [NormedAddCommGroup V] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure V} [IsProbabilityMeasure μ] {F : V → Y} {X : Set V}

theorem imageGridEntropy_nonneg_all (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X)
    (hF : ContinuousOn F X) (hq : 0 ≤ q) (n : ℝ) :
    0 ≤ imageGridEntropy μ F q n :=
  (image_histogram hX hμ hF n).entropy_nonneg_all hq

theorem gridLower_nonneg_all (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X)
    (hF : ContinuousOn F X) (hq : 0 ≤ q) :
    0 ≤ gridLowerDimension μ F q := by
  rw [← EReal.coe_zero]
  apply liminf_of_linear_bound (f := imageGridEntropy μ F q) 0
  intro n _
  rw [zero_mul, sub_zero]
  exact imageGridEntropy_nonneg_all hX hμ hF hq n

theorem gridUpper_le_finrank_all [NormedSpace ℝ V] (hX : IsCompact X)
    (hμ : ∀ᵐ x ∂μ, x ∈ X) (P : V →L[ℝ] Y) (hq : 0 ≤ q) :
    gridUpperDimension μ P q ≤ ((Module.finrank ℝ Y : ℝ) : EReal) := by
  obtain ⟨C, hb⟩ := imageGrid_log_card_bound hX hμ P.continuous.continuousOn
  apply limsup_of_linear_ceiling (f := projectedGridEntropy μ P q) C
  intro n hn
  exact ((image_histogram hX hμ P.continuous.continuousOn n).entropy_le_log_card_all hq).trans
    (hb n hn)

end JointCap
