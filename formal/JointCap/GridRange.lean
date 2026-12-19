import JointCap.GridLower

/-! Probability and cardinality bounds for the occupied cells. -/

noncomputable section

open Real MeasureTheory
open scoped Classical

namespace JointCap

variable {B : Type*} {m : B → ℝ} {q : ℝ}

theorem FiniteHistogram.card_pos (h : FiniteHistogram m) :
    0 < ((occupiedLabels m).card : ℝ) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr
    (Finset.nonempty_of_sum_ne_zero (h.total.trans_ne one_ne_zero)))

theorem FiniteHistogram.le_one (h : FiniteHistogram m) (z : B) : m z ≤ 1 := by
  by_cases hz : 0 < m z
  · exact (Finset.single_le_sum (f := m) (fun i _ => h.nonneg i)
      ((h.mem z).mpr hz)).trans_eq h.total
  · exact (not_lt.mp hz).trans zero_le_one

theorem FiniteHistogram.entropy_nonneg (h : FiniteHistogram m) (hq : 1 ≤ q) :
    0 ≤ lawRenyi m q := by
  rcases hq.eq_or_lt with rfl | hq'
  · rw [lawRenyi, if_pos rfl]
    exact neg_nonneg.mpr (Finset.sum_nonpos fun z _ =>
      mul_nonpos_of_nonneg_of_nonpos (h.nonneg z) (log_nonpos (h.nonneg z) (h.le_one z)))
  · have hs : ∑ z ∈ occupiedLabels m, m z ^ q ≤ 1 :=
      (Finset.sum_le_sum fun z _ =>
        rpow_le_self_of_le_one (h.nonneg z) (h.le_one z) hq).trans_eq h.total
    rw [lawRenyi, if_neg hq'.ne']
    exact div_nonneg_of_nonpos (log_nonpos (h.power_pos q).le hs) (sub_nonpos.mpr hq)

theorem FiniteHistogram.shannon_le_log_card (h : FiniteHistogram m) :
    lawRenyi m 1 ≤ log (occupiedLabels m).card := by
  let N : ℝ := (occupiedLabels m).card
  have hN : 0 < N := h.card_pos
  have ht (z : B) (hz : z ∈ occupiedLabels m) :
      -(m z * log (m z)) - m z * log N ≤ 1 / N - m z := by
    have hm := (h.mem z).mp hz
    have he := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (div_pos (div_pos zero_lt_one hN) hm)) hm.le
    rw [log_div (div_pos zero_lt_one hN).ne' hm.ne', log_div one_ne_zero hN.ne',
      log_one, mul_sub (m z) (_ / _) 1, mul_div_cancel₀ _ hm.ne'] at he
    linarith only [he]
  have he := Finset.sum_le_sum ht
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, h.total, one_mul,
    Finset.sum_sub_distrib, h.total, Finset.sum_const, nsmul_eq_mul] at he
  change -_ - log N ≤ N * (1 / N) - 1 at he
  rw [mul_div_cancel₀ _ hN.ne', sub_self] at he
  rw [lawRenyi, if_pos rfl]
  exact sub_nonpos.mp he

theorem FiniteHistogram.entropy_le_log_card (h : FiniteHistogram m) (hq : 1 ≤ q) :
    lawRenyi m q ≤ log (occupiedLabels m).card := by
  rcases hq.eq_or_lt with rfl | hq'
  · exact h.shannon_le_log_card
  · exact (h.le_shannon hq').trans h.shannon_le_log_card

variable {V Y : Type*} [NormedAddCommGroup V] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure V} [IsProbabilityMeasure μ] {F : V → Y} {X : Set V}

theorem imageGridEntropy_nonneg (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X)
    (hF : ContinuousOn F X) (hq : 1 ≤ q) (n : ℝ) :
    0 ≤ imageGridEntropy μ F q n :=
  (image_histogram hX hμ hF n).entropy_nonneg hq

theorem gridLower_nonneg (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X)
    (hF : ContinuousOn F X) (hq : 1 ≤ q) :
    0 ≤ gridLowerDimension μ F q := by
  rw [← EReal.coe_zero]
  apply liminf_of_linear_bound (f := imageGridEntropy μ F q) 0
  intro n _
  rw [zero_mul, sub_zero]
  exact imageGridEntropy_nonneg hX hμ hF hq n

end JointCap
