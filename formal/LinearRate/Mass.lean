import LinearRate.Matching

/-! Summing the endpoint estimates gives a sharp supporting line for the
first replacement and an error estimate for the second. -/

noncomputable section

namespace LinearRate

open AnalyticSpectrum.Uncross MeasureTheory Finset

variable {X : Type*} [Lattice X] (D : Dimension X)

variable [OrderTop X] [MeasurableSpace X] (op : Operations X)
  (μ ν : ProbabilityMeasure X)

def totalCharge : ℝ :=
  ∫ z, ∑ i ∈ indices D, charge D ν i z ∂pairLaw μ

def sideCost (r : X → ℕ) (E : ℕ → Set (X × X)) : ℝ :=
  ∑ i ∈ indices D, cost μ r i (E i)

def sideSquare (E : ℕ → Set (X × X)) : ℝ :=
  ∑ i ∈ indices D, (pairLaw μ).real (E i) ^ 2

theorem totalCharge_nonneg : 0 ≤ totalCharge D μ ν :=
  integral_nonneg fun z => sum_nonneg fun i _ => charge_nonneg D ν i z

include op in
theorem sideCost_eq (hd : Measurable D.dim) :
    sideCost D μ D.dim (reaches D) + sideCost D μ (reverseRank D) (ends D) =
      2 * totalCharge D μ μ := by
  have hl (i : ℕ) := eventCost_test μ _ i _ hd (reaches_measurable D op hd i) (pairLaw μ)
  have hr (i : ℕ) := eventCost_test μ _ i _ (reverseRank_measurable D hd)
    (ends_measurable D op hd i) (pairLaw μ)
  unfold sideCost cost totalCharge
  rw [← integral_finset_sum _ (fun i _ => hl i), ← integral_finset_sum _ (fun i _ => hr i),
    ← integral_add (integrable_finset_sum _ (fun i _ => hl i))
      (integrable_finset_sum _ (fun i _ => hr i)), ← integral_const_mul]
  simp_rw [point_costs D μ hd]

include op in
theorem side_tangent (hd : Measurable D.dim) (r : X → ℕ) (E : ℕ → Set (X × X))
    (hr : Measurable r) {N : ℕ} (hN : ∀ x, r x < N)
    (he : ∀ i, MeasurableSet (E i))
    (he' : ∀ i z, z ∈ E i → i ≤ r z.1 ∧ i ≤ r z.2)
    (hc : ∀ z, ∑ i ∈ indices D, bit (E i) z = deficit D z.1 z.2)
    {t : ℝ} (ht : 0 ≤ t) :
    t * potential D μ - ((D.dim ⊤ - 1 : ℕ) : ℝ) * (t^3 / 6) ≤ sideCost D μ r E := by
  have hi (i : ℕ) : Integrable (bit (E i)) (pairLaw μ) :=
    (integrable_const _).indicator (he i)
  have hv : (∑ i ∈ indices D, (pairLaw μ).real (E i)) = potential D μ := by
    have hh (i : ℕ) : (∫ z, bit (E i) z ∂pairLaw μ) = (pairLaw μ).real (E i) :=
      bit_mass (he i) _
    simp_rw [← hh]
    rw [← integral_finset_sum _ (fun i _ => hi i), potential_eq D op μ hd]
    simp_rw [hc]
    rfl
  rw [← hv, ← card_indices D, ← nsmul_eq_mul, ← sum_const, mul_sum, ← sum_sub_distrib]
  exact sum_le_sum fun i _ => cost_tangent μ r i _ hr hN (he i) (he' i) ht

include op in
theorem totalCharge_tangent (hd : Measurable D.dim) {t : ℝ} (ht : 0 ≤ t) :
    t * potential D μ - ((D.dim ⊤ - 1 : ℕ) : ℝ) * (t^3 / 6) ≤ totalCharge D μ μ := by
  have hl := side_tangent D op μ hd _ _ hd (dim_lt_top_succ D)
    (reaches_measurable D op hd) (reaches_inputs D) (count_reaches D) ht
  have hr := side_tangent D op μ hd _ _ (reverseRank_measurable D hd) (reverseRank_lt D)
    (ends_measurable D op hd) (ends_inputs D) (count_ends D) ht
  linarith only [hl, hr, sideCost_eq D op μ hd]

theorem side_square_le (r : X → ℕ) (E : ℕ → Set (X × X))
    (hr : Measurable r) {N : ℕ} (hN : ∀ x, r x < N)
    (he : ∀ i, MeasurableSet (E i))
    (he' : ∀ i z, z ∈ E i → i ≤ r z.1 ∧ i ≤ r z.2)
    (hs : ∀ i, E i ⊆ crossings X) :
    4 * sideSquare D μ E ≤
      3 * Real.sqrt (2 * (pairLaw μ).real (crossings X)) * sideCost D μ r E := by
  unfold sideSquare sideCost
  rw [mul_sum, mul_sum]
  exact sum_le_sum fun i _ => cost_square μ r i _ hr hN (he i) (he' i) (measureReal_mono (hs i))

include op in
theorem squares_le (hd : Measurable D.dim) :
    4 * (sideSquare D μ (reaches D) + sideSquare D μ (ends D)) ≤
      6 * Real.sqrt (2 * (pairLaw μ).real (crossings X)) * totalCharge D μ μ := by
  have hl := side_square_le D μ _ _ hd (dim_lt_top_succ D)
    (reaches_measurable D op hd) (reaches_inputs D) (reaches_subset D)
  have hr := side_square_le D μ _ _ (reverseRank_measurable D hd) (reverseRank_lt D)
    (ends_measurable D op hd) (ends_inputs D) (ends_subset D)
  rw [mul_add]
  refine (add_le_add hl hr).trans_eq ?_
  rw [← mul_add, sideCost_eq D op μ hd]
  ring

end LinearRate
