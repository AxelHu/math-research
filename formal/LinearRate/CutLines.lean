import LinearRate.Complement
import LinearRate.Lines

/-! The two global affine bounds arise by summing across all cuts,
including the two cuts with an impossible endpoint on one side. -/

noncomputable section

namespace LinearRate

open AnalyticSpectrum.Uncross MeasureTheory Finset

variable {X : Type*} [Lattice X] (D : Dimension X)

variable [OrderTop X] [MeasurableSpace X] (op : Operations X) (μ : ProbabilityMeasure X)

def meanCut : ℝ := 2 * potential D μ / (D.dim ⊤ : ℝ)

theorem mean_nonneg : 0 ≤ meanCut D μ :=
  div_nonneg (mul_nonneg (by norm_num) (potential_nonneg D μ)) (Nat.cast_nonneg _)

theorem mean_mul (h : 0 < D.dim ⊤) :
    (D.dim ⊤ : ℝ) * meanCut D μ = 2 * potential D μ :=
  mul_div_cancel₀ _ (Nat.cast_pos.mpr h).ne'

include op in
theorem mean_le (hd : Measurable D.dim) (h : 0 < D.dim ⊤) : meanCut D μ ≤ 1 :=
  (div_le_one (Nat.cast_pos.mpr h : (0:ℝ) < D.dim ⊤)).mpr (twice_potential_le D op μ hd)

theorem side_premium (r : X → ℕ) (E : ℕ → Set (X × X))
    (hr : Measurable r) {N : ℕ} (hN : ∀ x, r x < N)
    (he : ∀ i, MeasurableSet (E i)) (hi : ∀ i z, z ∈ E i → i ∈ indices D)
    (he' : ∀ i z, z ∈ E i → i ≤ r z.1 ∧ i ≤ r z.2) :
    (∑ i ∈ range (D.dim ⊤ + 2), premium ((pairLaw μ).real (E i))) ≤
      sideCost D μ r E := by
  have h0 : premium 0 = 0 := by simp [premium, peak, clipped, endpointFloor]
  rw [← full_sum D μ E hi (fun _ x => premium x) (fun _ => h0)]
  exact sum_le_sum fun i _ => premium_bound
    (optimize_event μ r i _ hr hN (he i) (he' i))
    (complementary_cost μ r i _ hr hN (he i) (he' i))

theorem combined_bound (hd : Measurable D.dim) :
    (∑ i ∈ cuts D, both (leftMass D μ i) (rightMass D μ i)) ≤
      2 * (potential D μ - potential D (op.uncross μ)) := by
  have hl := side_premium D μ _ _ hd (dim_lt_top_succ D)
    (reaches_measurable D op hd) (reaches_inside D) (reaches_inputs D)
  have hr := side_premium D μ _ _ (reverseRank_measurable D hd) (reverseRank_lt D)
    (ends_measurable D op hd) (ends_inside D) (ends_inputs D)
  rw [reflect_sum D (fun i => premium ((pairLaw μ).real (ends D i)))] at hr
  have he (i : ℕ) : both (leftMass D μ i) (rightMass D μ i) =
      premium (leftMass D μ i) + premium (rightMass D μ i) - flux D μ i ^ 2 / 2 := rfl
  rw [restrict_cuts D μ both (by simp [both, premium, peak, clipped, endpointFloor])]
  simp_rw [he]
  rw [sum_sub_distrib, sum_add_distrib, ← sum_div]
  have hh := add_le_add hl hr
  rw [sideCost_eq D op μ hd] at hh
  have hk := charge_energy D op μ hd
  unfold energy at hk
  unfold leftMass rightMass
  linarith only [hh, hk, two_replacements D op μ hd]

theorem affine_cut (hd : Measurable D.dim) (h : 0 < D.dim ⊤)
    (m b : ℝ) (hl : ∀ i, m * cutMass D μ i - b ≤ both (leftMass D μ i) (rightMass D μ i)) :
    (D.dim ⊤ : ℝ) * (m * meanCut D μ - b) ≤
      2 * (potential D μ - potential D (op.uncross μ)) := by
  have hh := (sum_le_sum (s := cuts D) (fun i _ => hl i)).trans (combined_bound D op μ hd)
  rw [sum_sub_distrib, ← mul_sum, sum_cuts D op μ hd, sum_const, card_cuts, nsmul_eq_mul] at hh
  rw [mul_sub, mul_left_comm (D.dim ⊤ : ℝ) m, mean_mul D μ h]
  exact hh

theorem affine_bounds (hd : Measurable D.dim) (h : 0 < D.dim ⊤) :
    (D.dim ⊤ : ℝ) * max (lineOne (meanCut D μ)) (lineTwo (meanCut D μ)) ≤
      2 * (potential D μ - potential D (op.uncross μ)) := by
  have hb (i : ℕ) := both_lines (left_nonneg D μ i) (right_nonneg D μ i) (cut_le D op μ hd i)
  have hl (i : ℕ) : 1/2 * cutMass D μ i - 1/24 ≤ both (leftMass D μ i) (rightMass D μ i) := by
    rw [one_div, inv_mul_eq_div]
    exact (max_le_iff.mp (hb i)).1
  have hr (i : ℕ) : 5/8 * cutMass D μ i - 53/384 ≤ both (leftMass D μ i) (rightMass D μ i) := by
    have hh := (max_le_iff.mp (hb i)).2
    unfold lineTwo at hh
    unfold cutMass
    linarith only [hh]
  rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _)]
  apply max_le
  · have hh := affine_cut D op μ hd h _ _ hl
    unfold lineOne
    linarith only [hh]
  have hh := affine_cut D op μ hd h _ _ hr
  unfold lineTwo
  linarith only [hh]

end LinearRate
