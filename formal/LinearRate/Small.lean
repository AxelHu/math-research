import LinearRate.Cuts
import LinearRate.FiniteEndpoints
import LinearRate.Effective
import LinearRate.LowSupport

/-! Aggregating the sharp finite-rank error for both endpoint lists. -/

noncomputable section

namespace LinearRate

open AnalyticSpectrum.Uncross MeasureTheory Finset

variable {X : Type*} [Lattice X] (D : Dimension X)

variable [OrderTop X]

theorem reaches_mask (i : ℕ) : reaches D i ⊆ mask D.dim (D.dim ⊤) := by
  intro z hz
  have ht := dim_lt_top_succ D (z.1 ⊔ z.2)
  have hm := D.modular z.1 z.2
  obtain ⟨ha, hb⟩ := reaches_inputs D i z hz
  have hh := hz.1
  change D.dim z.1 < D.dim ⊤
  omega

theorem ends_mask (i : ℕ) : ends D i ⊆ mask (reverseRank D) (D.dim ⊤) := by
  intro z hz
  have ht := dim_lt_top_succ D (z.1 ⊔ z.2)
  have hm := D.modular z.1 z.2
  obtain ⟨ha, hb⟩ := ends_inputs D i z hz
  have hh := hz.1
  change reverseRank D z.1 < D.dim ⊤
  unfold reverseRank at ha hb hh ⊢
  omega

variable [MeasurableSpace X] (op : Operations X) (μ : ProbabilityMeasure X)

include op in
theorem side_total (hd : Measurable D.dim) (E : ℕ → Set (X × X))
    (he : ∀ i, MeasurableSet (E i))
    (hc : ∀ z, ∑ i ∈ indices D, bit (E i) z = deficit D z.1 z.2) :
    (∑ i ∈ indices D, (pairLaw μ).real (E i)) = potential D μ := by
  have hh := side_integral D μ E he (fun _ => 1)
  simp only [mul_one, hc] at hh
  rw [← hh, potential_eq D op μ hd]
  rfl

include op in
theorem side_finite_bound (hd : Measurable D.dim) (r : X → ℕ) (E : ℕ → Set (X × X))
    (hr : Measurable r) {N : ℕ} (hN : ∀ x, r x < N)
    (he : ∀ i, MeasurableSet (E i)) (hi : ∀ i z, z ∈ E i → i ≤ r z.1 ∧ i ≤ r z.2)
    (hm : ∀ i, E i ⊆ mask r (D.dim ⊤))
    (hc : ∀ z, ∑ i ∈ indices D, bit (E i) z = deficit D z.1 z.2)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) (hv : effective (D.dim ⊤) * x^2 = potential D μ) :
    effective (D.dim ⊤) * lowValue x ≤ sideCost D μ r E - sideSquare D μ E / 2 := by
  have hu (i : ℕ) (h : i ∈ indices D) :
      weight (D.dim ⊤ - i) * lowValue x + lowSlope x *
        ((pairLaw μ).real (E i) - weight (D.dim ⊤ - i) * x^2) ≤
      cost μ r i (E i) - ((pairLaw μ).real (E i))^2 / 2 := by
    have hi' := (mem_Ico.mp h).2
    have ha : (pairLaw μ).real (E i) ≤ 1 :=
      (measureReal_mono (μ := pairLaw μ) (Set.subset_univ _)).trans_eq probReal_univ
    exact weighted_support ENNReal.toReal_nonneg ha (weight_pos (by omega)) (weight_le _)
      hx hx' fun _ ht => finite_tangent μ r _ _ _ hr hN (he i) (hi i) (hm i) ht
  have hs := sum_le_sum hu
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_sub_distrib, ← sum_mul, sum_weight,
    side_total D op μ hd E he hc, hv, sub_self, mul_zero, add_zero, sum_sub_distrib,
    ← sum_div] at hs
  exact hs

theorem finite_decrement (hd : Measurable D.dim) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2)
    (hv : effective (D.dim ⊤) * x^2 = potential D μ) :
    effective (D.dim ⊤) * lowValue x ≤ potential D μ - potential D (op.uncross μ) := by
  have hl := side_finite_bound D op μ hd _ _ hd (dim_lt_top_succ D)
    (reaches_measurable D op hd) (reaches_inputs D) (reaches_mask D) (count_reaches D) hx hx' hv
  have hr := side_finite_bound D op μ hd _ _ (reverseRank_measurable D hd) (reverseRank_lt D)
    (ends_measurable D op hd) (ends_inputs D) (ends_mask D) (count_ends D) hx hx' hv
  linarith only [hl, hr, sideCost_eq D op μ hd, charge_energy D op μ hd,
    two_replacements D op μ hd, energy_le D μ]

theorem half_root (v A : ℝ) : root (A/2) v = Real.sqrt 2 * root A v := by
  rw [root, root, show v/(A/2) = 2*(v/A) by ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]

theorem small_contraction (hd : Measurable D.dim) (h : 2 ≤ D.dim ⊤)
    (hs : potential D μ ≤ effective (D.dim ⊤)/4) :
    potential D (op.uncross μ) ≤ 9 * potential D μ /
      (3 + root (effective (D.dim ⊤)/2) (potential D μ))^2 := by
  let A := effective (D.dim ⊤)
  let v := potential D μ
  let x := root A v
  have hA : 0 < A := effective_pos h
  have hv : 0 ≤ v := potential_nonneg D μ
  have hx : 0 ≤ x := root_nonneg _ _
  have he : A * x^2 = v := root_value hA hv
  have hx' : x ≤ 1/2 := by
    have hs' : v ≤ A/4 := hs
    have hh : x^2 ≤ 1/4 := by
      apply le_of_mul_le_mul_left _ hA
      linarith only [he, hs']
    nlinarith only [hh, hx]
  have ht : A * lowValue x ≤ v - potential D (op.uncross μ) :=
    finite_decrement D op μ hd hx hx' he
  have hu : potential D (op.uncross μ) ≤ v * (1 - lambda*x + x^2/2) := by
    unfold lowValue at ht
    rw [← he] at ht ⊢
    linarith only [ht]
  rw [half_root]
  change potential D (op.uncross μ) ≤ 9*v/(3+Real.sqrt 2*x)^2
  rw [le_div_iff₀ (by positivity)]
  have hb := mul_le_mul_of_nonneg_right hu (sq_nonneg (3+Real.sqrt 2*x))
  linarith only [hb, mul_le_mul_of_nonneg_left (low_reciprocal hx hx') hv]

include op in
theorem side_finite_tangent (hd : Measurable D.dim) (r : X → ℕ) (E : ℕ → Set (X × X))
    (hr : Measurable r) {N : ℕ} (hN : ∀ x, r x < N)
    (he : ∀ i, MeasurableSet (E i)) (hi : ∀ i z, z ∈ E i → i ≤ r z.1 ∧ i ≤ r z.2)
    (hm : ∀ i, E i ⊆ mask r (D.dim ⊤))
    (hc : ∀ z, ∑ i ∈ indices D, bit (E i) z = deficit D z.1 z.2)
    {t : ℝ} (ht : 0 ≤ t) :
    t * potential D μ - effective (D.dim ⊤) * t^3 / 6 ≤ sideCost D μ r E := by
  have hh (i : ℕ) := finite_tangent μ r _ _ _ hr hN (he i) (hi i) (hm i) ht
  have hs := sum_le_sum (s := indices D) (fun i _ => hh i)
  rw [sum_sub_distrib, ← mul_sum, ← sum_div, ← sum_mul, side_total D op μ hd E he hc,
    sum_weight] at hs
  exact hs

include op in
theorem finite_charge_tangent (hd : Measurable D.dim) {t : ℝ} (ht : 0 ≤ t) :
    t * potential D μ - effective (D.dim ⊤) * t^3 / 6 ≤ totalCharge D μ μ := by
  have hl := side_finite_tangent D op μ hd _ _ hd (dim_lt_top_succ D)
    (reaches_measurable D op hd) (reaches_inputs D) (reaches_mask D) (count_reaches D) ht
  have hr := side_finite_tangent D op μ hd _ _ (reverseRank_measurable D hd) (reverseRank_lt D)
    (ends_measurable D op hd) (ends_inputs D) (ends_mask D) (count_ends D) ht
  linarith only [hl, hr, sideCost_eq D op μ hd]

end LinearRate
