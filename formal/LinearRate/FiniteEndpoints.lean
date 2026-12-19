import LinearRate.Quadrature

/-! Only d-i ranks can occur at a fixed endpoint i. The second variable
is integrated exactly as in the ordinary midpoint estimate. -/

noncomputable section

namespace LinearRate

open AnalyticSpectrum.Uncross MeasureTheory Finset

variable {X : Type*} [MeasurableSpace X] (μ : ProbabilityMeasure X) (r : X → ℕ)

theorem integral_band (hr : Measurable r) (i d : ℕ) (f : ℕ → ℝ) :
    (∫ x, if r x < d ∧ i ≤ r x then f (r x) else 0 ∂(μ : Measure X)) =
      ∑ k ∈ range (d-i), atom μ r i (i+k) * f (i+k) := by
  classical
  let v (k : ℕ) (x : X) := bit (rowSet r i (i+k)) x * f (i+k)
  have he (x : X) : (if r x < d ∧ i ≤ r x then f (r x) else 0) =
      ∑ k ∈ range (d-i), v k x := by
    by_cases h : r x < d ∧ i ≤ r x
    · rw [if_pos h, sum_eq_single_of_mem (r x - i) (mem_range.mpr (by omega))]
      · dsimp only [v]
        rw [Nat.add_sub_of_le h.2, bit,
          Set.indicator_of_mem (show x ∈ rowSet r i (r x) from ⟨h.2, rfl⟩), one_mul]
      intro k _ hk
      have ho : x ∉ rowSet r i (i+k) := by
        intro hm
        have hh := hm.2
        omega
      dsimp only [v]
      rw [bit, Set.indicator_of_notMem ho, zero_mul]
    rw [if_neg h]
    symm
    apply sum_eq_zero
    intro k hk
    have ho : x ∉ rowSet r i (i+k) := by
      intro hm
      have hh := hm.2
      rw [mem_range] at hk
      omega
    dsimp only [v]
    rw [bit, Set.indicator_of_notMem ho, zero_mul]
  have hi (k : ℕ) : Integrable (v k) (μ : Measure X) :=
    ((integrable_const _).indicator (rowSet_measurable r hr i _)).mul_const _
  simp_rw [he]
  rw [integral_finset_sum _ (fun k _ => hi k)]
  apply sum_congr rfl
  intro k _
  unfold v atom
  rw [integral_mul_const, bit_mass (rowSet_measurable r hr i _)]

def mask (d : ℕ) : Set (X × X) := {z | r z.1 < d}

theorem mask_measurable (hr : Measurable r) (d : ℕ) : MeasurableSet (mask r d) :=
  measurableSet_lt (hr.comp measurable_fst) measurable_const

theorem endpoint_finite (hr : Measurable r) (i d : ℕ) {N : ℕ} (hN : ∀ x, r x < N)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ z, (mask r d).indicator (endpoint μ r i t) z ∂pairLaw μ) ≤
      weight (d-i) * t^3 / 6 := by
  have hj (k : ℕ) := integral_rank μ r hr i hN
    (fun l => max 0 (t - center μ r i k - center μ r i l))
  let g := fun k => ∑ l ∈ range N, atom μ r i l * max 0 (t - center μ r i k - center μ r i l)
  have he (x : X) : (∫ y, (mask r d).indicator (endpoint μ r i t) (x,y) ∂(μ : Measure X)) =
      if r x < d ∧ i ≤ r x then g (r x) else 0 := by
    by_cases h : r x < d ∧ i ≤ r x
    · rw [if_pos h]
      simp only [mask, Set.indicator, Set.mem_setOf_eq, h.1, if_true, endpoint, if_pos h.2]
      exact hj (r x)
    rw [if_neg h]
    by_cases h' : r x < d
    · have ho : ¬i ≤ r x := fun hh => h ⟨h', hh⟩
      simp [mask, Set.indicator, endpoint, h', ho]
    simp [mask, Set.indicator, h']
  rw [pairLaw, integral_prod _ ((endpoint_test μ r hr i t _).indicator (mask_measurable r hr d))]
  simp_rw [he]
  rw [integral_band μ r hr i d g]
  calc
    _ ≤ ∑ k ∈ range (d-i), atom μ r i (i+k) * (max 0 (t - center μ r i (i+k)))^2 / 2 := by
      apply sum_le_sum
      intro k _
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (midpoint_sum_linear μ r hr i N _)
        ENNReal.toReal_nonneg
    _ ≤ _ := by
      rw [← sum_div]
      linarith only [available_rows μ r hr i d ht]

theorem finite_tangent (i d : ℕ) (E : Set (X × X))
    (hr : Measurable r) {N : ℕ} (hN : ∀ x, r x < N)
    (he : MeasurableSet E) (he' : ∀ z ∈ E, i ≤ r z.1 ∧ i ≤ r z.2)
    (hmask : E ⊆ mask r d) {t : ℝ} (ht : 0 ≤ t) :
    t * (pairLaw μ).real E - weight (d-i) * t^3 / 6 ≤ cost μ r i E := by
  have hb : Integrable (bit E) (pairLaw μ) := (integrable_const _).indicator he
  have hm : (∫ z, t * bit E z - eventCost μ r i E z ∂pairLaw μ) ≤
      ∫ z, (mask r d).indicator (endpoint μ r i t) z ∂pairLaw μ := by
    apply integral_mono ((hb.const_mul t).sub (eventCost_test μ r i E hr he _))
      ((endpoint_test μ r hr i t _).indicator (mask_measurable r hr d))
    intro z
    change t * bit E z - eventCost μ r i E z ≤ (mask r d).indicator (endpoint μ r i t) z
    by_cases h : z ∈ E
    · rw [Set.indicator_of_mem (hmask h), eventCost, bit, Set.indicator_of_mem h,
        mul_one, one_mul, endpoint, if_pos (he' z h).1, if_pos (he' z h).2, ← sub_sub]
      exact le_max_right _ _
    rw [eventCost, bit, Set.indicator_of_notMem h, mul_zero, zero_mul, sub_zero]
    exact Set.indicator_nonneg (fun w _ => endpoint_nonneg μ r i t w) z
  rw [integral_sub (hb.const_mul t) (eventCost_test μ r i E hr he _),
    integral_const_mul, bit_mass he] at hm
  have h := hm.trans (endpoint_finite μ r hr i d hN ht)
  unfold cost
  linarith only [h]

end LinearRate
