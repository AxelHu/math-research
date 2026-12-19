import LinearRate.Midpoints

/-! The mean cost of an event on which both ranks are at least the
starting rank. The cubic error and the square estimate use only the
one-dimensional rank distribution, including all its atoms. -/

noncomputable section

namespace LinearRate

open AnalyticSpectrum.Uncross MeasureTheory Finset

variable {X : Type*} [MeasurableSpace X] (μ : ProbabilityMeasure X)

def pairLaw : Measure (X × X) := (μ : Measure X).prod (μ : Measure X)

instance : IsProbabilityMeasure (pairLaw μ) := by
  unfold pairLaw
  infer_instance

variable (r : X → ℕ) (i : ℕ) (E : Set (X × X))

def eventCost (z : X × X) : ℝ :=
  bit E z * (center μ r i (r z.1) + center μ r i (r z.2))

def cost : ℝ := ∫ z, eventCost μ r i E z ∂pairLaw μ

theorem center_le (k : ℕ) : center μ r i k ≤ 2 := by
  have h1 : before μ r i k ≤ 1 := by
    unfold before
    exact (measureReal_mono (μ := (μ : Measure X)) (Set.subset_univ _)).trans_eq probReal_univ
  have h2 : atom μ r i k ≤ 1 := by
    unfold atom
    exact (measureReal_mono (μ := (μ : Measure X)) (Set.subset_univ _)).trans_eq probReal_univ
  unfold center
  linarith only [h1, h2]

theorem eventCost_nonneg (z : X × X) : 0 ≤ eventCost μ r i E z := by
  unfold eventCost bit
  exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    (add_nonneg (center_nonneg μ r i _) (center_nonneg μ r i _))

theorem eventCost_test (hr : Measurable r) (he : MeasurableSet E) :
    Test (eventCost μ r i E) := by
  have hc := (measurable_of_countable (center μ r i)).comp hr
  have hm : Measurable (eventCost μ r i E) := (measurable_const.indicator he).mul
    ((hc.comp measurable_fst).add (hc.comp measurable_snd))
  intro ν _
  apply bounded_integrable hm (eventCost_nonneg μ r i E) (b := 4) _ ν
  intro z
  by_cases h : z ∈ E
  · rw [eventCost, bit, Set.indicator_of_mem h, one_mul]
    exact (add_le_add (center_le μ r i _) (center_le μ r i _)).trans_eq (by norm_num)
  rw [eventCost, bit, Set.indicator_of_notMem h, zero_mul]
  norm_num

theorem cost_nonneg : 0 ≤ cost μ r i E := integral_nonneg (eventCost_nonneg μ r i E)

theorem cost_tangent (hr : Measurable r) {N : ℕ} (hN : ∀ x, r x < N)
    (he : MeasurableSet E) (he' : ∀ z ∈ E, i ≤ r z.1 ∧ i ≤ r z.2)
    {t : ℝ} (ht : 0 ≤ t) :
    t * (pairLaw μ).real E - t^3 / 6 ≤ cost μ r i E := by
  have hb : Integrable (bit E) (pairLaw μ) := (integrable_const _).indicator he
  have hm : (∫ z, t * bit E z - eventCost μ r i E z ∂pairLaw μ) ≤
      ∫ z, endpoint μ r i t z ∂pairLaw μ := by
    apply integral_mono ((hb.const_mul t).sub (eventCost_test μ r i E hr he _))
      (endpoint_test μ r hr i t _)
    intro z
    change t * bit E z - eventCost μ r i E z ≤ endpoint μ r i t z
    by_cases h : z ∈ E
    · rw [eventCost, bit, Set.indicator_of_mem h, mul_one, one_mul,
        endpoint, if_pos (he' z h).1, if_pos (he' z h).2, ← sub_sub]
      exact le_max_right _ _
    rw [eventCost, bit, Set.indicator_of_notMem h, mul_zero, zero_mul, sub_zero]
    exact endpoint_nonneg μ r i t z
  rw [integral_sub (hb.const_mul t) (eventCost_test μ r i E hr he _),
    integral_const_mul, bit_mass he] at hm
  have h := hm.trans (endpoint_integral μ r hr i hN ht)
  unfold cost
  linarith only [h]

theorem cost_square (hr : Measurable r) {N : ℕ} (hN : ∀ x, r x < N)
    (he : MeasurableSet E) (he' : ∀ z ∈ E, i ≤ r z.1 ∧ i ≤ r z.2)
    {p : ℝ} (hp : (pairLaw μ).real E ≤ p) :
    4 * (pairLaw μ).real E ^ 2 ≤ 3 * Real.sqrt (2*p) * cost μ r i E := by
  let a := (pairLaw μ).real E
  let t := Real.sqrt (2*a)
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have heq : t^2 = 2*a := Real.sq_sqrt (by positivity)
  have hl : t ≤ Real.sqrt (2*p) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hp (by norm_num))
  have hb : t * a - t^3 / 6 ≤ cost μ r i E := cost_tangent μ r i E hr hN he he' ht
  calc
    4 * a ^ 2 ≤ 3 * t * cost μ r i E := by
      have hh := mul_le_mul_of_nonneg_left hb ht
      rw [mul_sub, ← mul_assoc, ← sq, ← mul_div_assoc, ← pow_succ',
        show t^4 = (t^2)^2 by ring, heq] at hh
      linarith only [hh]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by norm_num))
      (cost_nonneg μ r i E)

end LinearRate
