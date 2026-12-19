import ConditionalPowers.AnalyticFrostman
import ConditionalPowers.FrostmanConverse

/-! Exact tests for vanishing of Hausdorff measure. Positive mass at the
critical exponent is included, even when the mass is not sigma-finite. -/
open Set MeasureTheory Measure Metric
open scoped ENNReal NNReal

namespace ConditionalPowers.AnalyticFrostman
open OriginalFrostmanDyadic TubeGridLabels

variable {b : ℕ} {B : Set (E b)} {p : ℝ≥0}

theorem iff_compact (an : AnalyticSet B) :
    hausdorffMeasure (p : ℝ) B ≠ 0 ↔
    ∃ (K : Set (E b)) (ν : Measure (E b)) (C : ℝ),
      IsCompact K ∧ K ⊆ B ∧ IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν, x ∈ K) ∧ 1 ≤ C ∧
      ∀ z r, 0 < r → ν.real (ball z r) ≤ C * r^(p : ℝ) := by
  refine ⟨compact_law an, ?_⟩
  rintro ⟨K, ν, C, _, sub, pr, car, hC, cap⟩
  have pos : 0 < (ENNReal.ofReal C)⁻¹ := ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top
  exact (pos.trans_le (lower_mass (zero_lt_one.trans_le hC) cap
    (car.mono fun _ hx => sub hx))).ne'

/-- Hausdorff-null exceptional sets can be tested against laws on
arbitrary compact sets, without any measurability assumption on a test
beyond the condition that the exceptional set is analytic. -/
theorem null_iff (an : AnalyticSet B) :
    hausdorffMeasure (p : ℝ) B = 0 ↔
    ∀ (K : Set (E b)) (ν : Measure (E b)) (C : ℝ),
      IsCompact K → IsProbabilityMeasure ν → (∀ᵐ x ∂ν, x ∈ K) → 1 ≤ C →
      (∀ z r, 0 < r → ν.real (ball z r) ≤ C * r^(p : ℝ)) → ν B = 0 := by
  constructor
  · intro h K ν C _ pr _ hC cap
    have e := domination (zero_lt_one.trans_le hC) cap B
    rw [Measure.smul_apply, smul_eq_mul, h, nonpos_iff_eq_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top).ne'
  intro h
  by_contra mass
  obtain ⟨K, ν, C, cp, sub, pr, car, hC, cap⟩ := compact_law an mass
  have le : ν univ ≤ ν B := measure_mono_ae (car.mono fun _ hx _ => sub hx)
  rw [measure_univ, h K ν C cp pr car hC cap] at le
  exact one_pos.not_ge le

/-- A useful one-point version. The law need only have one good point on
each full compact carrier. -/
theorem null_of_point (an : AnalyticSet B)
    (h : ∀ (K : Set (E b)) (ν : Measure (E b)) (C : ℝ),
      IsCompact K → IsProbabilityMeasure ν → (∀ᵐ x ∂ν, x ∈ K) → 1 ≤ C →
      (∀ z r, 0 < r → ν.real (ball z r) ≤ C * r^(p : ℝ)) → ∃ z ∈ K, z ∉ B) :
    hausdorffMeasure (p : ℝ) B = 0 := by
  by_contra mass
  obtain ⟨K, ν, C, cp, sub, pr, car, hC, cap⟩ := compact_law an mass
  obtain ⟨z, hz, bad⟩ := h K ν C cp pr car hC cap
  exact bad (sub hz)

end ConditionalPowers.AnalyticFrostman
