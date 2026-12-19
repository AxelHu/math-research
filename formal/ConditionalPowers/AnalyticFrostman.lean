import ConditionalPowers.OriginalBorelFrostman

/-! The analytic-set and critical-exponent version. Positivity of Hausdorff
measure is enough. The compact carrier lies in the original set. -/
noncomputable section
open Set MeasureTheory Measure Metric Filter Topology
open scoped ENNReal NNReal

namespace ConditionalPowers.AnalyticFrostman

open OriginalFrostmanDyadic OriginalDyadicDecode OriginalDyadicRootContent
  OriginalCylinderCapacity TubeGridLabels

local instance {b : ℕ} : MetricSpace (ℕ → Bits b) :=
  TopologicalSpace.metrizableSpaceMetric (ℕ → Bits b)

/-- Unlike concentration on a closure, this conclusion allows arbitrary
further restrictions to the carrier without leaving the analytic set. -/
theorem compact_law {b : ℕ} {B : Set (E b)} (an : AnalyticSet B)
    {p : ℝ≥0} (mass : hausdorffMeasure (p : ℝ) B ≠ 0) :
    ∃ (K : Set (E b)) (ν : Measure (E b)) (C : ℝ),
      IsCompact K ∧ K ⊆ B ∧ IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν, x ∈ K) ∧ 1 ≤ C ∧
      ∀ z r, 0 < r → ν.real (ball z r) ≤ C * r^(p : ℝ) := by
  have ambient : dimH B ≤ (b : ℝ≥0∞) := by
    refine (dimH_mono (subset_univ B)).trans_eq ?_
    rw [Real.dimH_univ_eq_finrank]
    simp [E]
  have pb : (p : ℝ) ≤ b := by
    have h := (le_dimH_of_hausdorffMeasure_ne_zero (d := p) mass).trans ambient
    exact_mod_cast h
  obtain ⟨R, i, pos, live⟩ := OriginalPositiveNet.positive p.2 pb mass
  let S := decode i R ⁻¹' B
  have analytic : AnalyticSet S := an.preimage (OriginalDyadicDecode.continuous i R)
  have good := rate_pos (p : ℝ)
  have size := enough b pb
  let t := reg (rate (p : ℝ)) S / 2
  have ht : ENNReal.ofReal t < (OriginalDyadicOpen.net good.le size).mass S := by
    change ENNReal.ofReal t < ENNReal.ofReal (reg (rate (p : ℝ)) S)
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (half_pos live).le).mpr (half_lt_self live)
  obtain ⟨L, sub, cp, high⟩ := OriginalDyadicOpen.analytic good.le size analytic ht
  have positive : 0 < reg (rate (p : ℝ)) L :=
    ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr (half_pos live)).trans_le high)
  obtain ⟨ν, pr, car, C, cap⟩ :=
    OriginalBorelFrostman.transport R pos i L cp p.2 pb positive
  refine ⟨decode i R '' L, ν, max 1 C, cp.image (OriginalDyadicDecode.continuous i R),
    image_subset_iff.mpr sub, pr, car, le_max_left _ _, ?_⟩
  intro z r hr
  rcases le_total r 1 with h | h
  · exact (cap z r hr h).trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (Real.rpow_nonneg hr.le _))
  exact measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le
    (le_max_left _ _) (Real.one_le_rpow h p.2))

end ConditionalPowers.AnalyticFrostman
