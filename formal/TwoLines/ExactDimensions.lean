import TwoLines.LowerFromMass
import TwoLines.UpperFromMass
import TwoLines.ExactLaw
import TwoLines.ExactConvolution

/-!
# Identifying pointwise and Hausdorff dimensions

Both infima over Borel sets equal the almost sure pointwise limit.
This applies to arbitrary planar probabilities with an exact local
dimension, including the two factors and the convolution here.
-/

namespace TwoLines

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal

variable {μ : Measure ℂ} [IsProbabilityMeasure μ] {s : ℝ}

theorem ExactDimensional.nonneg (h : ExactDimensional μ s) : 0 ≤ s := by
  obtain ⟨z, hz⟩ := h.exists
  apply ge_of_tendsto hz
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with r hr
  have hm : μ.real (window z r) ≤ 1 := by
    simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (show μ (window z r) ≤ 1 from prob_le_one)
  rw [localRatio, le_div_iff_of_neg (Real.log_neg hr.1 hr.2), zero_mul]
  exact Real.log_nonpos ENNReal.toReal_nonneg hm

theorem ExactDimensional.dimensions (h : ExactDimensional μ s) :
    dimLower μ = ENNReal.ofReal s ∧ dimUpper μ = ENNReal.ofReal s := by
  apply dimensions_eq
  · rcases eq_or_lt_of_le h.nonneg with hs | hs
    · rw [← hs, ENNReal.ofReal_zero]
      exact zero_le _
    have hid : Tendsto (fun r : ℝ => r) (𝓝[<] s) (𝓝 s) := nhdsWithin_le_nhds
    apply le_of_tendsto (ENNReal.tendsto_ofReal hid)
    filter_upwards [Ioo_mem_nhdsLT hs] with d hd
    exact h.lower_test hd.1.le hd.2
  · have hid : Tendsto (fun r : ℝ => r) (𝓝[>] s) (𝓝 s) := nhdsWithin_le_nhds
    apply ge_of_tendsto (ENNReal.tendsto_ofReal hid)
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact h.upper_test (h.nonneg.trans (le_of_lt hd)) hd

theorem law_exact_dimensions (N : ℕ) [NeZero N] :
    dimLower (law N) = ENNReal.ofReal (dimensionRate N) ∧
    dimUpper (law N) = ENNReal.ofReal (dimensionRate N) :=
  (law_exact N).dimensions

theorem law_rate_bounds (N : ℕ) [NeZero N] :
    lower N ≤ dimensionRate N ∧ dimensionRate N ≤ upper N := by
  obtain ⟨hl, _, hh, hu⟩ := law_dimension_bounds N
  obtain ⟨he, he'⟩ := law_exact_dimensions N
  rw [he] at hl
  rw [he'] at hh
  exact ⟨(ENNReal.ofReal_le_ofReal_iff (dimensionRate_pos N).le).mp hl,
    (ENNReal.ofReal_le_ofReal_iff (upper_pos N).le).mp (hh.trans hu)⟩

theorem law_rate_1024 : 13/25 < dimensionRate 1024 ∧ dimensionRate 1024 < 5/8 :=
  ⟨lower_1024.trans_le (law_rate_bounds 1024).1, (law_rate_bounds 1024).2.trans_lt upper_1024⟩

end
end TwoLines
