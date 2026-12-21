import TwoLines.TestLength
import TwoLines.PlanarSystem
import TwoLines.Extension

/-!
# The affine-support proposal in the plane

We spell out the dimension identity proposed after Corollary 1.3 of
Pyörälä, arXiv 2511.14493v2. The planar case of Theorem 1.2 itself
requires a different hypothesis involving analytic curves.

The witnesses are exact dimensional, strongly separated on the
self-conformal side, and strictly inside the open square.
-/

namespace TwoLines

noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal Pointwise

def DissonanceIdentity (μ ν : Measure ℂ) : Prop :=
  dimLower (μ ∗ ν) = min 2 (dimLower μ + dimLower ν)

def AffineSupportProposal : Prop :=
  ∀ (I : Type) [Fintype I] (F : I → ℂ → ℂ) (μ ν : Measure ℂ) [IsProbabilityMeasure ν],
    SelfConformal F μ → TotallyNonlinear F → NoAffineCarrier μ →
    TangentRegular ν → DissonanceIdentity μ ν

variable (N : ℕ) [NeZero N]

theorem length_resonance :
    dimLower (law N ∗ testLength) < min 2 (dimLower (law N) + dimLower testLength) :=
  (dimLower_le_dimUpper _).trans_lt (measure_segment_gap N test_distinct test_horizontal)

theorem exponential_witness :
    SelfConformal (f (N := N)) (law N) ∧
    TotallyNonlinear (f (N := N)) ∧
    Pairwise (fun i j : Letter N => Disjoint (f i '' box) (f j '' box)) ∧
    NoAffineCarrier (law N) ∧ NoCircleCarrier (law N) ∧
    ExactDimensional (law N) (dimensionRate N) ∧
    dimLower (law N) = ENNReal.ofReal (dimensionRate N) ∧
    dimUpper (law N) = ENNReal.ofReal (dimensionRate N) ∧
    IsProbabilityMeasure testLength ∧ testLength.support ⊆ U ∧
    TangentRegular testLength ∧ ExactDimensional testLength 1 ∧
    ExactDimensional (law N ∗ testLength) 1 ∧
    dimLower (law N ∗ testLength) < min 2 (dimLower (law N) + dimLower testLength) :=
  ⟨law_selfConformal N, system_totally_nonlinear N, strong_separation N,
    law_no_affine_carrier N, law_no_circle_carrier N, law_exact N,
    (law_exact_dimensions N).1, (law_exact_dimensions N).2,
    inferInstance, test_support, test_tangentRegular, test_exact,
    test_conv_exact N, length_resonance N⟩

theorem not_affineSupportProposal : ¬ AffineSupportProposal := by
  intro h
  have he := h (Letter 1024) f (law 1024) testLength
    (law_selfConformal 1024) (system_totally_nonlinear 1024)
    (law_no_affine_carrier 1024) test_tangentRegular
  exact (length_resonance 1024).ne he

theorem exact_first_example :
    13/25 < dimensionRate 1024 ∧ dimensionRate 1024 < 5/8 ∧
    ExactDimensional (law 1024) (dimensionRate 1024) ∧
    dimLower (law 1024) = ENNReal.ofReal (dimensionRate 1024) ∧
    dimUpper (law 1024) = ENNReal.ofReal (dimensionRate 1024) ∧
    ENNReal.ofReal (dimensionRate 1024) ≤ dimH (attractor 1024) ∧
    dimH (attractor 1024) < 5/8 ∧
    (∀ (u v : ℂ), u ≠ v → u.im = v.im →
      TangentRegular (segmentLaw u v) ∧ ExactDimensional (segmentLaw u v) 1 ∧
      ExactDimensional (law 1024 ∗ segmentLaw u v) 1 ∧
      dimLower (law 1024 ∗ segmentLaw u v) = 1 ∧
      dimUpper (law 1024 ∗ segmentLaw u v) = 1 ∧
      ¬ DissonanceIdentity (law 1024) (segmentLaw u v)) := by
  obtain ⟨hl, hu⟩ := law_exact_dimensions 1024
  refine ⟨law_rate_1024.1, law_rate_1024.2, law_exact 1024, hl, hu,
    hu.symm.le.trans (law_dimension_upper 1024), law_dimension_1024.2.2.2,
    fun u v hne him => ?_⟩
  obtain ⟨ha, hb⟩ := conv_segment_dimensions 1024 hne him
  exact ⟨segmentLaw_tangentRegular hne, segmentLaw_exact hne, conv_segment_exact 1024 hne him,
    ha, hb, ((dimLower_le_dimUpper _).trans_lt (measure_segment_gap 1024 hne him)).ne⟩

end
end TwoLines
