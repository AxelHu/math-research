import TwoLines.ExactDimensions

/-!
# A fixed test probability strictly inside the open square

At endpoints the one-sided interval gives the smaller Ahlfors
constant. At interior points the limiting scenery is uniform on
the whole horizontal diameter.
-/

namespace TwoLines

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal

theorem segmentLaw_window_clipped {u v : ℂ} (hne : u ≠ v) (a q : ℝ) :
    segmentLaw u v (window (along u v a) (q * maxDist u v)) =
      ENNReal.ofReal (min (a+q) 1 - max (a-q) 0) := by
  have he : along u v ⁻¹' window (along u v a) (q * maxDist u v) = Icc (a-q) (a+q) := by
    ext b
    simp only [mem_preimage, window, mem_setOf, maxDist_along,
      mul_le_mul_iff_left₀ (maxDist_pos hne), abs_le, mem_Icc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  rw [segmentLaw_apply_closed _ _ (window_closed _ _).measurableSet, he, Icc_inter_Icc,
    Real.volume_Icc]

theorem segmentLaw_ahlfors {u v : ℂ} (hne : u ≠ v)
    {z : ℂ} (hz : z ∈ (segmentLaw u v).support) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    ENNReal.ofReal q ≤ segmentLaw u v (window z (q * maxDist u v)) ∧
    segmentLaw u v (window z (q * maxDist u v)) ≤ ENNReal.ofReal (2*q) := by
  rw [segmentLaw_support, along_segment] at hz
  obtain ⟨a, ha, rfl⟩ := hz
  rw [segmentLaw_window_clipped hne]
  constructor
  · apply ENNReal.ofReal_le_ofReal
    rw [le_sub_iff_add_le, le_min_iff]
    constructor
    · linarith [max_le (sub_le_self a hq.1) ha.1]
    · have h : max (a-q) 0 ≤ 1-q :=
        max_le (by linarith [ha.2]) (sub_nonneg.mpr hq.2)
      linarith
  · apply ENNReal.ofReal_le_ofReal
    linarith [min_le_left (a+q) 1, le_max_left (a-q) 0]

def testLeft : ℂ := -(1/2)
def testRight : ℂ := 1/2
def testLength : Measure ℂ := segmentLaw testLeft testRight

instance : IsProbabilityMeasure testLength := by unfold testLength; infer_instance

theorem test_distinct : testLeft ≠ testRight := by
  intro he
  have h := congrArg Complex.re he
  norm_num [testLeft, testRight] at h

theorem test_horizontal : testLeft.im = testRight.im := by
  norm_num [testLeft, testRight]

theorem test_unit_length : maxDist testLeft testRight = 1 := by
  rw [horizontal_dist test_horizontal]
  norm_num [testLeft, testRight]

theorem test_support : testLength.support ⊆ U := by
  rw [testLength, segmentLaw_support]
  exact convex_U.segment_subset
    (by norm_num [testLeft, U]) (by norm_num [testRight, U])

theorem test_mass_bounds {z : ℂ} (hz : z ∈ testLength.support) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    ENNReal.ofReal r ≤ testLength (window z r) ∧
    testLength (window z r) ≤ ENNReal.ofReal (2*r) := by
  simpa only [test_unit_length, mul_one, testLength] using segmentLaw_ahlfors test_distinct hz hr

theorem test_tangentRegular : TangentRegular testLength :=
  segmentLaw_tangentRegular test_distinct

theorem test_exact : ExactDimensional testLength 1 :=
  segmentLaw_exact test_distinct

theorem test_conv_exact (N : ℕ) [NeZero N] : ExactDimensional (law N ∗ testLength) 1 :=
  conv_segment_exact N test_distinct test_horizontal

end
end TwoLines
