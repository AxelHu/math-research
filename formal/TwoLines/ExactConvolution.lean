import TwoLines.ConvolutionBounds

/-!
# Exact dimensionality of convolution with horizontal length

A countable union of closed sets records all sums with a strict
interior parameter. This avoids any measurability assumption on the
pointwise local-dimension predicate.
-/

namespace TwoLines

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal Pointwise

variable {μ : Measure ℂ} {u v : ℂ}

theorem sum_interior_borel (μ : Measure ℂ) (u v : ℂ) :
    MeasurableSet (μ.support + along u v '' Ioo (0:ℝ) 1) := by
  let δ (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have he : μ.support + along u v '' Ioo (0:ℝ) 1 =
      ⋃ n : ℕ, μ.support + along u v '' Icc (δ n) (1-δ n) := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx, _, ⟨a, ha, rfl⟩, rfl⟩ := mem_add.mp hz
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min ha.1 (sub_pos.mpr ha.2))
      have hn' : δ n < min a (1-a) := hn
      obtain ⟨hl, hr⟩ := lt_min_iff.mp hn'
      exact mem_iUnion.mpr ⟨n, mem_add.mpr
        ⟨x, hx, _, ⟨a, ⟨hl.le, by linarith⟩, rfl⟩, rfl⟩⟩
    · intro hz
      obtain ⟨n, hn⟩ := mem_iUnion.mp hz
      obtain ⟨x, hx, _, ⟨a, ha, rfl⟩, rfl⟩ := mem_add.mp hn
      have hp : 0 < δ n := by unfold δ; positivity
      exact mem_add.mpr ⟨x, hx, _, ⟨a, ⟨hp.trans_le ha.1,
        ha.2.trans_lt (sub_lt_self _ hp)⟩, rfl⟩, rfl⟩
  rw [he]
  exact MeasurableSet.iUnion fun _ =>
    (μ.isClosed_support.add_right_of_isCompact
      (isCompact_Icc.image (along_continuous u v))).measurableSet

variable [IsProbabilityMeasure μ]

theorem convolution_ae_interior (μ : Measure ℂ) [IsProbabilityMeasure μ] (hne : u ≠ v) :
    ∀ᵐ z ∂(μ ∗ segmentLaw u v), z ∈ μ.support + along u v '' Ioo (0:ℝ) 1 := by
  have hm := sum_interior_borel μ u v
  have hm' : MeasurableSet (along u v '' Ioo (0:ℝ) 1) :=
    (along_measurableEmbedding hne).measurableSet_image' measurableSet_Ioo
  have h₁ : μ μ.support = 1 :=
    (mem_ae_iff_prob_eq_one μ.isClosed_support.measurableSet).mp μ.support_mem_ae
  have h₂ : segmentLaw u v (along u v '' Ioo (0:ℝ) 1) = 1 := by
    rw [← mem_ae_iff_prob_eq_one hm', segmentLaw]
    exact ((along_measurableEmbedding hne).ae_map_iff).mpr
      (lengthLaw_ae_interior.mono fun _ ha => mem_image_of_mem _ ha)
  apply (mem_ae_iff_prob_eq_one hm).mpr
  apply one_le_prob_iff.mp
  rw [Measure.conv, Measure.map_apply measurable_add hm]
  have hh : μ.support ×ˢ (along u v '' Ioo (0:ℝ) 1) ⊆
      (fun p : ℂ × ℂ => p.1 + p.2) ⁻¹' (μ.support + along u v '' Ioo (0:ℝ) 1) :=
    fun _ h => mem_add.mpr ⟨_, h.1, _, h.2, rfl⟩
  exact le_trans (by rw [Measure.prod_prod, h₁, h₂, mul_one]) (measure_mono hh)

theorem exact_convolution_of_finite_heights (hne : u ≠ v) (him : u.im = v.im)
    (hK : (Complex.im '' μ.support).Finite) :
    ExactDimensional (μ ∗ segmentLaw u v) 1 := by
  filter_upwards [convolution_ae_interior μ hne] with z hz
  obtain ⟨x, hx, _, ⟨a, ha, rfl⟩, rfl⟩ := mem_add.mp hz
  exact convolution_local hne him hK hx ha

theorem conv_segment_exact (N : ℕ) [NeZero N] (hne : u ≠ v) (him : u.im = v.im) :
    ExactDimensional (law N ∗ segmentLaw u v) 1 := by
  apply exact_convolution_of_finite_heights hne him
  rw [law_support]
  exact finite_projection (attractor_subset N) (attractor_invEq N) (attractor_nonempty N)

end
end TwoLines
