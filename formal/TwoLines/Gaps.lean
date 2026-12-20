import TwoLines.Projection
import TwoLines.Segment

/-!
# Strict dimension gaps

The comparison with a horizontal segment works for every positive N.
Self-convolution also loses dimension once N is at least 563. The
strict inequalities compare the upper dimension on the left with the
lower dimensions on the right.
-/

namespace TwoLines

noncomputable section

open Set MeasureTheory
open scoped ENNReal Pointwise

theorem segmentLaw_support (u v : ℂ) : (segmentLaw u v).support = segment ℝ u v := by
  have hc := (segment_compact u v).isClosed
  refine Set.Subset.antisymm (Measure.support_subset_of_isClosed hc
    (ae_iff.mpr ((prob_compl_eq_zero_iff hc.measurableSet).mpr (segmentLaw_full u v)))) ?_
  have hm : along u v '' Ioo (0 : ℝ) 1 ⊆ (segmentLaw u v).support := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Measure.mem_support_iff_forall]
    intro S hs
    obtain ⟨V, hv, ho, ht'⟩ := mem_nhds_iff.mp hs
    apply lt_of_lt_of_le _ (measure_mono hv)
    rw [segmentLaw_apply _ _ ho.measurableSet]
    have hp := ((ho.preimage (along_continuous u v)).inter isOpen_Ioo).measure_pos
      volume (show (along u v ⁻¹' V ∩ Ioo (0 : ℝ) 1).Nonempty from ⟨t, ht', ht⟩)
    exact hp.trans_le (measure_mono (inter_subset_inter_right _ Ioo_subset_Ico_self))
  rw [along_segment]
  rintro _ ⟨t, ht, rfl⟩
  apply closure_minimal hm Measure.isClosed_support
  apply mem_closure_image (along_continuous u v).continuousAt
  rwa [closure_Ioo zero_ne_one]

private theorem one_lt_expected {d : ℝ≥0∞} (hd : 0 < d) : 1 < min 2 (d + 1) := by
  rw [add_comm]
  exact lt_min ENNReal.one_lt_two (ENNReal.lt_add_right ENNReal.one_ne_top hd.ne')

private theorem one_lt_twice {d : ℝ≥0∞} (hd : 1/2 < d) : 1 < min 2 (d + d) := by
  have h := ENNReal.add_lt_add hd hd
  rw [ENNReal.add_halves] at h
  exact lt_min ENNReal.one_lt_two h

variable (N : ℕ) [NeZero N]

theorem measure_projection_gap :
    dimUpper ((law N).map Complex.im) < min 1 (dimLower (law N)) := by
  rw [(projected_measure_dimensions N).2]
  exact lt_min zero_lt_one (law_dimension_pos N)

theorem set_projection_gap :
    dimH (Complex.im '' attractor N) < min 1 (dimH (attractor N)) := by
  rw [vertical_dimension (attractor_subset N) (attractor_invEq N) (attractor_nonempty N)]
  exact lt_min zero_lt_one ((ENNReal.ofReal_pos.mpr (lower_pos N)).trans_le
    (lower_dim_attractor N))

theorem measure_segment_gap {u v : ℂ} (hne : u ≠ v) (him : u.im = v.im) :
    dimUpper (law N ∗ segmentLaw u v) <
      min 2 (dimLower (law N) + dimLower (segmentLaw u v)) := by
  rw [(conv_segment_dimensions N hne him).2, (segmentLaw_dimensions hne).1]
  exact one_lt_expected (law_dimension_pos N)

theorem set_segment_gap {u v : ℂ} (hne : u ≠ v) (him : u.im = v.im) :
    dimH (attractor N + (segmentLaw u v).support) <
      min 2 (dimH (attractor N) + dimH (segment ℝ u v)) := by
  have hs := finite_projection (attractor_subset N) (attractor_invEq N) (attractor_nonempty N)
  rw [segmentLaw_support, horizontal_segment_sum hs (attractor_nonempty N) hne him]
  exact (Real.dimH_segment hne).symm ▸ one_lt_expected
    ((ENNReal.ofReal_pos.mpr (lower_pos N)).trans_le (lower_dim_attractor N))

theorem set_sum_bound : dimH (attractor N + attractor N) ≤ 1 := by
  have hs := finite_projection (attractor_subset N) (attractor_invEq N) (attractor_nonempty N)
  exact dimH_le_one_of_finite_im (finite_im_sum hs hs)

theorem measure_sum_bound : dimUpper (law N ∗ law N) ≤ 1 := by
  have hc := attractor_compact N
  have hf := conv_full hc hc (law_attractor N) (law_attractor N)
  exact (dimUpper_le (hc.add hc).isClosed.measurableSet hf).trans (set_sum_bound N)

theorem measure_sum_gap (hN : 563 ≤ N) :
    dimUpper (law N ∗ law N) < min 2 (dimLower (law N) + dimLower (law N)) :=
  (measure_sum_bound N).trans_lt (one_lt_twice (law_dimension_above_half N hN))

theorem set_sum_gap (hN : 563 ≤ N) :
    dimH (attractor N + attractor N) < min 2 (dimH (attractor N) + dimH (attractor N)) := by
  have hl := (law_dimension_above_half N hN).trans_le
    ((dimLower_le_dimUpper _).trans (law_dimension_upper N))
  exact (set_sum_bound N).trans_lt (one_lt_twice hl)

end
end TwoLines
