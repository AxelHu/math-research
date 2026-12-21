import TwoLines.LocalDimension

/-!
# Power bounds on square masses at typical points
-/

namespace TwoLines

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal

variable {μ : Measure ℂ} [IsProbabilityMeasure μ] {s d : ℝ}

theorem real_window_pos {z : ℂ} (hz : z ∈ μ.support) {r : ℝ} (hr : 0 < r) :
    0 < μ.real (window z r) :=
  ENNReal.toReal_pos ((Measure.mem_support_iff_forall _).mp hz _
    (window_mem_nhds z hr)).ne' (measure_ne_top _ _)

theorem ExactDimensional.ae_mass_le (h : ExactDimensional μ s) (hd : 0 ≤ d) (hs : d < s) :
    ∀ᵐ z ∂μ, ∀ᶠ r in 𝓝[>] (0:ℝ), μ (window z r) ≤ ENNReal.ofReal r ^ d := by
  filter_upwards [h, μ.support_mem_ae] with z hz hsup
  filter_upwards [hz.eventually (lt_mem_nhds hs),
    Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with r hl hr
  have hlog := (le_div_iff_of_neg (Real.log_neg hr.1 hr.2)).mp hl.le
  rw [ENNReal.ofReal_rpow_of_nonneg hr.1.le hd,
    ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.rpow_nonneg hr.1.le _)]
  apply (Real.log_le_log_iff (real_window_pos hsup hr.1) (Real.rpow_pos_of_pos hr.1 d)).mp
  rw [Real.log_rpow hr.1]
  exact hlog

theorem ExactDimensional.ae_mass_ge (h : ExactDimensional μ s) (hd : 0 ≤ d) (hs : s < d) :
    ∀ᵐ z ∂μ, ∀ᶠ r in 𝓝[>] (0:ℝ), ENNReal.ofReal r ^ d ≤ μ (window z r) := by
  filter_upwards [h, μ.support_mem_ae] with z hz hsup
  filter_upwards [hz.eventually (gt_mem_nhds hs),
    Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with r hl hr
  have hlog := (div_le_iff_of_neg (Real.log_neg hr.1 hr.2)).mp hl.le
  rw [ENNReal.ofReal_rpow_of_nonneg hr.1.le hd,
    ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hr.1 d) (real_window_pos hsup hr.1)).mp
  rw [Real.log_rpow hr.1]
  exact hlog

theorem full_measurable_part {P : ℂ → Prop} (h : ∀ᵐ z ∂μ, P z) :
    ∃ S : Set ℂ, MeasurableSet S ∧ μ S = 1 ∧ ∀ z ∈ S, P z := by
  obtain ⟨B, hb, hm, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  refine ⟨Bᶜ, hm.compl, ?_, fun z hz => by_contra fun hn => hz (hb hn)⟩
  rw [prob_compl_eq_one_sub hm, hz, tsub_zero]

end
end TwoLines
