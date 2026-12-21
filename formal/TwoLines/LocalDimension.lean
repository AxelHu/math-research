import TwoLines.SegmentTangents

/-!
# Pointwise dimension from two-sided linear bounds

We use the same closed max-norm balls as for sceneries.
-/

namespace TwoLines

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal

def localRatio (μ : Measure ℂ) (z : ℂ) (r : ℝ) :=
  Real.log (μ.real (window z r)) / Real.log r

def ExactDimensional (μ : Measure ℂ) (s : ℝ) : Prop :=
  ∀ᵐ z ∂μ, Tendsto (localRatio μ z) (𝓝[>] 0) (𝓝 s)

theorem linear_ratio_limit {A : ℝ} (hA : 0 < A) :
    Tendsto (fun r => Real.log (A * r) / Real.log r) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have h := (Real.tendsto_log_nhdsGT_zero.const_div_atBot (Real.log A)).add_const 1
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))] with r hr h₁
  have hp : 0 < r := hr
  rw [Real.log_mul hA.ne' hp.ne', add_div, div_self (Real.log_neg hp h₁).ne]

theorem localRatio_limit_of_linear {μ : Measure ℂ} {z : ℂ} {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ),
      A * r ≤ μ.real (window z r) ∧ μ.real (window z r) ≤ B * r) :
    Tendsto (localRatio μ z) (𝓝[>] 0) (𝓝 1) := by
  have hh : ∀ᶠ r in 𝓝[>] (0:ℝ),
      Real.log (B*r) / Real.log r ≤ localRatio μ z r ∧
      localRatio μ z r ≤ Real.log (A*r) / Real.log r := by
    filter_upwards [h, self_mem_nhdsWithin, Real.tendsto_log_nhdsGT_zero.eventually
      (eventually_lt_atBot (0:ℝ))] with r h₁ hr hlog
    have hp := mul_pos hA (show 0 < r from hr)
    have hi : (Real.log r)⁻¹ ≤ 0 := inv_nonpos.mpr hlog.le
    simp only [localRatio, div_eq_mul_inv]
    exact ⟨mul_le_mul_of_nonpos_right (Real.log_le_log (hp.trans_le h₁.1) h₁.2) hi,
      mul_le_mul_of_nonpos_right (Real.log_le_log hp h₁.1) hi⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (linear_ratio_limit hB) (linear_ratio_limit hA)
    (hh.mono fun _ h' => h'.1) (hh.mono fun _ h' => h'.2)

theorem segmentLaw_exact {u v : ℂ} (hne : u ≠ v) :
    ExactDimensional (segmentLaw u v) 1 := by
  unfold ExactDimensional
  change ∀ᵐ z ∂lengthLaw.map (along u v),
    Tendsto (localRatio (segmentLaw u v) z) (𝓝[>] 0) (𝓝 1)
  rw [(along_measurableEmbedding hne).ae_map_iff]
  filter_upwards [lengthLaw_ae_interior] with a ha
  have hd := maxDist_pos hne
  have hp : 0 < 2 / maxDist u v := by positivity
  apply localRatio_limit_of_linear hp hp
  have h : Tendsto (fun r : ℝ => r / maxDist u v) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using hid.div_const (maxDist u v)
  filter_upwards [self_mem_nhdsWithin, h.eventually (gt_mem_nhds ha.1),
    h.eventually (gt_mem_nhds (sub_pos.mpr ha.2))] with r hr hl hr'
  have hq := div_pos (show 0 < r from hr) hd
  have hm := segmentLaw_window hne hq (le_of_lt hl) (by linarith)
  rw [div_mul_cancel₀ _ hd.ne'] at hm
  rw [measureReal_def, hm, ENNReal.toReal_ofReal (by positivity)]
  exact le_antisymm_iff.mp (by ring)

end
end TwoLines
