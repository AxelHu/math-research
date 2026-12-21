import TwoLines.MassPowers
import TwoLines.CellWindows

/-!
# Hausdorff lower bound from upper mass bounds

The sets of points with uniform bounds need not be measurable.
We test the restricted measure on closures first, and let the test
radius decrease to the diameter. This also treats diameter zero.
-/

namespace TwoLines

noncomputable section

open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

def upperMassPart (μ : Measure ℂ) (d ε : ℝ) :=
  {z : ℂ | ∀ r : ℝ, 0 < r → r < ε → μ (window z r) ≤ ENNReal.ofReal r ^ d}

theorem restricted_mass_bound (μ : Measure ℂ) (d : ℝ) {ε : ℝ} (hε : 0 < ε) :
    μ.restrict (upperMassPart μ d ε) ≤ Measure.hausdorffMeasure d := by
  apply Measure.le_hausdorffMeasure _ _ (ENNReal.ofReal (ε/2))
    (ENNReal.ofReal_pos.mpr (by positivity))
  intro A hA
  have hp : ediam A ≠ ∞ := (hA.trans_lt ENNReal.ofReal_lt_top).ne
  have he : (ediam A).toReal < ε :=
    (ENNReal.toReal_le_of_le_ofReal (by positivity) hA).trans_lt (half_lt_self hε)
  apply (measure_mono (subset_closure (s := A))).trans
  rw [Measure.restrict_apply isClosed_closure.measurableSet]
  rcases (closure A ∩ upperMassPart μ d ε).eq_empty_or_nonempty with h | ⟨z, hz, hzm⟩
  · rw [h, measure_empty]
    exact zero_le _
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] (ediam A).toReal)
      (𝓝 (ediam A).toReal) := nhdsWithin_le_nhds
  have ht := (ENNReal.tendsto_ofReal hid).ennrpow_const d
  rw [ENNReal.ofReal_toReal hp] at ht
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT he] with r hr
  apply le_trans _ (hzm r (ENNReal.toReal_nonneg.trans_lt hr.1) hr.2)
  apply measure_mono
  intro w hw
  have hd := edist_le_ediam_of_mem hz hw.1
  rw [ediam_closure, edist_dist, ENNReal.ofReal_le_iff_le_toReal hp, dist_eq_norm] at hd
  exact (maxDist_le_norm z w).trans (hd.trans hr.1.le)

variable {μ : Measure ℂ} [IsProbabilityMeasure μ] {s d : ℝ}

theorem ExactDimensional.lower_test (h : ExactDimensional μ s) (hd : 0 ≤ d) (hs : d < s) :
    ENNReal.ofReal d ≤ dimLower μ := by
  let V (n : ℕ) := upperMassPart μ d (1/(n+1:ℝ))
  have hall : ∀ᵐ z ∂μ, z ∈ ⋃ n, V n := by
    filter_upwards [h.ae_mass_le hd hs] with z hz
    obtain ⟨δ, hδ, hl⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hz
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < δ from hδ)
    exact mem_iUnion.mpr ⟨n, fun _ hp hr => hl ⟨hp, hr.trans hn⟩⟩
  apply le_dimLower
  intro A hA hm
  have hn : ∃ n, 0 < μ (A ∩ V n) := by
    by_contra! h₀
    have he : μ (A ∩ ⋃ n, V n) = μ A := by
      apply measure_congr
      filter_upwards [hall] with z hz
      exact propext (show z ∈ A ∩ ⋃ n, V n ↔ z ∈ A from and_iff_left hz)
    rw [inter_iUnion, measure_iUnion_null (fun n => nonpos_iff_eq_zero.mp (h₀ n))] at he
    exact hm.ne he
  obtain ⟨n, hn⟩ := hn
  have hh : 0 < Measure.hausdorffMeasure d A := by
    rw [← Measure.restrict_apply hA] at hn
    exact hn.trans_le (restricted_mass_bound μ d
      (show (0:ℝ) < 1/(n+1:ℝ) by positivity) A)
  have hdim := le_dimH_of_hausdorffMeasure_ne_zero (d := ⟨d, hd⟩) hh.ne'
  rwa [ENNReal.coe_nnreal_eq] at hdim

end
end TwoLines
