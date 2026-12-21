import TwoLines.Gaps
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Closed square sceneries

The radius convention is the inverse power of two. We use ambient
probabilities on the plane, with their weak topology. On the support
the normalizing mass is nonzero at every time.
-/

namespace TwoLines

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

def maxDist (x y : ℂ) : ℝ := max |(y-x).re| |(y-x).im|

def window (x : ℂ) (r : ℝ) := {y : ℂ | maxDist x y ≤ r}

theorem mem_window {x y : ℂ} {r : ℝ} :
    y ∈ window x r ↔ |(y-x).re| ≤ r ∧ |(y-x).im| ≤ r := by
  simp only [window, maxDist, mem_setOf, max_le_iff]

theorem window_closed (x : ℂ) (r : ℝ) : IsClosed (window x r) :=
  isClosed_le (by unfold maxDist; fun_prop) continuous_const

theorem window_mem_nhds (x : ℂ) {r : ℝ} (hr : 0 < r) : window x r ∈ 𝓝 x := by
  have h : Continuous (maxDist x) := by unfold maxDist; fun_prop
  exact (h.continuousAt.eventually (gt_mem_nhds (by simpa [maxDist] using hr :
    maxDist x x < r))).mono fun _ hy => le_of_lt hy

def blow (x : ℂ) (r : ℝ) (z : ℂ) := (z-x) / (r : ℂ)

theorem blow_continuous (x : ℂ) (r : ℝ) : Continuous (blow x r) := by
  unfold blow
  fun_prop

theorem blow_mem_box {x z : ℂ} {r : ℝ} (hr : 0 < r) (hz : z ∈ window x r) :
    blow x r z ∈ box := by
  simpa only [blow, box, Set.mem_setOf, Complex.div_ofReal_re, Complex.div_ofReal_im,
    abs_div, abs_of_pos hr, div_le_iff₀ hr, one_mul] using mem_window.mp hz

def rawScene (μ : Measure ℂ) [IsFiniteMeasure μ] (x : ℂ) (r : ℝ) : FiniteMeasure ℂ :=
  ⟨(μ.restrict (window x r)).map (blow x r), inferInstance⟩

theorem rawScene_apply (μ : Measure ℂ) [IsFiniteMeasure μ] (x : ℂ) (r : ℝ)
    {S : Set ℂ} (hs : MeasurableSet S) :
    (rawScene μ x r : Measure ℂ) S = μ (blow x r ⁻¹' S ∩ window x r) := by
  change (Measure.map _ _) _ = _
  rw [Measure.map_apply (blow_continuous _ _).measurable hs,
    Measure.restrict_apply' (window_closed _ _).measurableSet]

theorem rawScene_univ (μ : Measure ℂ) [IsFiniteMeasure μ] (x : ℂ) (r : ℝ) :
    (rawScene μ x r : Measure ℂ) univ = μ (window x r) := by
  rw [rawScene_apply μ x r MeasurableSet.univ, preimage_univ, univ_inter]

theorem rawScene_ne_zero {μ : Measure ℂ} [IsFiniteMeasure μ] {x : ℂ}
    (hx : x ∈ μ.support) {r : ℝ} (hr : 0 < r) : rawScene μ x r ≠ 0 := by
  intro h
  have hp := (Measure.mem_support_iff_forall x).mp hx _ (window_mem_nhds x hr)
  rw [← rawScene_univ, h] at hp
  exact (lt_irrefl (0 : ℝ≥0∞)) hp

def dyadicRadius (t : ℝ) : ℝ := (2:ℝ)^(-t)

theorem dyadicRadius_pos (t : ℝ) : 0 < dyadicRadius t := by
  unfold dyadicRadius
  positivity

theorem dyadicRadius_continuous : Continuous dyadicRadius :=
  (Real.continuous_const_rpow (a := 2) (by norm_num)).comp continuous_neg

theorem dyadicRadius_tendsto : Tendsto dyadicRadius atTop (𝓝 0) := by
  unfold dyadicRadius
  simpa only [Real.rpow_def_of_pos (show (0:ℝ) < 2 by norm_num),
    Function.comp_def] using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.const_mul_atBot (Real.log_pos (show (1:ℝ) < 2 by norm_num))))

def scenery (μ : Measure ℂ) [IsFiniteMeasure μ] (x : ℂ) (t : ℝ) : ProbabilityMeasure ℂ :=
  (rawScene μ x (dyadicRadius t)).normalize

theorem scenery_apply {μ : Measure ℂ} [IsFiniteMeasure μ] {x : ℂ}
    (hx : x ∈ μ.support) (t : ℝ) {S : Set ℂ} (hs : MeasurableSet S) :
    (scenery μ x t : Measure ℂ) S = (μ (window x (dyadicRadius t)))⁻¹ *
      μ (blow x (dyadicRadius t) ⁻¹' S ∩ window x (dyadicRadius t)) := by
  rw [scenery, FiniteMeasure.toMeasure_normalize_eq_of_nonzero _
    (rawScene_ne_zero hx (dyadicRadius_pos _)), Measure.smul_apply, ENNReal.smul_def,
    smul_eq_mul, ENNReal.coe_inv ((FiniteMeasure.mass_nonzero_iff _).mpr
      (rawScene_ne_zero hx (dyadicRadius_pos _))), FiniteMeasure.ennreal_mass,
    rawScene_univ, rawScene_apply μ x _ hs]

end
end TwoLines
