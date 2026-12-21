import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

/-!
# Identifying the limit with a density

The kernels may depend on the input location. For an interval [a,b] the
integrals are tested on [a-rₙ,b+rₙ], so both endpoints are captured even
if the input measure might have atoms. No absolute continuity or absence
of atoms is required at the outset.
-/

namespace TrialitySlices

open MeasureTheory Filter Set Topology
open scoped ENNReal

structure Approximation (ν : Measure ℝ) (f : ℕ → ℝ → ℝ) where
  kernel : ℕ → ℝ → ℝ → ℝ≥0∞
  rad : ℕ → ℝ
  rad_nonneg : ∀ n, 0 ≤ rad n
  rad_le : ∀ n, rad n ≤ 1
  small : Tendsto rad atTop (𝓝 0)
  measurable : ∀ n, Measurable (Function.uncurry (kernel n))
  integral : ∀ n x, ∫⁻ y, kernel n x y = 1
  near : ∀ n x y, rad n < |x - y| → kernel n x y = 0
  continuous : ∀ n, Continuous (f n)
  nonneg : ∀ n y, 0 ≤ f n y
  averaged : ∀ n y, ENNReal.ofReal (f n y) = ∫⁻ x, kernel n x y ∂ν

namespace Approximation

variable {ν : Measure ℝ} {f : ℕ → ℝ → ℝ} (A : Approximation ν f)

/-- The enlarged interval misses the entire kernel of a point outside
the limiting closed interval once the scale is small enough. -/
private theorem misses {a b x : ℝ} (hx : x ∉ Icc a b) :
    ∀ᶠ n in atTop, ∀ y ∈ Icc (a - A.rad n) (b + A.rad n), A.rad n < |x - y| := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with h | h
  · filter_upwards [A.small.eventually (gt_mem_nhds (show 0 < (a - x) / 2 by linarith))]
      with n hn
    intro y hy
    exact lt_of_lt_of_le (by linarith [hy.1] : A.rad n < -(x - y)) (neg_le_abs _)
  · filter_upwards [A.small.eventually (gt_mem_nhds (show 0 < (x - b) / 2 by linarith))]
      with n hn
    intro y hy
    exact lt_of_lt_of_le (by linarith [hy.2] : A.rad n < x - y) (le_abs_self _)

private theorem limit_test (a b x : ℝ) :
    Tendsto (fun n ↦ ∫⁻ y in Icc (a - A.rad n) (b + A.rad n), A.kernel n x y)
      atTop (𝓝 ((Icc a b).indicator (1 : ℝ → ℝ≥0∞) x)) := by
  apply tendsto_const_nhds.congr'
  by_cases hx : x ∈ Icc a b
  · filter_upwards with n
    rw [indicator_of_mem hx, Pi.one_apply, ← A.integral n x,
      ← lintegral_indicator measurableSet_Icc]
    apply lintegral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ Icc (a - A.rad n) (b + A.rad n)
    · exact (indicator_of_mem hy _).symm
    rw [indicator_of_notMem hy]
    apply A.near
    rw [mem_Icc, not_and_or, not_le, not_le] at hy
    rcases hy with h | h
    · exact lt_of_lt_of_le (by linarith [hx.1] : A.rad n < x - y) (le_abs_self _)
    · exact lt_of_lt_of_le (by linarith [hx.2] : A.rad n < -(x - y)) (neg_le_abs _)
  · filter_upwards [A.misses hx] with n hn
    rw [indicator_of_notMem hx]
    have he : EqOn (A.kernel n x) (fun _ ↦ (0 : ℝ≥0∞))
        (Icc (a - A.rad n) (b + A.rad n)) := fun y hy ↦ A.near n x y (hn y hy)
    rw [setLIntegral_congr_fun measurableSet_Icc he, setLIntegral_const, zero_mul]

variable [IsFiniteMeasure ν]

private theorem integral_test (a b : ℝ) :
    Tendsto (fun n ↦ ∫⁻ y in Icc (a - A.rad n) (b + A.rad n), ENNReal.ofReal (f n y))
      atTop (𝓝 (ν (Icc a b))) := by
  let K := fun n x ↦ ∫⁻ y in Icc (a - A.rad n) (b + A.rad n), A.kernel n x y
  have hmeas : ∀ n, Measurable (K n) := fun n ↦
    (A.measurable n).lintegral_prod_right
  have hbound : ∀ n, K n ≤ᶠ[ae ν] (fun _ ↦ (1 : ℝ≥0∞)) := by
    intro n
    filter_upwards with x
    exact (setLIntegral_le_lintegral _ _).trans (A.integral n x).le
  have hlim := tendsto_lintegral_of_dominated_convergence
    (μ := ν) (F := K) (f := (Icc a b).indicator (1 : ℝ → ℝ≥0∞)) (fun _ ↦ 1)
    hmeas hbound (by rw [lintegral_const, one_mul]; exact measure_ne_top _ _)
      (Eventually.of_forall (A.limit_test a b))
  rw [lintegral_indicator_one measurableSet_Icc] at hlim
  apply hlim.congr'
  filter_upwards with n
  unfold K
  rw [lintegral_lintegral_swap (A.measurable n).aemeasurable]
  exact lintegral_congr_ae (Eventually.of_forall fun y ↦ (A.averaged n y).symm)

include A

/-- A bounded, pointwise limit identifies the measure on all Borel sets. -/
theorem density {g : ℝ → ℝ} {M : ℝ}
    (hb : ∀ n y, f n y ≤ M)
    (ht : ∀ y, Tendsto (fun n ↦ f n y) atTop (𝓝 (g y))) :
    ν = volume.withDensity (fun y ↦ ENNReal.ofReal (g y)) := by
  apply Measure.ext_of_Icc
  intro a b _
  rw [withDensity_apply _ measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
  apply tendsto_nhds_unique (A.integral_test a b)
  let U := fun n ↦ Icc (a - A.rad n) (b + A.rad n)
  let G := fun n ↦ (U n).indicator (fun y ↦ ENNReal.ofReal (f n y))
  let B := (Icc (a - 1) (b + 1)).indicator (fun _ ↦ ENNReal.ofReal M)
  have hmeas : ∀ n, Measurable (G n) := fun n ↦
    (A.continuous n).measurable.ennreal_ofReal.indicator measurableSet_Icc
  have hbound : ∀ n, G n ≤ᶠ[ae volume] B := by
    intro n
    filter_upwards with y
    by_cases hy : y ∈ U n
    · have hy' : y ∈ Icc (a - 1) (b + 1) :=
        ⟨by linarith [hy.1, A.rad_le n], by linarith [hy.2, A.rad_le n]⟩
      simpa only [G, B, indicator_of_mem hy, indicator_of_mem hy'] using
        ENNReal.ofReal_le_ofReal (hb n y)
    · simp only [G, indicator_of_notMem hy, zero_le]
  have hfin : ∫⁻ y, B y ≠ ∞ := by
    unfold B
    rw [lintegral_indicator_const measurableSet_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_Icc_lt_top.ne
  have hconv : ∀ y, Tendsto (fun n ↦ G n y) atTop
      (𝓝 ((Icc a b).indicator (fun x ↦ ENNReal.ofReal (g x)) y)) := by
    intro y
    by_cases hy : y ∈ Icc a b
    · rw [indicator_of_mem hy]
      apply (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht y)).congr'
      filter_upwards with n
      have hy' : y ∈ U n :=
        ⟨by linarith [hy.1, A.rad_nonneg n], by linarith [hy.2, A.rad_nonneg n]⟩
      exact (indicator_of_mem hy' (fun x ↦ ENNReal.ofReal (f n x))).symm
    · rw [indicator_of_notMem hy]
      apply tendsto_const_nhds.congr'
      filter_upwards [A.misses hy] with n hn
      have hy' : y ∉ U n := by
        intro h
        have := hn y h
        rw [sub_self, abs_zero] at this
        exact this.not_ge (A.rad_nonneg n)
      exact (indicator_of_notMem hy' (fun x ↦ ENNReal.ofReal (f n x))).symm
  apply (tendsto_lintegral_of_dominated_convergence B hmeas hbound hfin
    (Eventually.of_forall hconv)).congr'
  filter_upwards with n
  exact lintegral_indicator measurableSet_Icc _

end Approximation

end TrialitySlices
