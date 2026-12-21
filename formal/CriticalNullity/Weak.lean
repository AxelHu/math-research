import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Exp

/-! A local measure is represented by its mass and a probability.
The probability coordinate can vary arbitrarily when the mass tends
to zero. This representation avoids division by a vanishing mass. -/

open MeasureTheory Topology Filter
noncomputable section

namespace CriticalNullity

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [TopologicalSpace Y]

lemma integral_difference (μ : ProbabilityMeasure X) (f g : C(X, ℝ)) :
    dist (∫ x, f x ∂(μ : Measure X)) (∫ x, g x ∂(μ : Measure X)) ≤ dist f g := by
  have hf : Integrable f (μ : Measure X) :=
    f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hg : Integrable g (μ : Measure X) :=
    g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [dist_eq_norm, ← integral_sub hf hg]
  have h : ∀ᵐ x ∂(μ : Measure X), ‖f x - g x‖ ≤ dist f g :=
    Eventually.of_forall fun x => by
      rw [← dist_eq_norm]
      exact ContinuousMap.dist_apply_le_dist x
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const h

/-- Both the integrand and the probability depend on the parameter. -/
theorem integral_continuous (f : C(Y × X, ℝ)) {μ : Y → ProbabilityMeasure X}
    (hμ : Continuous μ) : Continuous (fun y => ∫ x, f (y, x) ∂(μ y : Measure X)) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  have hc := (ProbabilityMeasure.continuous_integral_continuousMap
    (f.curry y)).comp hμ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp (f.curry.continuous.tendsto y) (ε / 2)
    (half_pos hε), Metric.tendsto_nhds.mp (hc.tendsto y) (ε / 2) (half_pos hε)]
    with z hz h
  apply lt_of_le_of_lt (dist_triangle _
    (∫ x, f.curry y x ∂(μ z : Measure X)) _)
  have h₁ := lt_of_le_of_lt (integral_difference (μ z) (f.curry z) (f.curry y)) hz
  exact (add_lt_add h₁ h).trans_eq (add_halves ε)

abbrev Profile (X : Type*) [MeasurableSpace X] := ℝ × ProbabilityMeasure X

/-- Take K to be a finite sum of smoothed ball indicators. -/
def potential (K : C(X × X, ℝ)) (z : Profile X) (x : X) : ℝ :=
  z.1 * ∫ y, K (x, y) ∂(z.2 : Measure X)

def average (K : C(X × X, ℝ)) (c : ℝ) (z : Profile X) : ℝ :=
  ∫ x, Real.exp (c * potential K z x) ∂(z.2 : Measure X)

theorem continuous_potential (K : C(X × X, ℝ)) :
    Continuous (fun t : Profile X × X => potential K t.1 t.2) := by
  let g : C((Profile X × X) × X, ℝ) :=
    ⟨fun t => K (t.1.2, t.2), K.continuous.comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)⟩
  exact (continuous_fst.comp continuous_fst).mul
    (integral_continuous g (continuous_snd.comp continuous_fst))

theorem continuous_average (K : C(X × X, ℝ)) (c : ℝ) :
    Continuous (average K c) := by
  exact integral_continuous
    ⟨_, (continuous_const.mul (continuous_potential K)).rexp⟩ continuous_snd

omit [BorelSpace X] [CompactSpace X] in
lemma average_zero (K : C(X × X, ℝ)) (c : ℝ) (z : Profile X) (hz : z.1 = 0) :
    average K c z = 1 := by
  simp [average, potential, hz]

end CriticalNullity
