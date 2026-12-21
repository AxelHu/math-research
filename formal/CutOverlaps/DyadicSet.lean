import CutOverlaps.RadiusLimit
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Measurability is checked at countably many radii before
transport to the law of the output point. The final limit runs
over all positive radii. -/

noncomputable section
open Set MeasureTheory Filter Topology
namespace CutOverlaps.Ball
open Phase

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] (μ : Measure X) (D : ℝ)

def Dyadic (y : X) : Prop :=
  (∀ n, 0 < μ.real (Metric.ball y (period n))) ∧
  Tendsto (fun n : ℕ => bits (μ.real (Metric.ball y (period n))) / n) atTop (𝓝 D)

def Exact : Prop :=
  ∀ᵐ y ∂μ, Tendsto (fun r : ℝ => Real.log (μ.real (Metric.ball y r)) / Real.log r)
    (𝓝[>] 0) (𝓝 D)

variable [IsFiniteMeasure μ]

theorem exact_of_dyadic (d : 0 ≤ D) (h : ∀ᵐ y ∂μ, Dyadic μ D y) : Exact μ D := by
  filter_upwards [h] with y hy
  exact all_radii (F := fun r => μ.real (Metric.ball y r))
    (fun _ _ le => measureReal_mono (Metric.ball_subset_ball le)) hy.1 d hy.2

variable [BorelSpace X] [SecondCountableTopology X]

theorem measurable_mass (r : ℝ) : Measurable (fun y => μ.real (Metric.ball y r)) := by
  have m : MeasurableSet {z : X × X | dist z.2 z.1 < r} :=
    measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const
  exact (measurable_measure_prodMk_left (ν := μ) m).ennreal_toReal

theorem measurable_dyadic : MeasurableSet {y | Dyadic μ D y} := by
  change MeasurableSet ({y | ∀ n, 0 < μ.real (Metric.ball y (period n))} ∩
    {y | Tendsto (fun n : ℕ => bits (μ.real (Metric.ball y (period n))) / n) atTop (𝓝 D)})
  apply MeasurableSet.inter
  · rw [setOf_forall]
    exact MeasurableSet.iInter fun _ => measurableSet_lt measurable_const (measurable_mass μ _)
  apply measurableSet_tendsto (𝓝 D)
  intro n
  exact (((measurable_mass μ (period n)).log.neg).div_const _).div_const _

end CutOverlaps.Ball
