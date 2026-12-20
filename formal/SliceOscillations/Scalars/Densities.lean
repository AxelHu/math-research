import SliceOscillations.Scalars.Atoms

/-! A clipped Radon--Nikodym representative. The clipping gives pointwise
bounds even at exceptional points and preserves every set integral. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Scalars.Densities

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

def value (η : Measure ℝ) (z : ℝ) := min ((η.rnDeriv volume z).toReal) 1

variable {η : Measure ℝ}

theorem measurable (η : Measure ℝ) : Measurable (value η) :=
  (Measure.measurable_rnDeriv η volume).ennreal_toReal.min measurable_const

theorem bounds (η : Measure ℝ) (z : ℝ) : value η z ∈ Icc 0 1 :=
  ⟨le_min ENNReal.toReal_nonneg zero_le_one,min_le_right _ _⟩

theorem finite (η ν : Measure ℝ) [IsFiniteMeasure ν] : Integrable (value η) ν := by
  refine Integrable.mono' (integrable_const (1:ℝ)) (measurable η).aestronglyMeasurable ?_
  exact ae_of_all _ fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (bounds η z).1]
    exact (bounds η z).2

theorem same (h : η ≤ volume) : value η =ᵐ[volume]
    fun z => (η.rnDeriv volume z).toReal := by
  filter_upwards [Measure.rnDeriv_le_one_of_le h] with z hz
  have a := ENNReal.toReal_mono ENNReal.one_ne_top hz
  rw [ENNReal.toReal_one] at a
  exact min_eq_left a

variable [IsFiniteMeasure η]

theorem integrable (h : η ≤ volume) : Integrable (value η) volume := by
  have a : IntegrableOn (fun z => (η.rnDeriv volume z).toReal) univ volume :=
    Measure.integrableOn_toReal_rnDeriv (measure_ne_top η univ)
  exact (integrableOn_univ.mp a).congr (same h).symm

theorem on_set (h : η ≤ volume) (S : Set ℝ) :
    ∫ z in S, value η z = η.real S := by
  rw [integral_congr_ae (ae_restrict_of_ae (s := S) (same h))]
  exact Measure.setIntegral_toReal_rnDeriv (Measure.absolutelyContinuous_of_le h) S

theorem on_support (h : η ≤ volume) {S : Set ℝ}
    (a : ∀ᵐ z ∂η, z ∈ S) : ∫ z in S, value η z = η.real univ := by
  rw [on_set h,Measure.real,Measure.real]
  exact congrArg ENNReal.toReal (by
    simpa only [Measure.restrict_apply_univ] using
      congrArg (fun ν : Measure ℝ => ν univ) (Measure.restrict_eq_self_of_ae_mem a))

end SliceOscillations.Scalars.Densities
