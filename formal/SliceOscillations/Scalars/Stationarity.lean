import SliceOscillations.Scalars.Mixing

/-! A bounded nonnegative observable which decays on almost every
forward path vanishes under a stationary law. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Scalars.Stationarity

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Paths Tracks Stationary

variable {μ : Measure Space} [IsProbabilityMeasure μ]

theorem typical (a : Fixed μ) : ∀ᵐ p ∂μ, Mixing.typical p.1 := by
  have h : MeasurePreserving Prod.fst μ Stationary.base :=
    ⟨measurable_fst,Marginal.angular a⟩
  exact h.quasiMeasurePreserving.ae Mixing.typical_ae

theorem zero (a : Fixed μ) {g : Space → ℝ} (m : Measurable g)
    (b : ∀ p, g p ∈ Icc (0:ℝ) 1)
    (h : ∀ᵐ p ∂μ, Tendsto (fun n => g (move n p)) atTop (𝓝 0)) :
    ∀ᵐ p ∂μ, g p = 0 := by
  have upper (p : Space) : ‖g p‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (b p).1]
    exact (b p).2
  have i : Integrable g μ :=
    (integrable_const _).mono' m.aestronglyMeasurable (ae_of_all _ upper)
  have l : Tendsto (fun n => ∫ p, g (move n p) ∂μ) atTop (𝓝 (∫ _ : Space, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) ?_ (integrable_const _) ?_ h
    · exact fun n => (m.comp (continuous_move n).measurable).aestronglyMeasurable
    exact fun n => ae_of_all _ fun p => upper (move n p)
  rw [integral_zero] at l
  have e : (∫ p, g p ∂μ) = 0 := by
    refine tendsto_nhds_unique ?_ l
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (invariant a n m).symm)
  exact (integral_eq_zero_iff_of_nonneg (fun p => (b p).1) i).mp e

end SliceOscillations.Scalars.Stationarity
