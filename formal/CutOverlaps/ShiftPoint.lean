import CutOverlaps.ShiftAnchor

/-! Use two unnormalised draws from a node. This
eliminates divisions by event probabilities in the
distance estimates up to the final threshold bound. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Dictionary.Narrow

variable {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]

def spread (μ : Measure Ω) (C : Set Ω) (X : Ω → E) :=
  ∫ x in C, ∫ y in C, dist (X x) (X y) ∂μ ∂μ

theorem spread_nn (μ : Measure Ω) (C : Set Ω) (X : Ω → E) : 0 ≤ spread μ C X :=
  integral_nonneg fun _ => integral_nonneg fun _ => dist_nonneg

variable [MeasurableSingletonClass Ω] [Finite Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (C : Set Ω) (X : Ω → E)

theorem compare (a : ℝ) (g : Ω → ℝ)
    (h : ∀ x ∈ C, ∀ y ∈ C, a*dist (X x) (X y) ≤ g x + g y) :
    a*spread μ C X ≤ 2*μ.real C*(∫ x in C, g x ∂μ) := by
  have meas := (Set.toFinite C).measurableSet
  rw [spread,←integral_const_mul]
  have bound : (∫ x in C, a*(∫ y in C, dist (X x) (X y) ∂μ) ∂μ) ≤
      ∫ x in C, (μ.real C * g x + ∫ y in C, g y ∂μ) ∂μ := by
    apply setIntegral_mono_on Integrable.of_finite Integrable.of_finite meas
    intro x hx
    rw [←integral_const_mul,←smul_eq_mul,←setIntegral_const,
      ←integral_add Integrable.of_finite Integrable.of_finite]
    exact setIntegral_mono_on Integrable.of_finite Integrable.of_finite meas (h x hx)
  refine bound.trans_eq ?_
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const_mul,
    setIntegral_const,smul_eq_mul]
  ring

end CutOverlaps.Dictionary.Narrow
