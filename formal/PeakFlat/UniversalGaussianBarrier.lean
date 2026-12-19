import PeakFlat.PolynomialBarrierTails
import Mathlib.Tactic

/-! Choose the spatial radius and constants before the array size or
the distribution of a particular admissible random translation. -/
noncomputable section
namespace PeakFlat.UniversalGaussianBarrier
open MeasureTheory Measure Metric Set PolynomialBarrierTails

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [MeasurableSpace W] [BorelSpace W]

def GaussianTail (μ : Measure W) (C c : ℝ) : Prop :=
  ∀ t,0≤t → μ.real {z : W | t≤‖z‖} ≤ C*Real.exp (-c*t^2)

theorem universal_shift_barrier (k d : ℕ) {ρ C c : ℝ}
    (hρ : 0<ρ) (hC : 0≤C) (hc : 0<c) (hsmall : (ρ^d)⁻¹*(4*ρ)^k≤1/8) :
    ∃ R≥1,∃ B>0,∀ (μ : Measure W) [IsProbabilityMeasure μ],GaussianTail μ C c → ∀ y,
      (ρ^d)⁻¹*(∫ z,weight k (ρ⁻¹ • (y-z)) ∂μ) ≤ B*weight k y ∧
      (R<‖y‖ → (ρ^d)⁻¹*(∫ z,weight k (ρ⁻¹ • (y-z)) ∂μ) ≤ weight k y/4) := by
  let A := {μ : Measure W // IsProbabilityMeasure μ ∧ GaussianTail μ C c}
  letI (x : A) : IsProbabilityMeasure x.1 := x.2.1
  obtain ⟨R,hR,B,hB,H⟩ := uniform_barrier_for_gaussian_shifts
    (fun x : A=>x.1) k d hρ hC hc hsmall (fun x=>x.2.2)
  exact ⟨R,hR,B,hB,fun μ inst ht y=>H ⟨μ,inst,ht⟩ y⟩

omit [NormedSpace ℝ W] [BorelSpace W] in
theorem universal_initial_ball (k : ℕ) {C c : ℝ} (hC : 0≤C) (hc : 0<c) :
    ∃ B>0,∀ (μ : Measure W) [IsProbabilityMeasure μ],GaussianTail μ C c → ∀ y,
     μ.real (closedBall y 1) ≤ B*weight k y := by
  let A := {μ : Measure W // IsProbabilityMeasure μ ∧ GaussianTail μ C c}
  letI (x : A) : IsProbabilityMeasure x.1 := x.2.1
  obtain ⟨B,hB,H⟩ := unit_ball_upper_by_weight (fun x : A=>x.1) k hC hc (fun x=>x.2.2)
  exact ⟨B,hB,fun μ inst ht y=>H ⟨μ,inst,ht⟩ y⟩

#print axioms universal_shift_barrier
#print axioms universal_initial_ball
end PeakFlat.UniversalGaussianBarrier
