import Mathlib.MeasureTheory.Measure.Prod

/-! Tonelli transfers a pointwise smoothed Fourier estimate to a
genuine target measure. The integrating measure need not be atomic. -/
noncomputable section
namespace ConditionalPowers.SamplingTransfer

open MeasureTheory Set
open scoped ENNReal
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem lintegral_transfer (ω : Measure X) (ν : Measure Y) [SFinite ω] [SFinite ν]
    (F : X → ℝ≥0∞) (G : Y → ℝ≥0∞) (K : X → Y → ℝ≥0∞) (B : Y → ℝ≥0∞)
    (A : ℝ≥0∞) (hG : Measurable G) (hK : Measurable (Function.uncurry K))
    (hpoint : ∀ x, F x ≤ A*(∫⁻ y, K x y*G y ∂ν))
    (hkernel : ∀ y, (∫⁻ x, K x y ∂ω) ≤ B y) :
    (∫⁻ x,F x ∂ω) ≤ A*(∫⁻ y,B y*G y ∂ν) := by
  have hMeas : Measurable (Function.uncurry (fun x y => K x y*G y)) :=
    hK.mul (hG.comp measurable_snd)
  calc
    _ ≤ ∫⁻ x, A*(∫⁻ y,K x y*G y ∂ν) ∂ω := lintegral_mono hpoint
    _ = A*(∫⁻ x,∫⁻ y,K x y*G y ∂ν ∂ω) :=
      lintegral_const_mul _ (hMeas.lintegral_prod_right')
    _ = A*(∫⁻ y,∫⁻ x,K x y*G y ∂ω ∂ν) :=
      congrArg (fun z => A*z) (lintegral_lintegral_swap hMeas.aemeasurable)
    _ ≤ _ := by
      apply mul_le_mul_right
      apply lintegral_mono
      intro y
      have hM : Measurable (fun x => K x y) :=
        hK.comp (measurable_id.prodMk (measurable_const (a := y)))
      change (∫⁻ x, K x y * G y ∂ω) ≤ B y*G y
      rw [lintegral_mul_const _ hM]
      exact mul_le_mul_left (hkernel y) _

/-- A large frequency ball and its complement can be estimated with
different weights; the estimate keeps the full exterior term. -/
theorem split_energy (ν : Measure Y) (S : Set Y) (hS : MeasurableSet S)
    (B G : Y → ℝ≥0∞) (C : ℝ≥0∞) (hG : Measurable G)
    (hB : ∀ y ∈ S, B y ≤ C) :
    (∫⁻ y, B y*G y ∂ν) ≤ C*(∫⁻ y in S, G y ∂ν) +
      ∫⁻ y in Sᶜ, B y*G y ∂ν := by
  rw [← lintegral_add_compl _ hS]
  apply add_le_add_left
  rw [← lintegral_const_mul _ hG]
  apply setLIntegral_mono' hS
  exact fun y hy => mul_le_mul_left (hB y hy) _

end ConditionalPowers.SamplingTransfer
