import ConditionalPowers.GPRecurrentDensity
import ConditionalPowers.GPExceptionalDirections

/-! Lebesgue measure restricted to the whole projected set is
equivalent to the projected Bernoulli measure for almost every angle. -/

noncomputable section
namespace ConditionalPowers.GPLengthEquivalence

open Set Filter MeasureTheory GaussianPins
open GPWords GPExceptionalDirections GPExceptionalTopology GPScalarSlices OriginalSharpGP
open GPRotationRecurrence OriginalGPDarkLaw

/-- Positive projected length and mutual absolute continuity on that
whole image. The exact slice conclusions now hold for restricted
Lebesgue measure. -/
def full (v : Circle) : Prop :=
  0 < volume (N v) ∧ sigma v ≪ volume.restrict (N v) ∧
  volume.restrict (N v) ≪ sigma v ∧
  ∀ᵐ y ∂volume.restrict (N v), exactSlice v y

theorem of_frequent {v : Circle} (reg : regular v) (freq : frequent v) : full v := by
  have direct := reg.1.restrict (N v)
  rw [Measure.restrict_eq_self_of_ae_mem (SharpLocalClock.carried v).2] at direct
  have reverse := GPRecurrentDensity.transfer freq
  exact ⟨reg.2.1,direct,reverse,reg.2.2.2.1.filter_mono reverse.ae_le⟩

theorem directions : ∀ᵐ θ : ℝ, full (Circle.exp θ) := by
  filter_upwards [angular.2,frequent_of_nonsingular] with θ reg h
  exact of_frequent reg (h (fun singular => inclusion_singular singular reg))

theorem all_tails : ∀ᵐ θ : ℝ, ∀ n, full (Circle.exp θ * spin n) := by
  rw [ae_all_iff]
  intro n
  let α := Complex.arg (spin n : ℂ)
  have period : Circle.exp α = spin n := Circle.exp_arg _
  have h := (measurePreserving_add_right volume α).quasiMeasurePreserving.ae directions
  filter_upwards [h] with θ hθ
  change full (Circle.exp (θ + α)) at hθ
  rwa [Circle.exp_add,period] at hθ

end ConditionalPowers.GPLengthEquivalence
