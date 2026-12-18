import ConditionalPowers.QuadraticKernel
import ConditionalPowers.MeasureOperator
import ConditionalPowers.PowerExpansion

/-! The exact link from the power of a weighted Fourier amplitude
to the positive pair energy of the sum of independent copies. -/
noncomputable section
namespace ConditionalPowers.FourierPowerEnergy

open MeasureTheory
open scoped ComplexConjugate
open ConditionalPowers.PowerExpansion ConditionalPowers.QuadraticKernel

variable {I Y G : Type*} [Fintype I] [MeasurableSpace Y] [AddCommMonoid G]

/-- The powered Fourier amplitude is controlled by the pair energy
of the unweighted original copies. This is the estimate to which
the positive majorant and ball-count bound are applied. -/
theorem character_power_energy (ν : Measure Y) (χ : Y → Multiplicative G →* ℂ)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (f : I → ℂ) (hf : ∀ i, ‖f i‖≤1)
    (Z : I → G) (n : ℕ) (B : G → G → ℝ) (hB0 : ∀ u v, 0 ≤ B u v)
    (hInt : ∀ u v, Integrable (fun y => χ y (Multiplicative.ofAdd u)*
      conj (χ y (Multiplicative.ofAdd v))) ν)
    (hB : ∀ u v, ‖∫ y, χ y (Multiplicative.ofAdd u)*conj (χ y (Multiplicative.ofAdd v)) ∂ν‖
      ≤ B u v) :
    (∫ y, ‖(∑ i, (p i : ℂ)*f i*χ y (Multiplicative.ofAdd (Z i)))^n‖^2 ∂ν) ≤
      ∑ v : Fin n → I, ∑ w : Fin n → I,
        powerWeight p v*powerWeight p w*B (powerPosition Z v) (powerPosition Z w) := by
  let U (v : Fin n → I) (y : Y) := χ y (Multiplicative.ofAdd (powerPosition Z v))
  have Eq : (fun y => ‖(∑ i, (p i : ℂ)*f i*χ y (Multiplicative.ofAdd (Z i)))^n‖^2) =
      (fun y => ‖∑ v : Fin n → I, powerAmplitude p f v*U v y‖^2) := by
    funext y
    rw [character_power (χ y) p f Z n]
  rw [Eq]
  refine (quadratic_integral_le_pair_energy ν U (powerAmplitude p f)
      (fun v w => B (powerPosition Z v) (powerPosition Z w))
      (fun v w => hInt _ _) (fun v w => hB _ _)).trans ?_
  apply Finset.sum_le_sum
  intro v _
  apply Finset.sum_le_sum
  intro w _
  apply mul_le_mul_of_nonneg_right _ (hB0 _ _)
  exact mul_le_mul (norm_powerAmplitude_le p f hp hf v) (norm_powerAmplitude_le p f hp hf w)
    (norm_nonneg _) (Finset.prod_nonneg fun i _ => hp (v i))

end ConditionalPowers.FourierPowerEnergy
