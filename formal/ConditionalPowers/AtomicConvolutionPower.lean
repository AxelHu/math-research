import ConditionalPowers.PowerExpansion
import ConditionalPowers.DyadicEnergy
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Tactic

/-! From tuple measures to actual iterated additive convolution. -/
noncomputable section
namespace ConditionalPowers.CellPower
open MeasureTheory DyadicEnergy PowerExpansion
open scoped ENNReal
variable {W V : Type*} [Fintype W] [MeasurableSpace V]

section Integrals
variable [MeasurableSingletonClass V]

theorem atomic_integral (p : W → ℝ≥0∞) (Z : W → V) (f : V → ℝ≥0∞) :
    ∫⁻ x, f x ∂atomic p Z = ∑ w, p w * f (Z w) := by
  simp only [atomic, lintegral_finset_sum_measure, lintegral_smul_measure,
    lintegral_dirac, smul_eq_mul]

omit [MeasurableSingletonClass V] in
theorem atomic_finite (p : W → ℝ) (Z : W → V) :
    IsFiniteMeasure (atomic (fun w => ENNReal.ofReal (p w)) Z) := by
  constructor
  simp only [atomic, Measure.finset_sum_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  exact ENNReal.sum_lt_top.mpr fun i _ => ENNReal.ofReal_lt_top

end Integrals

variable [AddCommMonoid V]

def convolutionPower (μ : Measure V) : ℕ → Measure V
  | 0 => Measure.dirac 0
  | n+1 => μ ∗ convolutionPower μ n

variable [MeasurableSingletonClass V] [MeasurableAdd₂ V]

/-- Independent finite labels, including ties, give exactly the
iterated convolution of the single-copy subprobability law. -/
theorem atomic_power (p : W → ℝ) (hp : ∀ w, 0 ≤ p w) (Z : W → V) (n : ℕ) :
    convolutionPower (atomic (fun w => ENNReal.ofReal (p w)) Z) n =
    atomic (fun v : Fin n → W => ENNReal.ofReal (powerWeight p v)) (powerPosition Z) := by
  induction n with
  | zero =>
    refine Measure.ext_of_lintegral _ fun f _ => ?_
    rw [convolutionPower, lintegral_dirac, atomic_integral]
    simp [powerWeight, powerPosition]
  | succ n ih =>
    rw [convolutionPower, ih]
    haveI : IsFiniteMeasure (atomic (fun v : Fin n → W => ENNReal.ofReal (powerWeight p v))
        (powerPosition Z)) := atomic_finite _ _
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [Measure.lintegral_conv hf, atomic_integral, atomic_integral,
      ← (Fin.consEquiv (n:=n) (fun _ => W)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [atomic_integral, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [powerWeight, powerPosition, Fin.prod_univ_succ, Fin.sum_univ_succ,
      Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, ENNReal.ofReal_mul (hp w), mul_assoc]

#print axioms atomic_power
end ConditionalPowers.CellPower
