import ConditionalPowers.TorusSeries
import ConditionalPowers.CoefficientIBP
import Mathlib.Algebra.Module.ZLattice.Summable

/-! The actual Euclidean lattice budgets used for summing all Fourier
modes, including the zero mode. -/
noncomputable section
namespace ConditionalPowers.LatticeModes
open Filter
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

theorem summable_lattice_budget (L : Submodule ℤ W) [DiscreteTopology L]
    (n : ℕ) (hn : Module.finrank ℤ L<n) (C : ℝ) (hC : 0≤C) :
    Summable (fun z : L => C / (1+‖z‖)^n) := by
  refine ((ZLattice.summable_norm_pow_inv L n hn).mul_left C).of_norm_bounded_eventually ?_
  filter_upwards [eventually_cofinite_ne (0:L)] with z hz
  have hpos : 0<‖z‖ := norm_pos_iff.mpr hz
  change |C / (1+‖z‖)^n| ≤ C * (‖z‖⁻¹)^n
  rw [abs_of_nonneg (by positivity),div_eq_mul_inv,inv_pow]
  exact mul_le_mul_of_nonneg_left
    (inv_anti₀ (pow_pos hpos n) (pow_le_pow_left₀ hpos.le (show ‖z‖≤1+‖z‖ by linarith) n)) hC

theorem summable_lattice_modes {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (L : Submodule ℤ W) [DiscreteTopology L] (n : ℕ) (hn : Module.finrank ℤ L<n)
    (C : ℝ) (hC : 0≤C) (a : L→E) (ha : ∀ z, ‖a z‖≤C/(1+‖z‖)^n) :
    Summable a :=
  (summable_lattice_budget L n hn C hC).of_norm_bounded ha

end ConditionalPowers.LatticeModes

namespace ConditionalPowers.LatticeModes

open CoefficientIBP
open scoped FourierTransform
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

/-- Genuine Euclidean Fourier coefficients of a Schwartz cutoff
are absolutely summable on the whole frequency lattice. -/
theorem schwartz_lattice_coefficients (g : SchwartzMap W ℂ)
    (L : Submodule ℤ W) [DiscreteTopology L] (n : ℕ) (hn : Module.finrank ℤ L<n) :
    Summable (fun z : L => 𝓕 (g : W→ℂ) (z:W)) := by
  let B := derivativeBudget g n
  have hB : 0≤B := Finset.sum_nonneg fun j _ => derivativeL1_nonneg g j
  refine summable_lattice_modes L n hn ((4:ℝ)^n*B) (by positivity) _ (fun z => ?_)
  simpa only [B,div_mul_eq_mul_div] using fourier_coefficient_bound g n (z:W)

end ConditionalPowers.LatticeModes
