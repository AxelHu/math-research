import SliceOscillations.Averages.FiniteKernel
import SliceOscillations.Averages.Decay

/-! Summable angular square norms for windows whose widths are bounded
by a fixed multiple of the current contraction scale. -/
noncomputable section
set_option maxHeartbeats 340000
namespace SliceOscillations.Averages.Windows

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open GPRecurrentDensity

open Majorant AveragedEnergy Centred Regularized FiniteKernel Projection Shells

theorem integrable_smooth {w : Stream → ℝ} (m : BoundedWeight w) {d : ℝ} (hd : 0 < d) :
    Integrable (smooth w d) (p.prod p) := by
  refine (pair_integrable m hd).integral_prod_right.congr (ae_of_all _ fun z => ?_)
  simp_rw [pair_eq]
  rw [integral_mul_const]
  rfl

def error (h : Stream → ℝ) (n : ℕ) (d : ℝ) (a : Stream × Stream) :=
  smooth (suffix n h) d a - Energy.integrand n h a

theorem section_bound {h : Stream → ℝ} (m : Mark h)
    {n : ℕ} {d c : ℝ} (hd : 0 < d) (hc : 0 ≤ c) (small : d ≤ c * radius n) (y : Stream) :
    ‖∫ x, error h n d (x,y) ∂p‖ ≤ factor c * (9 * ratio^n) := by
  have a : ∀ᵐ x ∂p, x ≠ y := ae_iff.mpr (by simpa using Diffuse.point y)
  have cmp : ∀ᵐ x ∂p, ‖error h n d (x,y)‖ ≤ factor c * potential n y x := by
    filter_upwards [a] with x hx
    dsimp only [error,smooth,Energy.integrand]
    rw [mul_assoc (Cancellation.kernel x y),← sub_mul,Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (product (from_mark m n) _ _)).trans
      (FiniteKernel.section_bound hd hc small hx)
  have b := norm_integral_le_of_norm_le ((integrable_potential n y).const_mul (factor c)) cmp
  rw [integral_const_mul,integral_potential] at b
  exact b.trans (mul_le_mul_of_nonneg_left (Shells.bound n) (pos hc).le)

theorem integrated {h : Stream → ℝ} (m : Mark h)
    {n : ℕ} {d c : ℝ} (hd : 0 < d) (hc : 0 ≤ c) (small : d ≤ c * radius n) :
    (∫ z, densityAt (suffix n h) d z ^ 2 ∂Decay.plane) ≤
      (9 * (1 + factor c)) * ratio^n := by
  have i := integrable_smooth (from_mark m n) hd
  have j := Energy.joint m n
  have ij : Integrable (error h n d) (p.prod p) := i.sub j
  have a := norm_integral_le_of_norm_le_const
    (μ := p) (f := fun y => ∫ x, error h n d (x,y) ∂p)
    (ae_of_all _ (section_bound m hd hc small))
  rw [← integral_prod_symm _ ij,Real.norm_eq_abs] at a
  have b := (le_abs_self _).trans a
  unfold error at b
  rw [integral_sub i j] at b
  have u := (le_abs_self _).trans (Energy.signed m n)
  rw [(Regularized.integrated (from_mark m n) hd).2]
  simp only [probReal_univ,mul_one] at b
  linarith

theorem vanishing {h : Stream → ℝ} (m : Mark h) {c : ℝ} (hc : 0 ≤ c)
    {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (small : ∀ n, d n ≤ c * radius n) :
    ∀ᵐ z ∂Decay.plane, Tendsto
      (fun n => densityAt (suffix n h) (d n) z) atTop (𝓝 0) := by
  have pos := FiniteKernel.pos hc
  refine Decay.series (fun n => measurable_density (from_mark m n) (d n))
    (by positivity : 0 ≤ 9 * (1 + factor c)) (fun n => ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal
    (density_integrable (from_mark m n) (hd n)) (ae_of_all _ fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (integrated m (hd n) hc (small n))

end SliceOscillations.Averages.Windows
