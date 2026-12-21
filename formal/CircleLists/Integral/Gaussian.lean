import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod

/-! Gaussian testing of a complex amplitude with a real phase.
Here angular frequencies absorb the conventional factor of 2π. -/
noncomputable section
open MeasureTheory Real
namespace CircleLists.Integral

def wave (s d : ℝ) : ℂ := Complex.exp (↑(s * d) * Complex.I)
def bell (x : ℝ) : ℝ := Real.exp (-π * x ^ 2)
def dualBell (x : ℝ) : ℝ := Real.exp (-(x ^ 2) / (4 * π))

theorem bell_pos (x : ℝ) : 0 < bell x := Real.exp_pos _
theorem dual_pos (x : ℝ) : 0 < dualBell x := Real.exp_pos _

theorem dual_le_one (x : ℝ) : dualBell x ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x))
    (by positivity))

theorem wave_norm (s d : ℝ) : ‖wave s d‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem wave_shift (u H d t : ℝ) : wave (u + H * t) d =
    wave u d * Complex.exp (Complex.I * ↑(H * d) * t) := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem bell_fourier (x : ℝ) :
    (∫ t : ℝ, Complex.exp (Complex.I * x * t) * (bell t : ℂ)) = (dualBell x : ℂ) := by
  have he (t : ℝ) : (bell t : ℂ) = Complex.exp (- (π : ℂ) * t ^ 2) := by
    unfold bell
    rw [Complex.ofReal_exp]
    push_cast
    rfl
  simp_rw [he]
  rw [fourierIntegral_gaussian (show 0 < (π : ℂ).re by simpa using pi_pos),
    div_self (Complex.ofReal_ne_zero.mpr pi_ne_zero), Complex.one_cpow, one_mul]
  unfold dualBell
  rw [Complex.ofReal_exp]
  push_cast
  rfl

theorem bell_wave (u H d : ℝ) (a : ℂ) :
    (∫ t : ℝ, (bell t : ℂ) * (a * wave (u + H * t) d)) =
      a * wave u d * (dualBell (H * d) : ℂ) := by
  rw [← bell_fourier]
  apply Eq.trans _ (MeasureTheory.integral_const_mul (μ := volume) (a * wave u d)
    (fun t : ℝ => Complex.exp (Complex.I * ↑(H * d) * ↑t) * (bell t : ℂ)))
  apply integral_congr_ae
  filter_upwards with t
  rw [wave_shift]
  ring

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  {A : X → ℂ} {D : X → ℝ}

def cycle (μ : Measure X) (A : X → ℂ) (D : X → ℝ) (s : ℝ) : ℂ :=
  ∫ x, A x * wave s (D x) ∂μ

def averageCycle (μ : Measure X) (A : X → ℂ) (D : X → ℝ) (u H : ℝ) : ℂ :=
  ∫ t : ℝ, (bell t : ℂ) * cycle μ A D (u + H * t)

omit [SFinite μ] in
theorem cycle_interchange (hA : Measurable A) (hAi : Integrable A μ)
    (hD : Measurable D) (u H : ℝ) :
    Integrable (fun z : ℝ × X => (bell z.1 : ℂ) *
      (A z.2 * wave (u + H * z.1) (D z.2))) (volume.prod μ) := by
  have hb : Integrable bell volume := integrable_exp_neg_mul_sq pi_pos
  apply (hb.mul_prod hAi.norm).mono'
  · apply Measurable.aestronglyMeasurable
    unfold wave bell
    fun_prop
  filter_upwards with z
  rw [norm_mul, norm_mul, wave_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (bell_pos _)]

theorem cycle_dual (hA : Measurable A) (hAi : Integrable A μ)
    (hD : Measurable D) (u H : ℝ) :
    averageCycle μ A D u H =
      ∫ x, A x * wave u (D x) * (dualBell (H * D x) : ℂ) ∂μ := by
  let f := fun (t : ℝ) (x : X) => (bell t : ℂ) * (A x * wave (u + H * t) (D x))
  refine Eq.trans ?_ ((integral_integral_swap (f := f) (cycle_interchange hA hAi hD u H)).trans ?_)
  · apply integral_congr_ae
    filter_upwards with t
    exact (MeasureTheory.integral_const_mul (μ := μ) (bell t : ℂ)
      (fun x => A x * wave (u + H * t) (D x))).symm
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => bell_wave u H (D x) (A x))

end CircleLists.Integral
