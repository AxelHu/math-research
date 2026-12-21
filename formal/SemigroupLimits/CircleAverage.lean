import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Haar averages of continuous functions on the circle

The normalization is probability Haar measure on the circle of period one.
-/

namespace SemigroupLimits

noncomputable section

open AddCircle MeasureTheory
open scoped ComplexConjugate

abbrev Point := AddCircle (1 : ℝ)
abbrev Wave := C(Point, ℂ)
abbrev haar : Measure Point := haarAddCircle

def avg (f : Wave) : ℂ := ∫ x, f x ∂haar

theorem wave_integrable (f : Wave) : Integrable f haar :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem real_integrable {f : Point → ℝ} (hf : Continuous f) : Integrable f haar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

@[simp] theorem avg_zero : avg 0 = 0 := by simp [avg]

@[simp] theorem avg_one : avg 1 = 1 := by simp [avg]

@[simp] theorem avg_add (f g : Wave) : avg (f + g) = avg f + avg g :=
  integral_add (wave_integrable f) (wave_integrable g)

@[simp] theorem avg_sub (f g : Wave) : avg (f - g) = avg f - avg g :=
  integral_sub (wave_integrable f) (wave_integrable g)

@[simp] theorem avg_smul (c : ℂ) (f : Wave) : avg (c • f) = c * avg f :=
  integral_const_mul c f

@[simp] theorem avg_star (f : Wave) : avg (star f) = conj (avg f) :=
  integral_conj

theorem avg_re (f : Wave) : (avg f).re = ∫ x, (f x).re ∂haar :=
  (integral_re (wave_integrable f)).symm

theorem norm_avg_le (f : Wave) : ‖avg f‖ ≤ ‖f‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := haar) (f := f)
    (Filter.Eventually.of_forall f.norm_coe_le_norm)
  simpa [avg] using h

def avgCLM : Wave →L[ℂ] ℂ :=
  let L : Wave →ₗ[ℂ] ℂ := {
    toFun := avg
    map_add' := avg_add
    map_smul' := avg_smul
  }
  L.mkContinuous 1 fun f => by simpa using norm_avg_le f

@[simp] theorem avgCLM_apply (f : Wave) : avgCLM f = avg f := rfl

theorem avg_fourier (n : ℤ) : avg (fourier n) = if n = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := 1) n) 0
  by_cases hn : n = 0
  · subst n
    simp [avg]
  · simpa [fourierCoeff, avg, Pi.single_eq_of_ne (Ne.symm hn), hn] using h

theorem coeff_eq (f : Wave) (n : ℤ) :
    fourierCoeff f n = avg (fourier (-n) * f) := rfl

theorem star_fourier (n : ℤ) : star (fourier n : Wave) = fourier (-n) := by
  ext x
  exact fourier_neg.symm

theorem fourier_mul (m n : ℤ) : (fourier m : Wave) * fourier n = fourier (m + n) := by
  ext x
  exact fourier_add.symm

theorem char_zero : (fourier 0 : Wave) = 1 := by
  ext x
  exact fourier_zero

theorem normSq_mean (f : Wave) :
    avg (f * star f) = ((∫ x, ‖f x‖ ^ 2 ∂haar : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with x
  exact (Complex.mul_conj _).trans (congrArg Complex.ofReal (Complex.normSq_eq_norm_sq _))

end
end SemigroupLimits
