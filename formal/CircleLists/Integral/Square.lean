import Mathlib.MeasureTheory.Integral.Prod
import CircleLists.TreeSpectrum

/-! Measurable representatives with integrable squares on arbitrary finite measures. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace CircleLists.Integral

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def energy (μ : Measure X) (f : X → ℂ) : ℝ := ∫ x, ‖f x‖ ^ 2 ∂μ

theorem energy_nonneg (μ : Measure X) (f : X → ℂ) : 0 ≤ energy μ f :=
  integral_nonneg fun _ => sq_nonneg _

structure Square (μ : Measure X) (f : X → ℂ) : Prop where
  meas : Measurable f
  sq : Integrable (fun x => ‖f x‖ ^ 2) μ

variable {μ : Measure X} {ν : Measure Y} {f g : X → ℂ}

theorem Square.cross (hf : Square μ f) (hg : Square μ g) :
    Integrable (fun x => f x * conj (g x)) μ := by
  refine (hf.sq.add hg.sq).mono'
    (hf.meas.mul (Complex.continuous_conj.measurable.comp hg.meas)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [norm_mul, Complex.norm_conj]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖), sq_nonneg ‖f x‖, sq_nonneg ‖g x‖]

theorem Square.scale (hf : Square μ f) (c : ℝ) :
    Square μ (fun x => (c : ℂ) * f x) := by
  refine ⟨hf.meas.const_mul _, ?_⟩
  simp only [norm_mul, mul_pow]
  exact hf.sq.const_mul _

theorem Square.integrable [IsFiniteMeasure μ] (hf : Square μ f) : Integrable f μ := by
  refine (hf.sq.add (integrable_const (1 : ℝ))).mono' hf.meas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖f x‖ - 1), sq_nonneg ‖f x‖]

theorem Square.bounded_mul (hf : Square μ f) (hg : Measurable g)
    (h : ∀ x, ‖g x‖ ≤ 1) : Square μ (fun x => g x * f x) := by
  have hm := hg.mul hf.meas
  refine ⟨hm, hf.sq.mono' (hm.norm.pow_const (2 : ℕ)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖g x * f x‖), norm_mul]
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_le_of_le_one_left (norm_nonneg _) (h x)) 2

theorem Square.prod {g : Y → ℂ} (hf : Square μ f) (hg : Square ν g) :
    Square (μ.prod ν) (fun z => f z.1 * g z.2) := by
  refine ⟨(hf.meas.comp measurable_fst).mul (hg.meas.comp measurable_snd), ?_⟩
  simp only [norm_mul, mul_pow]
  exact hf.sq.mul_prod hg.sq

theorem Square.re_cross (hf : Square μ f) (hg : Square μ g) :
    Integrable (fun x => (f x * conj (g x)).re) μ := (hf.cross hg).re

theorem Square.test {I : Type*} {P : I → X × Y → ℂ} {f : I → X → ℂ} {g : I → Y → ℂ}
    (i : I) (hf : Square μ (f i)) (hg : Square ν (g i))
    (hP : Measurable (P i)) (hp : ∀ z, ‖P i z‖ = 1) :
    Square (μ.prod ν) (CircleLists.test P f g i) := by
  unfold CircleLists.test
  simp only [mul_assoc]
  exact (hf.prod hg).bounded_mul hP fun z => (hp z).le

end CircleLists.Integral
