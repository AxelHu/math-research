import SliceOscillations.Averages.Cancellation
import SliceOscillations.Averages.Centred

/-! Signed potential and Riesz energy for the actual Gaussian digit law.
We bound the potential uniformly at every address, before integrating again. -/
noncomputable section
set_option maxHeartbeats 340000
namespace SliceOscillations.Averages.Energy

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open GPRecurrentDensity

open Shells Majorant Cancellation Centred

theorem measurable_kernel : Measurable (fun z : Stream × Stream => kernel z.1 z.2) :=
  ((tiny.code_continuous.measurable.comp measurable_fst).dist
    (tiny.code_continuous.measurable.comp measurable_snd)).inv

theorem bound_kernel (x y : Stream) : ‖kernel x y‖ ≤ potential 0 y x := by
  have e : addr 0 x = addr 0 y := Subsingleton.elim _ _
  simpa only [Real.norm_eq_abs,correction,constant,if_pos e,sub_zero] using pointwise 0 x y

theorem integrable_section (y : Stream) : Integrable (fun x => kernel x y) p := by
  refine (integrable_potential 0 y).mono' ?_ (ae_of_all _ fun x => bound_kernel x y)
  exact (measurable_kernel.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable

theorem integrable_kernel : Integrable (fun z : Stream × Stream => kernel z.1 z.2) (p.prod p) := by
  rw [integrable_prod_iff' measurable_kernel.aestronglyMeasurable]
  refine ⟨ae_of_all _ integrable_section, (integrable_const (9:ℝ)).mono' ?_ ?_⟩
  · exact measurable_kernel.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
  refine ae_of_all _ fun y => ?_
  have a := norm_integral_le_of_norm_le (f := fun x => ‖kernel x y‖)
    (integrable_potential 0 y) (ae_of_all _ fun x => by
      rw [norm_norm]
      exact bound_kernel x y)
  rw [integral_potential] at a
  simpa only [pow_zero,mul_one] using a.trans (Shells.bound 0)

theorem weighted {h : Stream → ℝ} (m : Mark h) (n : ℕ) (y : Stream) :
    Integrable (fun x => kernel x y * suffix n h x) p := by
  refine (integrable_section y).mono ?_ (ae_of_all _ fun x => ?_)
  · exact ((integrable_section y).aestronglyMeasurable.mul
      (Centred.integrable m n).aestronglyMeasurable)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact m.2.1 _)

theorem uniform {h : Stream → ℝ} (m : Mark h) (n : ℕ) (y : Stream) :
    |∫ x, kernel x y * suffix n h x ∂p| ≤ 9 * ratio^n := by
  obtain ⟨i,z⟩ := prefix_integral m (fun w : Word n => constant w y)
  change Integrable (fun x => correction n x y * suffix n h x) p at i
  change (∫ x, correction n x y * suffix n h x ∂p) = 0 at z
  have a := norm_integral_le_of_norm_le
    (f := fun x => kernel x y * suffix n h x - correction n x y * suffix n h x)
    (integrable_potential n y) (ae_of_all _ fun x => by
      dsimp only
      rw [← sub_mul,Real.norm_eq_abs,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (m.2.1 _)).trans (pointwise n x y))
  rw [integral_sub (weighted m n y) i,z,sub_zero,Real.norm_eq_abs,integral_potential] at a
  exact a.trans (Shells.bound _)

def integrand (n : ℕ) (h : Stream → ℝ) (z : Stream × Stream) :=
  kernel z.1 z.2 * suffix n h z.1 * suffix n h z.2

theorem joint {h : Stream → ℝ} (m : Mark h) (n : ℕ) :
    Integrable (integrand n h) (p.prod p) := by
  have mh : Measurable (suffix n h) := m.1.comp (GPProjectedCylinders.drop_meas n)
  refine integrable_kernel.mono ?_ (ae_of_all _ fun z => ?_)
  · exact ((measurable_kernel.mul (mh.comp measurable_fst)).mul
      (mh.comp measurable_snd)).aestronglyMeasurable
  rw [integrand,norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (by positivity) (m.2.1 _)).trans
    (mul_le_of_le_one_right (by positivity) (m.2.1 _))

theorem signed {h : Stream → ℝ} (m : Mark h) (n : ℕ) :
    |∫ z, integrand n h z ∂p.prod p| ≤ 9 * ratio^n := by
  rw [integral_prod_symm _ (joint m n),← Real.norm_eq_abs]
  have a := norm_integral_le_of_norm_le_const
    (f := fun y => ∫ x, integrand n h (x,y) ∂p)
    (μ := p) (C := 9 * ratio^n) (ae_of_all _ fun y => by
      dsimp only [integrand]
      rw [integral_mul_const,Real.norm_eq_abs,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (m.2.1 _)).trans (uniform m n y))
  simpa using a

end SliceOscillations.Averages.Energy
