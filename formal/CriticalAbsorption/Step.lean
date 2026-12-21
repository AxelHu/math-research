import CriticalAbsorption.TiltCost
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The one-step probability space

X is already measured in units in which the width of the interval
is π. The retention factor G can depend on X and on other marks.
-/

namespace CriticalAbsorption

open MeasureTheory Real Set Filter

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

structure Step (μ : Measure Ω) where
  X : Ω → ℝ
  G : Ω → ℝ
  mx : Measurable X
  mg : Measurable G
  mark : ∀ ω, G ω ∈ Icc (0 : ℝ) 1
  sq : Integrable (fun ω ↦ X ω ^ 2) μ
  center : ∫ ω, X ω ∂μ = 0

namespace Step

variable {μ : Measure Ω} (S : Step μ)

def second : ℝ := ∫ ω, S.X ω ^ 2 ∂μ
def third : ℝ := ∫ ω, thirdCost (S.X ω) ∂μ
def fourth : ℝ := ∫ ω, fourthGain (S.X ω) ∂μ
def loss : ℝ := ∫ ω, 1 - S.G ω ∂μ
def sine (t : ℝ) := ∫ ω, sinePart (S.G ω) t (S.X ω) ∂μ
def cosine (t : ℝ) := ∫ ω, cosinePart (S.G ω) t (S.X ω) ∂μ
def transfer (t y : ℝ) := ∫ ω, S.G ω * survivingWave t (y+S.X ω) ∂μ

theorem second_nonneg : 0 ≤ S.second := integral_nonneg (fun _ ↦ sq_nonneg _)

theorem third_nonneg : 0 ≤ S.third := integral_nonneg (fun _ ↦ (thirdCost_bounds _).1)

theorem fourth_nonneg : 0 ≤ S.fourth := integral_nonneg (fun _ ↦ (fourthGain_bounds _).1)

theorem loss_nonneg : 0 ≤ S.loss := integral_nonneg (fun w ↦ sub_nonneg.mpr (S.mark w).2)

theorem third_int : Integrable (fun ω ↦ thirdCost (S.X ω)) μ := by
  have hm : Measurable (fun ω ↦ thirdCost (S.X ω)) :=
    (S.mx.pow_const 2).mul ((continuous_abs.measurable.comp S.mx).min measurable_const)
  exact S.sq.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (thirdCost_bounds _).1]
    exact (thirdCost_bounds _).2)

theorem fourth_int : Integrable (fun ω ↦ fourthGain (S.X ω)) μ := by
  have hm : Measurable (fun ω ↦ fourthGain (S.X ω)) :=
    (S.mx.pow_const 2).mul (((continuous_abs.measurable.comp S.mx).min measurable_const).pow_const 2)
  exact S.sq.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (fourthGain_bounds _).1]
    exact (fourthGain_bounds _).2)

theorem sine_meas (t : ℝ) : Measurable (fun ω ↦ sinePart (S.G ω) t (S.X ω)) :=
  S.mg.mul (((measurable_const.mul S.mx).exp).mul
    (Measurable.ite (measurableSet_le (continuous_abs.measurable.comp S.mx) measurable_const) S.mx.sin measurable_const))

theorem cosine_meas (t : ℝ) : Measurable (fun ω ↦ cosinePart (S.G ω) t (S.X ω)) :=
  S.mg.mul (((measurable_const.mul S.mx).exp).mul
    (Measurable.ite (measurableSet_le (continuous_abs.measurable.comp S.mx) measurable_const) S.mx.cos measurable_const))

variable [IsProbabilityMeasure μ]

theorem step_int : Integrable S.X μ := by
  refine ((integrable_const (1 : ℝ)).add S.sq).mono' S.mx.aestronglyMeasurable ?_
  exact Eventually.of_forall fun ω ↦ by
    simp only [Pi.add_apply, Real.norm_eq_abs]
    nlinarith [sq_abs (S.X ω)]

theorem loss_int : Integrable (fun ω ↦ 1 - S.G ω) μ := by
  have hm := (measurable_const (a := (1 : ℝ))).sub S.mg
  refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  exact Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (S.mark _).2)]
    exact sub_le_self _ (S.mark _).1

theorem sine_int {t : ℝ} (ht : |t| ≤ 1/4) :
    Integrable (fun ω ↦ sinePart (S.G ω) t (S.X ω)) μ :=
  Integrable.of_bound (S.sine_meas t).aestronglyMeasurable (exp 1)
    (Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using sinePart_abs (S.mark ω) ht (S.X ω))

theorem cosine_int {t : ℝ} (ht : |t| ≤ 1/4) :
    Integrable (fun ω ↦ cosinePart (S.G ω) t (S.X ω)) μ :=
  Integrable.of_bound (S.cosine_meas t).aestronglyMeasurable (exp 1)
    (Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using cosinePart_abs (S.mark ω) ht (S.X ω))

theorem sine_continuous {a : ℝ} (ha : a ≤ 1/4) :
    ContinuousOn S.sine (Icc (-a) a) := by
  refine continuousOn_of_dominated (μ := μ)
    (F := fun t ω ↦ sinePart (S.G ω) t (S.X ω)) (bound := fun _ ↦ exp 1)
    (fun t _ ↦ (S.sine_meas t).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · intro t ht
    have hb := (abs_le.mpr ht).trans ha
    exact Eventually.of_forall fun ω ↦ by
      simpa only [Real.norm_eq_abs] using sinePart_abs (S.mark ω) hb (S.X ω)
  · refine Eventually.of_forall fun ω ↦ ?_
    unfold sinePart
    fun_prop

theorem transfer_int (t y : ℝ) :
    Integrable (fun ω ↦ S.G ω * survivingWave t (y+S.X ω)) μ := by
  have hz : Measurable (fun ω ↦ y + S.X ω) := measurable_const.add S.mx
  have hs : Measurable (fun ω ↦ S.G ω * survivingWave t (y+S.X ω)) :=
    S.mg.mul (Measurable.ite (hz measurableSet_Icc)
      (((measurable_const.mul hz).exp).mul hz.sin) measurable_const)
  refine Integrable.of_bound hs.aestronglyMeasurable (exp (|t| * π)) ?_
  refine Eventually.of_forall fun ω ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (S.mark ω).1]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (S.mark ω).2)
  unfold survivingWave
  split
  next hy =>
    rw [wave, abs_mul, abs_of_pos (exp_pos _)]
    apply le_trans (mul_le_of_le_one_right (exp_pos _).le (abs_sin_le_one _))
    apply exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) hy.1).trans
      (mul_le_mul_of_nonneg_left hy.2 (abs_nonneg _))
  next => rw [abs_zero]; exact (exp_pos _).le

theorem transfer_lower {t : ℝ} (ht : |t| ≤ 1/4) (hs : S.sine t = 0)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) π) :
    S.cosine t * wave t y ≤ S.transfer t y := by
  have h := integral_mono
    (((S.cosine_int ht).const_mul (wave t y)).add
      ((S.sine_int ht).const_mul (exp (t*y)*cos y)))
    (S.transfer_int t y) (fun ω ↦ killed_comparison (S.mark ω).1 hy _ _)
  simp only [Pi.add_apply] at h
  rw [integral_add ((S.cosine_int ht).const_mul _) ((S.sine_int ht).const_mul _),
    integral_const_mul, integral_const_mul, show (∫ ω, sinePart (S.G ω) t (S.X ω) ∂μ) = 0
      from hs, mul_zero, add_zero, mul_comm] at h
  exact h

end Step

end

end CriticalAbsorption
