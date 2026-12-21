import BarrierFronts.Sine
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Functions supported on one interval

Only functions with values in [0,1] are needed to study the killed
walk. The support and range bounds give all integrability assertions.
-/

namespace BarrierFronts

open Real MeasureTheory Set Filter

noncomputable section

structure Test (W : ℝ) where
  f : ℝ → ℝ
  measurable : Measurable f
  bounds : ∀ x, f x ∈ Icc (0:ℝ) 1
  outside : ∀ x, x ∉ Icc (0:ℝ) W → f x = 0

namespace Test

variable {W : ℝ} (F : Test W)

def energy := ∫ x, F.f x ^ 2

def correlation (d : ℝ) := ∫ x, F.f x * F.f (x+d)

theorem nonneg : 0 ≤ F.energy := integral_nonneg (fun _ ↦ sq_nonneg _)

theorem integrable_bound {f : ℝ → ℝ} (hm : Measurable f)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ F.f x) : Integrable f := by
  have hi : Integrable (indicator (Icc 0 W) (fun _ ↦ (1:ℝ))) :=
    (integrableOn_const (s := Icc 0 W) (μ := volume) (C := (1:ℝ))
      (by rw [Real.volume_Icc]; finiteness)).integrable_indicator
      measurableSet_Icc
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]
  by_cases h : x ∈ Icc 0 W
  · rw [indicator_of_mem h]
    exact (hb x).2.trans (F.bounds x).2
  · rw [indicator_of_notMem h]
    exact (hb x).2.trans_eq (F.outside x h)

theorem integrable : Integrable F.f :=
  F.integrable_bound F.measurable (fun x ↦ ⟨(F.bounds x).1,le_rfl⟩)

theorem integrable_sq : Integrable (fun x ↦ F.f x ^ 2) := by
  apply F.integrable_bound (F.measurable.pow_const 2)
  intro x
  refine ⟨sq_nonneg _,?_⟩
  rw [sq]
  exact mul_le_of_le_one_right (F.bounds x).1 (F.bounds x).2

theorem integrable_shift (a : ℝ) : Integrable (fun x ↦ F.f (x+a)) :=
  (measurePreserving_add_right volume a).integrable_comp_of_integrable F.integrable

theorem integrable_product (d : ℝ) : Integrable (fun x ↦ F.f x * F.f (x+d)) := by
  apply F.integrable_bound (F.measurable.mul
    (F.measurable.comp (measurable_id.add measurable_const)))
  exact fun x ↦ ⟨mul_nonneg (F.bounds _).1 (F.bounds _).1,
    mul_le_of_le_one_right (F.bounds _).1 (F.bounds _).2⟩

theorem shift_identity (u v : ℝ) :
    (∫ x, F.f (x+u) * F.f (x+v)) = F.correlation (v-u) := by
  have he := integral_add_right_eq_self (μ := volume)
    (fun x ↦ F.f x * F.f (x+(v-u))) u
  simp only [show ∀ x : ℝ, x+u+(v-u)=x+v from fun x ↦ by ring] at he
  exact he

end Test

end

end BarrierFronts
