import TerminalDensity.LocalAdd.Limit

/-! Express the triangle penalty as the integral of a nonnegative kernel on the plane. -/

open MeasureTheory Set
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard

variable {A B m : ℝ → ℝ} {r : ℝ}

def tri : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ z.1 < z.2 ∧ z.2 < 1}

theorem measurableSet_tri : MeasurableSet tri :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const))

def avg (A B m : ℝ → ℝ) (r : ℝ) (z : ℝ × ℝ) : ℝ :=
  if r ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 + r/2 ≤ 1 then
    triple (pre A z.1 r) (mid m z.2 r) (post B (2*z.2-z.1) r)
  else 0

theorem avg_nn (hA : Profile A) (hB : Profile B) (hm : Profile m)
    (r : ℝ) (z : ℝ × ℝ) : 0 ≤ avg A B m r z := by
  unfold avg
  split
  · exact triple_nn (pre_band hA _ _) (mid_band hm _ _) (post_profile hB _ _)
  · exact le_rfl

namespace Average

def square : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

theorem square_mass : (volume.prod volume) square = 1 := by
  rw [square, Measure.prod_prod, Real.volume_Icc]
  simp

def region : Set (ℝ × ℝ) := {z | z.2 ∈ Icc (0 : ℝ) 1 ∧ z.1 ∈ Icc (0 : ℝ) z.2}

theorem measurableSet_region : MeasurableSet region :=
  (measurableSet_Icc.preimage measurable_snd).inter
    ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_snd))

def kernel (A B m : ℝ → ℝ) : ℝ × ℝ → ℝ :=
  region.indicator (fun z => A z.1 * m z.2 * (1 - B (2*z.2-z.1)))

theorem kernel_meas (hA : Profile A) (hB : Profile B) (hm : Profile m) :
    Measurable (kernel A B m) := by
  have harg : Measurable (fun z : ℝ × ℝ => 2*z.2-z.1) := by fun_prop
  exact (((hA.meas.comp measurable_fst).mul (hm.meas.comp measurable_snd)).mul
    (hB.om.meas.comp harg)).indicator measurableSet_region

theorem kernel_nn (hA : Profile A) (hB : Profile B) (hm : Profile m)
    (z : ℝ × ℝ) : 0 ≤ kernel A B m z :=
  indicator_nonneg (fun _ _ =>
    mul_nonneg (mul_nonneg (hA.nn _) (hm.nn _)) (hB.om.nn _)) z

theorem kernel_bound (hA : Profile A) (hB : Profile B) (hm : Profile m)
    (z : ℝ × ℝ) : ‖kernel A B m z‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (kernel_nn hA hB hm z)]
  by_cases hz : z ∈ region
  · rw [kernel, indicator_of_mem hz]
    exact (mul_le_of_le_one_right (mul_nonneg (hA.nn _) (hm.nn _)) (hB.om.top _)).trans
      ((mul_le_of_le_one_right (hA.nn _) (hm.top _)).trans (hA.top _))
  rw [kernel, indicator_of_notMem hz]
  exact zero_le_one

theorem kernel_int (hA : Profile A) (hB : Profile B) (hm : Profile m) :
    Integrable (kernel A B m) (volume.prod volume) := by
  have hi : IntegrableOn (kernel A B m) square (volume.prod volume) :=
    IntegrableOn.of_bound (by rw [square_mass]; simp)
      (kernel_meas hA hB hm).aestronglyMeasurable 1 (ae_of_all _ (kernel_bound hA hB hm))
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp hi
  intro z hz
  have hv : z ∈ region := by
    by_contra h
    exact hz (indicator_of_notMem h _)
  exact ⟨⟨hv.2.1, hv.2.2.trans hv.1.2⟩, hv.1⟩

theorem kernel_integral (hA : Profile A) (hB : Profile B) (hm : Profile m) :
    (∫ z, kernel A B m z ∂volume.prod volume) = losses A B m := by
  rw [integral_prod_symm _ (kernel_int hA hB hm), losses,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ Icc (0 : ℝ) 1
  · rw [indicator_of_mem hy]
    change (∫ x, kernel A B m (x,y)) = ∫ x in (0 : ℝ)..y, A x * m y * (1-B (2*y-x))
    rw [intervalIntegral.integral_of_le hy.1, ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [kernel, region, Set.indicator, mem_setOf_eq, hy, true_and]
  · simp only [kernel, region, Set.indicator, mem_setOf_eq, hy, false_and, if_false,
      integral_zero]

end Average
end LocalPollard
