import EntropySubgroups.Heat.Basic
import EntropyIncrements.GaussData
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Algebra.Order.ToIntervalMod

noncomputable section
open Finset MeasureTheory ProbabilityTheory Real
open EntropyIncrements.Gauss
namespace EntropySubgroups.Circle
open Heat

/-! Gaussian expectations written on a fundamental interval. -/

theorem translate_integral (F : ℝ → ℝ) (n : ℤ) :
    (∫ x in Set.Ioc (0:ℝ) 1, F (x+n)) = ∫ x in Set.Ioc (n:ℝ) (n+1), F x := by
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_right, zero_add, add_comm (1:ℝ),
    intervalIntegral.integral_of_le (by linarith)]

theorem periodize {F : ℝ → ℝ} (hF : Integrable F) :
    (∫ x : ℝ, F x) = ∫ x in (0:ℝ)..1, ∑' n : ℤ, F (x+n) := by
  have hd := Set.pairwise_disjoint_Ioc_intCast ℝ
  have hu : (⋃ n : ℤ, Set.Ioc (n:ℝ) (n+1)) = Set.univ := by
    simpa using iUnion_Ioc_add_zsmul (zero_lt_one (α := ℝ)) 0
  have hi : Summable fun n : ℤ => ∫ x in Set.Ioc (0:ℝ) 1, ‖F (x+n)‖ := by
    have h := (hasSum_integral_iUnion (fun _ => measurableSet_Ioc) hd
      hF.norm.integrableOn).summable
    exact h.congr fun n => (translate_integral (fun x => ‖F x‖) n).symm
  rw [intervalIntegral.integral_of_le zero_le_one,
      ← integral_tsum_of_summable_integral_norm
        (fun n : ℤ => (hF.comp_add_right n).integrableOn) hi]
  have h := integral_iUnion (fun _ => measurableSet_Ioc) hd hF.integrableOn
  rw [hu, Measure.restrict_univ] at h
  exact h.trans (tsum_congr fun n => (translate_integral F n).symm)

theorem bounded_test {F : ℝ → ℝ} (hc : Continuous F) (hp : Function.Periodic F 1) :
    ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C := by
  obtain ⟨C, h⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0:ℝ) 1) hc.continuousOn
  refine ⟨C, fun x => ?_⟩
  have he : F (Int.fract x) = F x := by
    rw [Int.fract, sub_eq_add_neg]
    simpa using (hp.int_mul (-⌊x⌋) x)
  rw [← he]
  exact h _ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩

theorem test_mem {F g : ℝ → ℝ} (hc : Continuous F) (hp : Function.Periodic F 1)
    (hg : Continuous g) : MemLp (fun x => F (g x)) 2 std := by
  obtain ⟨C, h⟩ := bounded_test hc hp
  exact MemLp.of_bound (hc.comp hg).aestronglyMeasurable C (ae_of_all _ fun x => h (g x))

theorem normal_to_line {F : ℝ → ℝ} (h : Integrable F std) (t y : ℝ) :
    (∫ g, F g ∂std) =
      ∫ x in (0:ℝ)..1, ∑' n : ℤ, line t (x+n-y) * F (exp t * (x+n-y)) := by
  let P := fun g => gaussianPDFReal 0 1 g * F g
  have hi : Integrable P := by
    unfold std at h
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero] at h
    have hi := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all volume (fun _ => gaussianPDF_lt_top))).mp h
    simpa only [P, toReal_gaussianPDF, smul_eq_mul] using hi
  have hj := ((hi.comp_mul_left' (exp_pos t).ne').comp_sub_right y).const_mul (exp t)
  have he : (∫ g, F g ∂std) = ∫ g, P g := by
    unfold std
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [P, smul_eq_mul]
  rw [he]
  have hx := periodize hj
  rw [integral_const_mul, integral_sub_right_eq_self (fun x => P (exp t * x)) y,
    Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr (exp_pos t)),
    smul_eq_mul, mul_inv_cancel_left₀ (exp_pos t).ne'] at hx
  simpa only [line, P, mul_assoc] using hx

end EntropySubgroups.Circle
