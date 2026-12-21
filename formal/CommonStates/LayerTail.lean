import CommonStates.Law
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section

/-!
# From a quadratic distribution bound to the mass of a measurable cell

The bound need only hold above the chosen cutoff. The proof integrates
the two parts of the distribution function separately, so no strong
second moment is needed.
-/

namespace CommonStates

theorem pareto_area {R : ℝ} (hR : 0 < R) (C : ℝ) :
    (∫ t : ℝ in Ioi R, C * t ^ (-2 : ℝ)) = C / R := by
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) hR]
  norm_num [Real.rpow_neg_one, div_eq_mul_inv]

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem integral_le_cutoff_of_tail {f : Ω → ℝ} (hf : Integrable f μ)
    (h0 : 0 ≤ᵐ[μ] f) (E : Set Ω) {C R : ℝ} (hR : 0 < R)
    (ht : ∀ t > R, t ^ 2 * μ.real {x | t < f x} ≤ C) :
    (∫ x in E, f x ∂μ) ≤ R * μ.real E + C / R := by
  have hC : 0 ≤ C := by
    exact le_trans (mul_nonneg (sq_nonneg _) measureReal_nonneg)
      (ht (R + 1) (by linarith))
  let F := fun t : ℝ => (μ.restrict E).real {x | t < f x}
  have hi : Integrable f (μ.restrict E) := hf.integrableOn
  rw [hi.integral_eq_integral_meas_lt (ae_restrict_of_ae h0)]
  change (∫ t in Ioi 0, F t) ≤ _
  by_cases hF : IntegrableOn F (Ioi 0)
  · have hL := hF.mono_set (show Ioc 0 R ⊆ Ioi (0 : ℝ) from Ioc_subset_Ioi_self)
    have hU := hF.mono_set (Ioi_subset_Ioi hR.le)
    have hleft : (∫ t in Ioc 0 R, F t) ≤ R * μ.real E := by
      calc
        _ ≤ ∫ _t in Ioc 0 R, μ.real E := by
          apply setIntegral_mono_on hL (integrableOn_const (by
            rw [Real.volume_Ioc]
            exact ENNReal.ofReal_ne_top)) measurableSet_Ioc
          intro t _
          have hle : F t ≤ (μ.restrict E).real univ := measureReal_mono (subset_univ _)
          rwa [measureReal_restrict_apply_univ] at hle
        _ = _ := by
          rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hR.le, smul_eq_mul]
    have hpow : Integrable (fun t : ℝ => t ^ (-2 : ℝ)) (volume.restrict (Ioi R)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hR
    have hright : (∫ t in Ioi R, F t) ≤ C / R := by
      rw [← pareto_area hR C]
      apply setIntegral_mono_on hU (hpow.const_mul C) measurableSet_Ioi
      intro t htR
      have ht0 : 0 < t := lt_trans hR htR
      have hle : F t ≤ μ.real {x | t < f x} :=
        ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_le_self _)
      rw [Real.rpow_neg ht0.le, Real.rpow_two, ← div_eq_mul_inv]
      apply hle.trans
      exact (le_div_iff₀ (sq_pos_of_pos ht0)).mpr ((mul_comm _ _).trans_le (ht t htR))
    rw [← Ioc_union_Ioi_eq_Ioi hR.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hL hU]
    exact add_le_add hleft hright
  · rw [integral_undef hF]
    exact add_nonneg (mul_nonneg hR.le measureReal_nonneg) (div_nonneg hC hR.le)

end CommonStates
