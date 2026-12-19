import JointCap.Frostman

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

namespace Test

variable {W : Type*} [MeasurableSpace W] (f : Test W) {μ : Measure W} {q : ℝ}

/-- The actual measure associated to a bounded density. -/
def law (μ : Measure W) := μ.withDensity (fun x => ENNReal.ofReal (f.val x))

theorem law_le (μ : Measure W) : f.law μ ≤ μ := by
  apply Measure.le_iff.mpr
  intro s hs
  calc
    _ = ∫⁻ x in s, ENNReal.ofReal (f.val x) ∂μ := withDensity_apply _ hs
    _ ≤ ∫⁻ _ in s, (1 : ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro x
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (f.bounded x)
    _ = _ := by simp

theorem law_ac (hpos : ∀ᵐ x ∂μ, 0 < f.val x) : μ ≪ f.law μ := by
  intro (s : Set W) hs
  have h := (withDensity_apply_eq_zero f.measurable.ennreal_ofReal).mp hs
  have h' : s =ᵐ[μ] ({x | ENNReal.ofReal (f.val x) ≠ 0} ∩ s : Set W) := by
    filter_upwards [hpos] with x hx
    exact propext (and_iff_right (ENNReal.ofReal_pos.mpr hx).ne').symm
  exact (measure_congr h').trans h

variable [IsFiniteMeasure μ]

theorem law_real (s : Set W) : (f.law μ).real s = ∫ x in s, f.val x ∂μ := by
  rw [Measure.real, law, withDensity_apply', ← ofReal_integral_eq_lintegral_ofReal
    (f.integrable μ).integrableOn (Eventually.of_forall f.nonneg)]
  exact ENNReal.toReal_ofReal (integral_nonneg f.nonneg)

theorem law_transform (hpos : ∀ᵐ x ∂μ, 0 < f.val x) (q : ℝ) :
    (fun x => (ENNReal.ofReal (f.val x)).toReal • (μ.rnDeriv (f.law μ) x).toReal ^ q)
      =ᵐ[μ] (fun x => f.val x ^ (1 - q)) := by
  letI := isFiniteMeasure_of_le μ (f.law_le μ)
  have h := Measure.inv_rnDeriv (f.law_ac hpos)
  have he := Measure.rnDeriv_withDensity μ f.measurable.ennreal_ofReal
  filter_upwards [hpos, h, he] with x hx hx' he'
  change (μ.rnDeriv (f.law μ) x)⁻¹ = (f.law μ).rnDeriv μ x at hx'
  change (f.law μ).rnDeriv μ x = ENNReal.ofReal (f.val x) at he'
  have hi := congrArg Inv.inv (hx'.trans he')
  rw [inv_inv] at hi
  simp only [hi, ENNReal.toReal_inv, ENNReal.toReal_ofReal hx.le, smul_eq_mul,
    Real.rpow_sub hx, Real.rpow_one, Real.inv_rpow hx.le, div_eq_mul_inv]

theorem law_moment (hpos : ∀ᵐ x ∂μ, 0 < f.val x)
    (hn : Integrable (fun x => f.val x ^ (1 - q)) μ) :
    Integrable (fun x => (μ.rnDeriv (f.law μ) x).toReal ^ q) (f.law μ) ∧
    (∫ x, (μ.rnDeriv (f.law μ) x).toReal ^ q ∂f.law μ) =
      ∫ x, f.val x ^ (1 - q) ∂μ := by
  have hlt : ∀ᵐ x ∂μ, ENNReal.ofReal (f.val x) < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  refine ⟨(integrable_withDensity_iff_integrable_smul'
    f.measurable.ennreal_ofReal hlt).mpr (hn.congr (f.law_transform hpos q).symm), ?_⟩
  exact (integral_withDensity_eq_integral_toReal_smul f.measurable.ennreal_ofReal hlt
    (fun x => (μ.rnDeriv (f.law μ) x).toReal ^ q)).trans
      (integral_congr_ae (f.law_transform hpos q))

end Test
end JointCap
