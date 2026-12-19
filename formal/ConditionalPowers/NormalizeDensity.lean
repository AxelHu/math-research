import ConditionalPowers.SchwartzBounds
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace ConditionalPowers.NormalizeDensity
open SchwartzLowPass
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]

def density (ν : Measure V) (y : V) := (ν.rnDeriv volume y).toReal / ν.real univ

def low (φ : SchwartzMap V ℝ) (a : ℝ) (ν : Measure V) (y : V) := smooth φ a ν y / ν.real univ

theorem measurable_density (ν : Measure V) : Measurable (density ν) :=
  (Measure.measurable_rnDeriv ν volume).ennreal_toReal.div_const _

theorem law (ν : Measure V) [IsFiniteMeasure ν] (h : ν=volume.withDensity
    (fun y => ENNReal.ofReal ((ν.rnDeriv volume y).toReal))) :
    ν=volume.withDensity (fun y => ν univ * ENNReal.ofReal (density ν y)) := by
  by_cases hw : ν univ = 0
  · have hz := Measure.measure_univ_eq_zero.mp hw
    simp [hz]
  · refine h.trans (withDensity_congr_ae (Filter.Eventually.of_forall fun y => ?_))
    have ht : ν univ ≠ ⊤ := measure_ne_top ν _
    change ENNReal.ofReal ((ν.rnDeriv volume y).toReal) = ν univ * ENNReal.ofReal ((ν.rnDeriv volume y).toReal / ν.real univ)
    rw [div_eq_mul_inv,ENNReal.ofReal_mul ENNReal.toReal_nonneg,Measure.real,
      ← ENNReal.toReal_inv, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hw)]
    rw [mul_left_comm,ENNReal.mul_inv_cancel hw ht,mul_one]

omit [FiniteDimensional ℝ V] in
theorem low_bound (φ : SchwartzMap V ℝ) (ν : Measure V) [IsFiniteMeasure ν]
    {a : ℝ} (ha : 0<a) (y : V) :
    low φ a ν y ≤ SchwartzMap.seminorm ℝ 0 0 φ * a^Module.finrank ℝ V := by
  by_cases hw : 0 < ν.real univ
  · apply (div_le_iff₀ hw).mpr
    exact (Real.le_norm_self _).trans ((SchwartzBounds.sup φ ν ha y).trans_eq (by ring))
  · have hz := le_antisymm (not_lt.mp hw) (measureReal_nonneg (μ:=ν) (s:=univ))
    simp [low,hz,mul_nonneg (apply_nonneg _ _) (pow_nonneg ha.le _)]

theorem error_le (φ : SchwartzMap V ℝ) (ν : Measure V) [IsFiniteMeasure ν] (a : ℝ) :
    ν univ * (∫⁻ y, ‖density ν y-low φ a ν y‖ₑ) ≤
      ∫⁻ y, ‖(ν.rnDeriv volume y).toReal-smooth φ a ν y‖ₑ := by
  by_cases hw : ν univ = 0
  · simp [hw]
  · rw [←lintegral_const_mul' _ _ (measure_ne_top ν _)]
    apply lintegral_mono
    intro y
    change ν univ * ‖(ν.rnDeriv volume y).toReal / ν.real univ - smooth φ a ν y / ν.real univ‖ₑ ≤ _
    rw [←sub_div,div_eq_mul_inv,enorm_mul, Real.enorm_of_nonneg (inv_nonneg.mpr measureReal_nonneg),
      Measure.real, ← ENNReal.toReal_inv,ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hw),
      mul_left_comm, ENNReal.mul_inv_cancel hw (measure_ne_top ν _),mul_one]
end ConditionalPowers.NormalizeDensity
