import SliceOscillations.Averages.Energy

/-! A product-law pair has distinct code points almost surely. -/
noncomputable section
set_option maxHeartbeats 340000
namespace SliceOscillations.Averages.Diffuse

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open GPRecurrentDensity

open Majorant Cancellation

theorem point (x : Stream) : p {x} = 0 := by
  rw [← measureReal_eq_zero_iff]
  refine le_antisymm ?_ measureReal_nonneg
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (169:ℝ)⁻¹) (by norm_num)
  refine ge_of_tendsto' h fun n => ?_
  have sub : ({x} : Set Stream) ⊆ symbolic (addr n x) :=
    Set.singleton_subset_iff.mpr (show x ∈ symbolic (addr n x) from fun _ => rfl)
  have a := measureReal_mono (μ := p) sub
  rw [measureReal_def,measureReal_def,Majorant.p,GaussianPins.mass,ENNReal.toReal_pow,
    ENNReal.toReal_inv] at a
  simpa only [ENNReal.toReal_natCast,Nat.cast_ofNat,measureReal_def,Majorant.p] using a

theorem distinct : ∀ᵐ z ∂p.prod p, z.1 ≠ z.2 := by
  apply (ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
  refine ae_of_all _ fun x => ?_
  have a : ∀ᵐ y ∂p, y ∉ ({x} : Set Stream) := ae_iff.mpr (by simpa using point x)
  filter_upwards [a] with y hy using fun e => hy (Set.mem_singleton_iff.mpr e.symm)

def difference (z : Stream × Stream) := tiny.code z.1 - tiny.code z.2

theorem measurable_difference : Measurable difference :=
  (tiny.code_continuous.measurable.comp measurable_fst).sub
    (tiny.code_continuous.measurable.comp measurable_snd)

theorem off_diagonal : ∀ᵐ z ∂p.prod p, difference z ≠ 0 := by
  filter_upwards [distinct] with z ne
  obtain ⟨k,h,d⟩ := disagreement ne
  have a := lt_of_lt_of_le (by positivity : (0:ℝ) < _) (separation h d)
  exact sub_ne_zero.mpr (dist_pos.mp a)

end SliceOscillations.Averages.Diffuse
