import CutOverlaps.OddsIntegrated
import Mathlib.MeasureTheory.Integral.Average

/-! On every positive-length interval there is a cut
costing at most the global integral divided by the
length of that interval. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.Dictionary.Odds
open Narrow

theorem window (f : ℝ → ℝ) (nn : ∀ x, 0 ≤ f x) (hi : Integrable f)
    (a w : ℝ) (pos : 0 < w) :
    ∃ t ∈ Icc a (a+w), w * f t ≤ ∫ x, f x := by
  have length : volume.real (Icc a (a+w)) = w := by
    rw [Real.volume_real_Icc_of_le (le_add_of_nonneg_right pos.le),add_sub_cancel_left]
  have ne : volume (Icc a (a+w)) ≠ 0 := by
    intro empty
    rw [measureReal_def,empty,ENNReal.toReal_zero] at length
    exact pos.ne length
  obtain ⟨t,ht,h⟩ := exists_le_setAverage ne measure_Icc_lt_top.ne hi.integrableOn
  rw [setAverage_eq,length,smul_eq_mul] at h
  refine ⟨t,ht,(mul_le_mul_of_nonneg_left h pos.le).trans ?_⟩
  rw [mul_inv_cancel_left₀ pos.ne']
  exact setIntegral_le_integral hi (ae_of_all _ nn)

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Ω]

theorem scalar (μ : Measure Ω) [IsFiniteMeasure μ] : Scalar μ 72 := by
  intro C live U V ind a w pos
  obtain ⟨hi,h⟩ := integrated_threshold live ind
  obtain ⟨t,where_t,low⟩ := window _ (amount μ C U V) hi a w pos
  refine ⟨t,where_t,?_⟩
  rw [mul_assoc]
  exact low.trans h

end CutOverlaps.Dictionary.Odds
