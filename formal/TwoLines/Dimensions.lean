import TwoLines.Upper
import TwoLines.Stationary
import TwoLines.Horizontal

/-!
# Lower and upper Hausdorff dimensions of the coded law

The two infima are taken over Borel sets, respectively of positive
and of full probability. They are kept separate.
-/

namespace TwoLines

noncomputable section

open Set MeasureTheory
open scoped ENNReal

section

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}

def dimLower (μ : Measure X) : ℝ≥0∞ :=
  ⨅ (S : Set X) (_ : MeasurableSet S) (_ : 0 < μ S), dimH S

def dimUpper (μ : Measure X) : ℝ≥0∞ :=
  ⨅ (S : Set X) (_ : MeasurableSet S) (_ : μ S = 1), dimH S

theorem le_dimLower {d : ℝ≥0∞}
    (h : ∀ S : Set X, MeasurableSet S → 0 < μ S → d ≤ dimH S) : d ≤ dimLower μ :=
  le_iInf fun S => le_iInf fun hs => le_iInf fun hm => h S hs hm

theorem dimLower_le {S : Set X} (hs : MeasurableSet S) (hm : 0 < μ S) :
    dimLower μ ≤ dimH S :=
  iInf_le_of_le S (iInf_le_of_le hs (iInf_le_of_le hm le_rfl))

theorem dimUpper_le {S : Set X} (hs : MeasurableSet S) (hm : μ S = 1) :
    dimUpper μ ≤ dimH S :=
  iInf_le_of_le S (iInf_le_of_le hs (iInf_le_of_le hm le_rfl))

theorem dimLower_le_dimUpper (μ : Measure X) : dimLower μ ≤ dimUpper μ := by
  refine le_iInf fun S => le_iInf fun hs => le_iInf fun hm => dimLower_le hs ?_
  rw [hm]
  exact zero_lt_one

theorem dimensions_eq {d : ℝ≥0∞} (hl : d ≤ dimLower μ) (hu : dimUpper μ ≤ d) :
    dimLower μ = d ∧ dimUpper μ = d :=
  ⟨le_antisymm ((dimLower_le_dimUpper μ).trans hu) hl,
    le_antisymm hu (hl.trans (dimLower_le_dimUpper μ))⟩

end

variable (N : ℕ) [NeZero N]

theorem law_dimension_lower : ENNReal.ofReal (lower N) ≤ dimLower (law N) :=
  le_dimLower fun _ hs hm => lower_dim_law N hs hm

theorem law_dimension_upper : dimUpper (law N) ≤ dimH (attractor N) :=
  dimUpper_le (attractor_compact N).isClosed.measurableSet (law_attractor N)

theorem law_dimension_bounds :
    ENNReal.ofReal (lower N) ≤ dimLower (law N) ∧
    dimLower (law N) ≤ dimUpper (law N) ∧
    dimUpper (law N) ≤ dimH (attractor N) ∧
    dimH (attractor N) ≤ ENNReal.ofReal (upper N) :=
  ⟨law_dimension_lower N, dimLower_le_dimUpper _, law_dimension_upper N, upper_dim_attractor N⟩

theorem law_dimension_1024 :
    13/25 < dimLower (law 1024) ∧
    dimLower (law 1024) ≤ dimUpper (law 1024) ∧
    dimUpper (law 1024) ≤ dimH (attractor 1024) ∧
    dimH (attractor 1024) < 5/8 := by
  have hlo := (ENNReal.ofReal_lt_ofReal_iff (lower_pos 1024)).mpr lower_1024
  norm_num [ENNReal.ofReal_div_of_pos] at hlo
  exact ⟨hlo.trans_le (law_dimension_lower 1024), dimLower_le_dimUpper _,
    law_dimension_upper 1024, dimension_1024.2⟩

theorem law_dimension_pos : 0 < dimLower (law N) :=
  (ENNReal.ofReal_pos.mpr (lower_pos N)).trans_le (law_dimension_lower N)

theorem attractor_dimension_lt_one : dimH (attractor N) < 1 := by
  have hu := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (upper_lt_one N)
  rw [ENNReal.ofReal_one] at hu
  exact (upper_dim_attractor N).trans_lt hu

theorem law_dimension_lt_one : dimUpper (law N) < 1 :=
  (law_dimension_upper N).trans_lt (attractor_dimension_lt_one N)

theorem law_dimension_above_half (hN : 563 ≤ N) :
    1/2 < dimLower (law N) := by
  have hl := (ENNReal.ofReal_lt_ofReal_iff (lower_pos N)).mpr (half_lt_lower N hN)
  norm_num [ENNReal.ofReal_div_of_pos] at hl
  rw [ENNReal.div_eq_inv_mul, mul_one]
  exact hl.trans_le (law_dimension_lower N)

end
end TwoLines
