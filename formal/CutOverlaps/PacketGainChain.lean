import CutOverlaps.IndependentPieces
import CutOverlaps.SharedReading

/-! Chain rule for the low and middle ranges. The full record
determines both the base label and the target, even if the label
contains data independent of the target. -/

noncomputable section
open Set MeasureTheory CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Dictionary

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A X L V R : Cells Ω}

theorem chain (Y : Cells Ω) (label : A.refines L) (target : A.refines X) :
    entropy μ univ L (blank Ω) - entropy μ univ L Y + cmi μ X Y L ≤
      cmi μ A Y (blank Ω) := by
  have row := cmi_weaken (Y := Y) (R := blank Ω) (Z := A) μ
    ((snd _ _).trans (label.pair target))
  rw [cmi_symm μ (L.pair X), cmi_chain, pair_unit, cmi_symm μ Y L,
    cmi_symm μ Y X, cmi, pair_unit] at row
  exact row

theorem base_cost (Y : Cells Ω) (label : A.refines L) :
    entropy μ univ L (blank Ω) - entropy μ univ L Y ≤ cmi μ A Y (blank Ω) := by
  simpa only [cmi, pair_unit] using
    cmi_weaken (Y := Y) (R := blank Ω) (Z := A) μ ((snd _ _).trans label)

omit [IsProbabilityMeasure μ] in
theorem middle_cost (Y : Cells Ω) (base : L.refines R) (free : cmi μ X L R = 0) :
    cmi μ X (L.pair Y) R = cmi μ X Y L := by
  rw [cmi_chain, free, zero_add, Cells.pair_comm R, absorbed base]

theorem refinement_cost (finer : V.refines R) :
    entropy μ univ V R = entropy μ univ V (blank Ω) - entropy μ univ R (blank Ω) := by
  have e := Shared.chain μ R V (blank Ω)
  rw [Cells.pair_comm R, absorbed finer, pair_unit] at e
  linarith only [e]

theorem paid_label (target : X.refines R) (free : Separate μ X L) :
    entropy μ univ (R.pair L) (blank Ω) =
      entropy μ univ R (blank Ω) + entropy μ univ L (blank Ω) := by
  have z := le_antisymm ((cmi_weaken μ ((snd _ _).trans target)).trans_eq free.zero)
    (cmi_nonneg μ R L (blank Ω))
  rw [cmi_symm, cmi, pair_unit, sub_eq_zero] at z
  rw [Shared.chain, pair_unit, ← z]

theorem target_side_info (target : X.refines R) (free : Separate μ X L) :
    cmi μ X (R.pair L) R = 0 := by
  have z := le_antisymm ((cmi_report μ (Y := L) target).trans_eq free.zero)
    (cmi_nonneg μ X L R)
  rw [cmi_chain, absorbed (show R.refines R from fun _ _ h => h), z, add_zero]
  rw [cmi, absorbed (show R.refines R from fun _ _ h => h), sub_self]

end DistinctPressure.PacketGain
