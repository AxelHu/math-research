import CutOverlaps.GroupGainBatch
import CutOverlaps.SpatialCells

/-! Transport the selected sum to a word observable. A shift known
from the label is free. An error of C mesh widths costs at most
log₂(4C+3) bits, independent of the number of groups and of the label
range. The target label may discard part of the original label. -/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace CutOverlaps.GroupGain
open Dictionary Cells Phase

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
    [MeasurableSpace Y] {L C : ℕ}

theorem local_list (f : X → ℝ) (R : Cells X)
    (small : ∀ z w, w ∈ R.atPoint z → |f w - f z| ≤ C * period L) :
    Lists (label (fun z => bin L (f z))) R (2*C+1) := by
  intro z
  let T (i : Fin (2*C+1)) := {w | bin L (f w) = bin L (f z) + i.val - C}
  refine ⟨Finset.univ.image T,Finset.card_image_le.trans (by simp),?_⟩
  intro w hw
  have hi : bin L (f w) ≤ bin L (f z) + C := by
    simpa only [bin,digit,add_zero] using Angles.neighbor (θ := 0) (small z w hw)
  have lo : bin L (f z) ≤ bin L (f w) + C := by
    have h := small z w hw
    rw [abs_sub_comm] at h
    simpa only [bin,digit,add_zero] using Angles.neighbor (θ := 0) h
  let i : Fin (2*C+1) := ⟨(bin L (f w) + C - bin L (f z)).toNat,by omega⟩
  have e : bin L (f z) + (i.val:ℤ) - C = bin L (f w) := by dsimp [i]; omega
  refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩
  unfold T
  rw [e]
  rfl

theorem shift_error {x y x' y' t r : ℝ} (a : |x-(x'+t)| ≤ C*r) (b : |y-(y'+t)| ≤ C*r)
    (e : |x-y| ≤ r) : |x'-y'| ≤ ((2*C+1:ℕ):ℝ)*r := by
  rw [abs_le] at a b e ⊢
  push_cast
  constructor <;> linarith

theorem transport {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y}
    {π : X → Y} (mp : MeasurePreserving π μ ν) (O D : Cells Y) (R : Cells X)
    (decode : R.refines (D.read mp.measurable)) (f : X → ℝ) (g : Y → ℝ)
    (read : ∀ y y', y' ∈ O.atPoint y → |g y'-g y| ≤ period L)
    (t : X → ℝ) (fixed : ∀ z w, w ∈ R.atPoint z → t w = t z)
    (bound : ∀ z, |g (π z) - (f z + t z)| ≤ C * period L) :
    entropy μ univ (label (fun z => bin L (f z))) R ≤
      entropy ν univ O D + loss (2*(2*C+1)+1) := by
  have ls := local_list (C := 2*C+1) (L := L) f (R.pair (O.read mp.measurable)) (by
    intro z w hw
    have b := bound w
    rw [fixed z w hw.1] at b
    exact shift_error b (bound z) (read (π z) (π w) hw.2))
  have h := ls.price μ (by omega) MeasurableSet.univ
  rw [probReal_univ,one_mul] at h
  have e := entropy_mono μ MeasurableSet.univ (O.read mp.measurable) decode
  rw [read_entropy,mp.map_eq] at e
  refine (Shared.signal μ _ R (O.read mp.measurable)).trans ?_
  rw [add_comm]
  exact add_le_add e h

end CutOverlaps.GroupGain
