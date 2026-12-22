import CutOverlaps.PlaneGainCorners
import CutOverlaps.PlaneBands

/-! Passing from the lifted complex sum to a principal-log cell
costs at most log₂(2M+1) plus two log₂(7) bits. A label-dependent
translation costs nothing, however large its range. -/

noncomputable section
open MeasureTheory Set Filter
namespace CutOverlaps.PlaneGain
open GroupGain Dictionary Cells
open Phase Angles

def surcharge (M : ℕ) := 2 * loss 7 + loss (2*M+1)

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
    [MeasurableSpace Y] {L M : ℕ}

theorem transfer {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y}
    {π : X → Y} (mp : MeasurePreserving π μ ν) (O D : Cells Y) (R : Cells X)
    (decode : R.refines (D.read mp.measurable)) (f : X → ℂ) (g : Y → ℂ)
    (read : ∀ y y', y' ∈ O.atPoint y → Nearby L (g y') (g y))
    (t : X → ℂ) (fixed : ∀ z w, w ∈ R.atPoint z → t w = t z)
    (bound : ∀ z, ∃ k : ℤ, |k| ≤ (M:ℤ) ∧
      dist (g (π z)) (f z + t z + (k:ℂ) * (2 * Real.pi * Complex.I)) ≤ period L) :
    entropy μ univ (label (fun z => planeBin L (f z))) R ≤
      entropy ν univ O D + surcharge M := by
  choose k size near using bound
  let B := R.pair (O.read mp.measurable)
  let F := label (fun z => planeBin L (f z))
  have inner : entropy μ univ F (B.pair (label k)) ≤ 2 * loss 7 := by
    apply box_price μ _ f
    intro z w hw
    have eq : k w = k z := hw.2
    have a := near w
    have b := near z
    rw [fixed z w hw.1.1,eq,add_assoc] at a
    rw [add_assoc] at b
    exact corners a b (read (π z) (π w) hw.1.2)
  have cheap := winding μ k size B
  have budget := (Shared.signal μ F B (label k)).trans (add_le_add inner cheap)
  have e := entropy_mono μ MeasurableSet.univ (O.read mp.measurable) decode
  rw [read_entropy,mp.map_eq] at e
  refine (Shared.signal μ F R (O.read mp.measurable)).trans ?_
  rw [add_comm]
  exact add_le_add e budget

theorem of_polar {z w : ℂ} (r : |radial z - radial w| ≤ period L)
    (i : |z.arg-w.arg| ≤ period L) : Nearby L (Complex.log z) (Complex.log w) := by
  refine ⟨?_,by simpa only [Complex.log_im] using i⟩
  have small : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have e (a : ℂ) : (Complex.log a).re = radial a * Real.log 2 := by
    rw [Complex.log_re,radial,div_mul_cancel₀ _ log_two_pos.ne']
  rw [e,e,← sub_mul,abs_mul,abs_of_pos log_two_pos]
  exact (mul_le_of_le_one_right (abs_nonneg _) small).trans r

end CutOverlaps.PlaneGain
