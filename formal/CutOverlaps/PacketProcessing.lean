import CutOverlaps.PacketSpan

/-! A direct real-valued diminishing-returns inequality. Three
binary carry budgets suffice, with no global rounding of the sum. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open MeasureTheory Cells
variable {F : Type*} [MeasurableSpace F] (P : Measure F) [IsProbabilityMeasure P]

theorem independent_condition (A Z U : Cells F) (ind : Separate P (A.pair Z) U) :
    entropy P Set.univ Z A ≤ entropy P Set.univ Z (U.pair A) := by
  have e := ind.zero
  rw [cmi,pair_unit,Shared.chain,Shared.chain,pair_unit] at e
  have r : U.refines (blank F) := by intro x; rw [blank_at]; exact Set.subset_univ _
  linarith only [e,entropy_mono P MeasurableSet.univ A r]

theorem processing (X U Z A O : Cells F) {b d : ℝ}
    (free : Separate P X Z) (apart : Separate P (A.pair Z) U)
    (carry : entropy P Set.univ O (U.pair A) ≤ d)
    (reveal : entropy P Set.univ O Z ≤ b+d)
    (recover : entropy P Set.univ X Z ≤ entropy P Set.univ A Z + d) :
    entropy P Set.univ O (blank F) - b ≤
      entropy P Set.univ A (blank F) - entropy P Set.univ X (blank F) + 3*d := by
  have e := free.zero
  rw [cmi,pair_unit] at e
  have a := balance P Set.univ A (blank F) Z
  have o := balance P Set.univ O (blank F) Z
  rw [pair_unit,pair_unit] at a o
  have drop := entropy_mono P MeasurableSet.univ Z ((U.pair A).snd O)
  have s := Shared.signal P Z (U.pair A) O
  linarith only [e,a,o,drop,s,independent_condition P A Z U apart,carry,reveal,recover]

open Transfer
variable {K : Type*} [Fintype K] [MeasurableSingletonClass F] [Fintype F]

theorem diminishing (n : ℕ) (C B Z : F → Space K)
    (fresh : Separate P (observation n C) (label Z))
    (older : Separate P ((observation n (fun x => Z x+C x)).pair (label Z)) (label B)) :
    H P n (fun x => Z x + (B x + C x)) - H P n (fun x => B x+C x) ≤
      H P n (fun x => Z x+C x) - H P n C + 3*Fintype.card K := by
  let A (x : F) := Z x + C x
  let O (x : F) := Z x + (B x + C x)
  have h : entropy P Set.univ (observation n O) ((label B).pair (observation n A)) ≤
      Fintype.card K := by
    have eq : O = (fun x => B x + A x) := funext fun x => add_left_comm _ _ _
    rw [eq]
    exact sum_carry P B A n
  rw [read_price P n (fun x => Z x + (B x + C x)),read_price P n (fun x => Z x+C x),
    read_price P n C]
  exact processing P _ _ _ _ _ fresh older h (known_shift P Z (fun x => B x+C x) n)
    (known_noise P Z C n)

end CutOverlaps.Dictionary.Packet
