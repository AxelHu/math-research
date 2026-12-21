import CutOverlaps.TotalGain
import CutOverlaps.Prediction

/-! A target label and any coarse report of that same word.
Passing from an exterior-conditioned estimate to the original
entropy costs at most the exterior information of the whole word. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps
open Cells

variable {A : Type*} [MeasurableSpace A] (p : Process A)

theorem swap_cost (X Y : Cells (Path A)) :
    entropyOf p X + entropy p.law univ Y X =
      entropyOf p Y + entropy p.law univ X Y := by
  have a := balance p.law univ X (trivialCells A) Y
  rwa [pair_trivial,pair_trivial] at a

theorem conditional_le (X Y : Cells (Path A)) :
    entropy p.law univ X Y ≤ entropyOf p X :=
  entropy_mono p.law MeasurableSet.univ X
    (show Y.refines (trivialCells A) from fun _ => subset_univ _)

theorem finite_removal {P C W : Cells (Path A)} (F : Cells (Path A))
    (wp : W.refines P) (wc : W.refines C) :
    entropyOf p P ≤ entropyOf p C + entropy p.law univ P (C.pair F) +
      (entropyOf p W - entropy p.law univ W F) := by
  have a := gain p.law MeasurableSet.univ P C F W wc wp
  have b := swap_cost p P C
  have d := swap_cost p W F
  have e := entropy_nonneg p.law MeasurableSet.univ C P
  have f := conditional_le p F C
  linarith only [a,b,d,e,f]

variable [MeasurableSingletonClass A] [Fintype A]

theorem remove_exterior {n : ℕ} {P C : Cells (Path A)}
    (wp : (words A n).refines P) (wc : (words A n).refines C) :
    entropyOf p P ≤ entropyOf p C + Cells.outside p n P C + exteriorInfo p n := by
  have h : entropyOf p P - entropyOf p C - exteriorInfo p n ≤ Cells.outside p n P C := by
    refine le_csInf (possible_nonempty p n P C) ?_
    rintro z ⟨F,hF,rfl⟩
    have a := outside_le p n (words A n) (trivialCells A) hF
    rw [pair_trivial] at a
    have b := finite_removal p F wp wc
    unfold exteriorInfo
    linarith only [a,b]
  linarith only [h]

theorem Tower.word_refines {n : ℕ} {B : ℕ → Type*} (q : Tower A n B) (i : ℕ) :
    (words A n).refines (q.reading i) :=
  fun _ _ h => congrArg (q.label i) h

end CutOverlaps
