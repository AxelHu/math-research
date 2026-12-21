import CutOverlaps.ProjectionEntropy
import CutOverlaps.OutsideRate

/-! Information shared with the tail point is at most the
information of the exterior. Hence the information of a block
with its starting point has asymptotic slope s. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Observation
open Cells

variable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (Y : Observation (Path A) X) (p : Process A)

theorem alone_nonneg (P : Cells (Path A)) : 0 ≤ Y.alone p P :=
  Y.cost_nonneg p.law _ _

theorem alone_read (P : Cells (Path A)) (R : Cells X) :
    Y.alone p P ≤ entropy p.law univ P (Y.read R) := by
  have q := Y.cost_le p.law P (trivialCells A) R
  rwa [pair_trivial] at q

theorem alone_le (P : Cells (Path A)) : Y.alone p P ≤ entropyOf p P :=
  (Y.alone_read p P (blank X)).trans (conditional_le p P _)

def future : Prop := ∀ x y, (∀ i, 0 ≤ i → x i = y i) → Y.value x = Y.value y

theorem tail_exterior (reads : Y.future) (n : ℕ) (R : Cells X) :
    exterior n ((Y.moved n).read R) := by
  intro x y agree
  have eq : Y.value (shift n x) = Y.value (shift n y) :=
    reads _ _ fun i hi => agree _ (Or.inr (by omega))
  change Y.value (shift n y) ∈ R.atPoint (Y.value (shift n x))
  rw [eq]
  exact R.mem _

variable [MeasurableSingletonClass A] [Fintype A]

def tailInfo (n : ℕ) := entropyOf p (words A n) - (Y.moved n).alone p (words A n)

def pointInfo (n : ℕ) := entropyOf p (words A n) - Y.alone p (words A n)

theorem tail_le (reads : Y.future) (n : ℕ) : Y.tailInfo p n ≤ exteriorInfo p n := by
  apply sub_le_sub_left
  apply Observation.le_cost
  intro R
  exact outside_le p n _ _ (Y.tail_exterior reads n R)

theorem tail_limit [Nonempty A] (reads : Y.future) :
    Tendsto (fun n => Y.tailInfo p n / n) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => div_nonneg (sub_nonneg.mpr
    ((Y.moved n).alone_le p _)) (Nat.cast_nonneg _)) ?_ (out p)
  exact fun n => div_le_div_of_nonneg_right (Y.tail_le p reads n) (Nat.cast_nonneg _)

end CutOverlaps.Observation
