import CutOverlaps.SignalBalance

/-! Information of a finite reading of a point and a short
continuation. The charge for the whole intervening block is
offset by the information of that block with its own grid. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps.Signal
open Cells Components

variable {A X : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [MeasurableSpace X] (p : Process A) (Y : Observation (Path A) X)
    {R V O : Cells (Path A)} {n : ℕ}

theorem prefix_cost (n : ℕ) (Z : Cells X) :
    cmi p.law (Y.read Z) (words A n) (trivialCells A) ≤ Y.pointInfo p n := by
  rw [cmi_symm,cmi,pair_trivial]
  exact sub_le_sub_left (Y.alone_read p _ _) _

theorem continuation_cost (n m : ℕ) :
    cmi p.law (Grid.moved (words A m) n) (words A n) (trivialCells A) ≤
      exteriorInfo p m := by
  have same : entropyOf p (Grid.moved (words A m) n) = entropyOf p (words A m) :=
    entropy_shift p _ n
  rw [cmi,pair_trivial,sub_le_comm]
  rw [show entropy p.law univ (Grid.moved (words A m) n) (trivialCells A) =
      entropyOf p (words A m) from same]
  exact Chunk.before p n m

theorem stationary_gain (n m : ℕ) (U : Cells (Path A)) :
    cmi p.law (Grid.moved (words A m) n) (Grid.moved U n) (trivialCells A) =
      Chunk.gain p U m := by
  rw [Chunk.gain,cmi_symm p.law U,cmi,cmi,pair_trivial,pair_trivial]
  exact congrArg₂ (· - ·) (entropy_shift p (words A m) n)
    (pull_entropy (shift_preserving p n) (words A m) U)

theorem reading (h : (words A n).refines R) (m : ℕ) (U : Cells (Path A))
    (Z : Cells X) (fine : (Y.read Z).refines V)
    (seen : ((Grid.moved (words A m) n).pair (Y.read Z)).refines O) :
    cmi p.law (words A n) O R ≤
      Y.pointInfo p (n+m) + exteriorInfo p m -
      entropyOf p V + entropy p.law univ V R - Chunk.gain p U m +
      entropy p.law univ (Grid.moved U n) (R.pair (Y.read Z)) := by
  have upper := observation_bound p.law h fine (Grid.moved (words A m) n) (Grid.moved U n)
  have eq : blank (Path A) = trivialCells A := Cells.ext fun _ => blank_at _
  rw [eq,stationary_gain] at upper
  have both := cmi_right p.law (X := Y.read Z) (R := trivialCells A)
    (((trivialCells A).snd (words A (n+m))).trans (Chunk.split (A := A) n m))
  refine (cmi_right p.law ((R.snd _).trans seen)).trans (upper.trans ?_)
  exact add_le_add (sub_le_sub (add_le_add (sub_le_sub
    (add_le_add (both.trans (prefix_cost p Y (n+m) Z)) (continuation_cost p n m))
    le_rfl) le_rfl) le_rfl) le_rfl

end CutOverlaps.Signal
