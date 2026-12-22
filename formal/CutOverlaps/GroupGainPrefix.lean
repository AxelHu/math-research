import CutOverlaps.GroupGainInput
import CutOverlaps.StepProfit
import CutOverlaps.CellProjection
import MobiusOverlaps.Blocks

/-! The integer observation on an independent noise sample and a
stationary path. The prefix partitions reveal path letters only. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
namespace CutOverlaps.GroupGain.Prefix
open Dictionary Cells

variable {A Y : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    [MeasurableSpace Y] {b : ℕ}

def R (A Y : Type*) [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    [MeasurableSpace Y] (j : ℕ) : Cells (Y × Path A) :=
  (label (id : Word A j → Word A j)).read ((measurable_block 0 j).comp measurable_snd)

theorem R_at (j : ℕ) (z : Y × Path A) :
    (R A Y j).atPoint z = univ ×ˢ cylinder 0 (block 0 j z.2) := by
  ext t
  exact ⟨fun h => ⟨mem_univ _,h⟩,fun h => h.2⟩

theorem R_part [Nonempty Y] {j : ℕ} (w : Path A) :
    univ ×ˢ cylinder 0 (block 0 j w) ∈ (R A Y j).parts := by
  refine (R A Y j).finite.mem_toFinset.mpr ?_
  exact ⟨(Classical.arbitrary Y,w),R_at j _⟩

variable [MeasurableSingletonClass Y] [Finite Y]

def O (x : Y → ℤ) (s : Word A b → ℤ) : Cells (Y × Path A) :=
  (label (fun z : Y × Word A b => x z.1 + s z.2)).read
    (measurable_fst.prodMk ((measurable_block 0 b).comp measurable_snd))

theorem O_at (x : Y → ℤ) (s : Word A b → ℤ) (z t : Y × Path A) :
    t ∈ (O x s).atPoint z ↔ x t.1 + s (block 0 b t.2) = x z.1 + s (block 0 b z.2) := Iff.rfl

end CutOverlaps.GroupGain.Prefix
