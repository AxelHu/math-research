import CutOverlaps.ClockPacketScreen
import CutOverlaps.GroupGainBatch
import CutOverlaps.StepMesh
import CutOverlaps.HistoryShift

noncomputable section
open Set MeasureTheory Filter
open scoped Classical
namespace CutOverlaps.GateGrowth
open Cells Phase GroupGain DistinctPressure.PacketGain.Clock

variable {X Y S : Type}
    [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]
    (μ : Measure X) [IsProbabilityMeasure μ] (Q : Measure Y) [IsProbabilityMeasure Q]
    (x : X → ℤ) (y : Y → ℝ) {N L m k F A u e : ℕ} {η β δ ε : ℝ}

def digitRow (X : Type) [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
    (y : Y → ℝ) (m : ℕ) : Cells (X × Y) :=
  Dictionary.label (fun t => bin m (y t.2))

def noise (N : ℕ) : Cells (X × Y) :=
  Dictionary.label (fun t => x t.1 + bin N (y t.2))

def reading (X : Type) (y : Y → ℝ) (t : X × Y) (_ : Fin 1) := y t.2

theorem bin_digit (x : ℝ) (k : ℕ) : digit k 0 x = bin k x := by
  rw [digit,add_zero]

theorem row_at (X : Type) [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
    (y : Y → ℝ) (m : ℕ) (s t : X × Y) :
    t ∈ (digitRow X y m).atPoint s ↔ digit m 0 (y t.2) = digit m 0 (y s.2) := by
  rw [bin_digit,bin_digit]
  exact Iff.rfl

theorem row_inspect (X : Type) [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
    (y : Y → ℝ) (m : ℕ) :
    Inspect (blank _) (digitRow X y m) (reading X y) m := by
  intro s t
  rw [row_at,blank_at]
  exact ⟨fun h => ⟨Set.mem_univ _,fun _ => h⟩,fun h => h.2 0⟩

theorem row_monotone {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
    (y : Y → ℝ) (p : m ≤ k) : (digitRow X y k).refines (digitRow X y m) :=
  ((row_inspect X y m).nested (row_inspect X y k) p).finer

theorem difference (m F : ℕ) :
    H Q (m+F) y - H Q m y =
      entropy (μ.prod Q) univ (digitRow X y (m+F)) (digitRow X y m) := by
  rw [DistinctPressure.PacketGain.refinement_cost (μ.prod Q)
    (row_monotone y (Nat.le_add_right _ _))]
  exact congrArg₂ (·-·) (Dictionary.Packet.snd_price μ Q (fun a => bin (m+F) (y a))).symm
    (Dictionary.Packet.snd_price μ Q (fun a => bin m (y a))).symm

end CutOverlaps.GateGrowth
