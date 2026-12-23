import CutOverlaps.GateGrowthBlock
import CutOverlaps.TerminalDepth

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

def remaining (N m : ℕ) :=
  entropy (μ.prod Q) univ (noise x y N) (digitRow X y m)

def payment (N m k : ℕ) :=
  cmi (μ.prod Q) (digitRow X y (m+k)) (noise x y N) (digitRow X y m)

theorem payment_eq (N m k : ℕ) :
    payment μ Q x y N m k = remaining μ Q x y N m - remaining μ Q x y N (m+k) := by
  rw [payment,cmi_symm,cmi,Cells.pair_comm,absorbed (row_monotone y (Nat.le_add_right _ _))]
  rfl

theorem payment_nn (N m k : ℕ) : 0 ≤ payment μ Q x y N m k := by
  rw [payment_eq]
  exact sub_nonneg.mpr (entropy_mono _ MeasurableSet.univ _
    (row_monotone y (Nat.le_add_right _ _)))

theorem uniform (N m v : ℕ) :
    remaining μ Q x y N m - remaining μ Q x y N v ≤
      joined μ Q x (fun z => bin N (y z)) - GroupGain.cost μ x := by
  apply sub_le_sub
  · exact entropy_mono _ MeasurableSet.univ _ (show (digitRow X y m).refines (blank _) from
      fun s => by rw [blank_at]; exact subset_univ _)
  rw [← GroupGain.shift μ Q x (fun z => bin N (y z))]
  refine entropy_mono _ MeasurableSet.univ _ ?_
  intro s t h
  exact congrArg (fun p => bin v (y p)) (show t.2 = s.2 from h)

theorem payments (N k : ℕ) :
    (∑ m ∈ Finset.range N, payment μ Q x y N m k) ≤
      k * (joined μ Q x (fun z => bin N (y z)) - GroupGain.cost μ x) := by
  have slide := Dictionary.Ledger.slide (fun m => -remaining μ Q x y N m) k N
  simp only [neg_sub_neg] at slide
  simp only [payment_eq]
  rw [slide]
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.range k) (fun i _ => uniform μ Q x y N i (N+i))

end CutOverlaps.GateGrowth
