import CutOverlaps.HistoryOrientRow

/-! The price of all child observations telescopes against
the information paid for one shifted output. -/

noncomputable section
open Set Metric MeasureTheory Filter Topology
open scoped Classical
namespace CutOverlaps.History.Oriented
open Cells Phase Components GroupGain Step.Plane
open DistinctPressure.PacketGain.Clock (Inspect light light_pair light_mass
  light_meas pay_heavy multiplier multiplier_nn split_period)
variable {X Y S : Type}
  [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
  [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]
  {N L m k F A u e J : ℕ} {a h η β δ ε c : ℝ}

open Sets.Scan (plane plane_dist plane_close)
open GateGrowth (bin_digit)
variable (μ : Measure X) [IsProbabilityMeasure μ] (Q : Measure Y) [IsProbabilityMeasure Q]
    (y : Y → ℂ)

variable (proj : PlaneGain.Code) (x : X → GridPoint) (z : Y → ℂ)

def noise (N : ℕ) : Cells (X × Y) :=
  Dictionary.label (fun t => proj (x t.1) + proj (planeBin N (z t.2)))

def remaining (N m : ℕ) :=
  entropy (μ.prod Q) univ (noise proj x z N) (row X y m)

def payment (N m k : ℕ) :=
  cmi (μ.prod Q) (row X y (m+k)) (noise proj x z N) (row X y m)

theorem payment_eq (N m k : ℕ) :
    payment μ Q y proj x z N m k = remaining μ Q y proj x z N m - remaining μ Q y proj x z N (m+k) := by
  rw [payment,cmi_symm,cmi,Cells.pair_comm,absorbed (monotone y (Nat.le_add_right _ _))]
  rfl

theorem payment_nn (N m k : ℕ) : 0 ≤ payment μ Q y proj x z N m k := by
  rw [payment_eq]
  exact sub_nonneg.mpr (entropy_mono _ MeasurableSet.univ _
    (monotone y (Nat.le_add_right _ _)))

theorem uniform (N m v : ℕ) :
    remaining μ Q y proj x z N m - remaining μ Q y proj x z N v ≤
      joined μ Q (proj ∘ x) (fun w => proj (planeBin N (z w))) - GroupGain.cost μ (proj ∘ x) := by
  apply sub_le_sub
  · exact entropy_mono _ MeasurableSet.univ _ (show (row X y m).refines (blank _) from
      fun s => by rw [blank_at]; exact subset_univ _)
  rw [← GroupGain.shift μ Q (proj ∘ x) (fun w => proj (planeBin N (z w)))]
  refine entropy_mono _ MeasurableSet.univ _ ?_
  intro s t h
  exact congrArg (fun p => planeBin v (y p)) (show t.2 = s.2 from h)

theorem payments (N k : ℕ) :
    (∑ m ∈ Finset.range N, payment μ Q y proj x z N m k) ≤
      k * (joined μ Q (proj ∘ x) (fun w => proj (planeBin N (z w))) - GroupGain.cost μ (proj ∘ x)) := by
  have slide := Dictionary.Ledger.slide (fun m => -remaining μ Q y proj x z N m) k N
  simp only [neg_sub_neg] at slide
  simp only [payment_eq]
  rw [slide]
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.range k) (fun i _ => uniform μ Q y proj x z N i (N+i))


end CutOverlaps.History.Oriented
