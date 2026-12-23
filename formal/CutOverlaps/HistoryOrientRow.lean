import CutOverlaps.HistoryOrientEdge

/-! Both orientations use identical parent and child
squares, hence the orientation chosen for a pair need not be
announced in advance. -/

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

def row (X : Type) [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
    (y : Y → ℂ) (m : ℕ) : Cells (X × Y) :=
  Dictionary.label (fun t => planeBin m (y t.2))

def pointVector (X : Type) (y : Y → ℂ) (t : X × Y) := Sets.Scan.plane (y t.2)

theorem square_iff (x z : ℂ) (m : ℕ) :
    planeBin m x = planeBin m z ↔ ∀ j : Fin 2, digit m 0 (Sets.Scan.plane x j) = digit m 0 (Sets.Scan.plane z j) := by
  simp only [bin_digit,planeBin,Prod.mk.injEq]
  refine ⟨fun h j => ?_,fun h => ⟨h 0,h 1⟩⟩
  unfold Sets.Scan.plane
  split
  · exact h.1
  · exact h.2

theorem inspect (X : Type) [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
    (y : Y → ℂ) (m : ℕ) : Inspect (blank _) (row X y m) (pointVector X y) m := by
  intro s t
  rw [blank_at]
  exact (square_iff (y t.2) (y s.2) m).trans ⟨fun h => ⟨mem_univ _,h⟩,fun h => h.2⟩

theorem monotone (p : m ≤ k) : (row X y k).refines (row X y m) :=
  ((inspect X y m).nested (inspect X y k) p).finer

def level (m : ℕ) := Dictionary.price Q (fun i => planeBin m (y i))

theorem difference (m F : ℕ) :
    level Q y (m+F) - level Q y m =
      entropy (μ.prod Q) univ (row X y (m+F)) (row X y m) := by
  rw [DistinctPressure.PacketGain.refinement_cost (μ.prod Q)
    (monotone y (Nat.le_add_right _ _))]
  exact congrArg₂ (·-·) (Dictionary.Packet.snd_price μ Q (fun a => planeBin (m+F) (y a))).symm
    (Dictionary.Packet.snd_price μ Q (fun a => planeBin m (y a))).symm

def strip (m : ℕ) (z : Y) := {w | planeBin m (y w) = planeBin m (y z)}

theorem cell (z : X × Y) (m : ℕ) :
    (row X y m).atPoint z = univ ×ˢ strip y m z.2 := by
  ext t
  change planeBin m (y t.2) = planeBin m (y z.2) ↔
    (t.1 ∈ univ ∧ planeBin m (y t.2) = planeBin m (y z.2))
  simp only [mem_univ,true_and]

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y] in
theorem near {v w : Y} (same : w ∈ strip y m v) :
    dist (y w) (y v) ≤ 2*period m :=
  plane_close (fun j => Phase.close ((square_iff _ _ _).mp same j))

end CutOverlaps.History.Oriented
