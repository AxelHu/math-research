import CutOverlaps.PacketGainBlSample
import CutOverlaps.PacketGainMapsPacket

/-! Use components of the actual finite set of products.
Different target strings may give exactly the same product;
the induced distance on the strings need not be a metric. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps Filter
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open Phase Probe Decision Angles CollisionSum

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l j : ℕ} {X D : Type}

namespace LongRow

variable {A x : ℝ} (U : X → Piece G)

def curve (u : Piece G) : C(unitInterval,ℝ) :=
  ⟨evaluate u.value.val,continuous_evaluate _⟩

def fine (U : X → Piece G) (A x : ℝ) (i : X) : C(unitInterval,ℝ) :=
  let w := Set.rangeFactorization (curve ∘ U) i
  (Scale.part A x w).val

theorem fine_eq (pos : 0 < A) {i j : X}
    (near : ∀ t, dist ((U i).act t) ((U j).act t) ≤ Scale.radius A x) :
    fine U A x i = fine U A x j := by
  have le : dist (curve (U i)) (curve (U j)) ≤ Scale.radius A x :=
    (ContinuousMap.dist_le (Scale.radius_pos pos x).le).mpr near
  exact congrArg Subtype.val (Scale.close_label (x := Set.rangeFactorization (curve ∘ U) i)
    (y := Set.rangeFactorization (curve ∘ U) j) le)


theorem image_close {Y : Type*} [MetricSpace Y] [Fintype X] (h : X → Y)
    (pos : 0 < A) (card : (Fintype.card X:ℝ) ≤ A) {i j : X}
    (same : (Scale.part A x (Set.rangeFactorization h i)).val =
      (Scale.part A x (Set.rangeFactorization h j)).val) :
    dist (h i) (h j) ≤ tolerance (Scale.resolution x) := by
  classical
  have eq : Scale.part A x (Set.rangeFactorization h i) =
      Scale.part A x (Set.rangeFactorization h j) := Subtype.ext same
  have size : (Fintype.card (Set.range h):ℝ) ≤ A :=
    (Nat.cast_le.mpr (Fintype.card_range_le h)).trans card
  exact Scale.part_diameter pos size eq

theorem fine_close [Fintype X] (pos : 0 < A) (card : (Fintype.card X:ℝ) ≤ A) {i j : X}
    (same : fine U A x i = fine U A x j) (t : unitInterval) :
    dist ((U i).act t) ((U j).act t) ≤ tolerance (Scale.resolution x) := by
  have le := image_close (curve ∘ U) pos card (i := i) (j := j) (x := x) same
  exact (ContinuousMap.dist_le (f := curve (U i)) (g := curve (U j))
    (tolerance_pos _).le).mp le t

end LongRow
end DistinctPressure.PacketGain
