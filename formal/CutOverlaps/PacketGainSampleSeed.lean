import CutOverlaps.PacketGainRowCoarse
import CutOverlaps.PacketGainPaths
import CutOverlaps.ClockPacketDraw

/-! The stationary point as a genuine unit-interval random variable.
Only nonnegative coordinates are used. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}


namespace Source
variable (q : Source K)

def seed (x : Path q.A) : unitInterval := ⟨q.output x,q.output_in x⟩

theorem seed_measurable : Measurable q.seed := q.output_measurable.subtype_mk

def seedLaw : Measure unitInterval := q.paths.map q.seed

instance seed_probability : IsProbabilityMeasure q.seedLaw :=
  Measure.isProbabilityMeasure_map q.seed_measurable.aemeasurable

theorem seed_map : MeasurePreserving q.seed q.paths q.seedLaw := ⟨q.seed_measurable,rfl⟩

theorem seed_ahead (x y : Path q.A) (same : ∀ i, 0 ≤ i → x i = y i) :
    q.seed x = q.seed y := by
  apply Subtype.ext
  change q.output x = q.output y
  rw [output,Line.point_eq q.model]
  exact congrArg Subtype.val (q.model.observation.reads_future q.model.observation.on_core x y same)

theorem seed_row (x : Path q.A) (l : ℕ) :
    (q.seed x:ℝ) = composeMaps q.f l x (q.seed (shift l x)) :=
  q.unroll l x

end Source
end DistinctPressure.PacketGain
