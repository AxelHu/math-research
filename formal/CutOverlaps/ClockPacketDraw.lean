import CutOverlaps.ClockPacketDial
import CutOverlaps.ClockPacketTransfer

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Pressure.Interval History.Cylinder
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {q : Source K}

/-- Abstract only the independent remainder of a packet. Both the
order of the maps and the law of every actual record are preserved. -/
structure Draw (r : Original G q) (f g : σ) (s h : ℕ) where
  X : Type
  [space : MeasurableSpace X]
  [atoms : MeasurableSingletonClass X]
  [finite : Fintype X]
  [live : Nonempty X]
  μ : Measure X
  [prob : IsProbabilityMeasure μ]
  rest : X → Piece G
  build : Dial s h → X → q.A
  action : ∀ z x y, (r.piece (build z x)).act y = (dial G f g s h z).act ((rest x).act y)
  law : ∀ F : q.A → ℝ, (∫ a, F a ∂q.ν) =
    ∫ z, ∫ x, F (build z x) ∂μ ∂dialLaw s h

attribute [instance] Draw.space Draw.atoms Draw.finite Draw.live Draw.prob

def Prepared (G : Generators σ) (q : Source K) (f g : σ) (N n s h : ℕ) : Prop :=
  ∃ r : Original G q, Nonempty (Draw r f g s h) ∧
    (∀ a, n ≤ (r.piece a).length ∧ (r.piece a).length ≤ N*n) ∧
    Dictionary.price q.ν id ≤ N*n

end DistinctPressure.PacketGain.Clock
