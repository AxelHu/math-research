import CutOverlaps.PairPackage
import CutOverlaps.PairMass
import CutOverlaps.GroupGainAngles

/-! The real angular experiment follows from a uniform single
entropy increment for the exchange signal. -/

noncomputable section
open MobiusOverlaps.Cuts
namespace CutOverlaps.Line
open Components Geometric

variable {A : Type*} [Nonempty A] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {f : A → ℝ → ℝ}

theorem SwapPair.angles (q : SwapPair f) (sys : Interval f) (p : Process A)
    (hp : p.Positive) (r : Realized f segment Unit) (inc : q.Increments p) :
    FiniteAngles p r.observation (Angles.modulus ℝ) :=
  GroupGain.grouped_angles r p hp q.word q.word_ne (q.packets sys p r inc)

end CutOverlaps.Line
