import CutOverlaps.StepScalar
import CutOverlaps.PairSeparation
import CutOverlaps.PairAngles

/-! Uniform entropy growth under a long noisy word. All constants
are fixed before the grid, the outer product, the input point, and
the independent noise law. -/

noncomputable section
open MeasureTheory Set Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Line
open Step TestGeometry GroupGain Continuations

universe u
variable {A : Type u} [Nonempty A] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {f : A → ℝ → ℝ}

theorem SwapPair.increments (q : SwapPair f) (sys : Interval f)
    (p : Process A) (hp : p.Positive) (sep : q.Separated) : q.Increments p := by
  obtain ⟨d⟩ := sys.word_data
  have live : segment.Nonempty := ⟨0,origin⟩
  let obs : Scalar f segment := ⟨fun W x => q.signal W x⟩
  exact obs.increments d live p hp sep

theorem Interval.finiteAngles (sys : Interval f)
    (moves : ¬ ∃ z ∈ segment, ∀ a, f a z = z) (nc : ¬ Nonempty (Chart f))
    (p : Process A) (hp : p.Positive) (r : Components.Realized f segment Unit) :
    Geometric.FiniteAngles p r.observation (Angles.modulus ℝ) := by
  obtain ⟨q,sep⟩ := sys.swap_pair_separated moves nc
  exact q.angles sys p hp r (q.increments sys p hp sep)

end CutOverlaps.Line
