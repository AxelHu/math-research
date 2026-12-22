import CutOverlaps.HistorySimIrreducible
import CutOverlaps.HistorySimNormalize
import CutOverlaps.HistoryPackSource

/-! The non-real multiplier branch on the original domain. Affine
systems use the similarity theorem directly, nonlinear systems use
the angular experiment on an actual block source. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History
open Components TestGeometry

variable {A : Type*} {φ : A → ℂ → ℂ} {Δ K : Set ℂ} {L : ℕ}

open Step
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

theorem affine_source (family : RealMultipliers.OpenFamily Δ φ)
    (nr : ¬ RealMultipliers.AllReal Δ φ) (aff : HolomorphicOverlaps.AffineIn Δ φ)
    (p : Process A) (hp : p.Positive) : SourceConclusion Δ φ p 2 := by
  obtain ⟨m⟩ := Sim.normalize family aff
  have nonreal : ¬m.q.real := fun h => nr ((m.real_iff family).mp h)
  exact Curve.transfer family m.family m.chart m.eq p zero_le_two
    (m.q.nonreal m.family nonreal p hp)

theorem nonreal_source (family : RealMultipliers.OpenFamily Δ φ)
    (nr : ¬ RealMultipliers.AllReal Δ φ)
    (p : Process A) (hp : p.Positive)
    (increment : ∀ L : ℕ, 0 < L → ∀ {Z : Set ℂ},
      ∀ q : Planar (product φ : Word A L → ℂ → ℂ) Z,
      Distortion.Data (product φ : Word A L → ℂ → ℂ) Z → Z.Nonempty → q.Separated → q.Increments (p.blocked L)) :
    SourceConclusion Δ φ p 2 := by
  by_cases aff : HolomorphicOverlaps.AffineIn Δ φ
  · exact affine_source family nr aff p hp
  exact source_of_increments family nr aff p hp increment

end CutOverlaps.History
