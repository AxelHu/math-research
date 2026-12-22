import CutOverlaps.StepPlanar
import CutOverlaps.HistorySimFinal
import CutOverlaps.PairOpenStatement

/-! The planar case with a nonreal multiplier. The law is
given on the original alphabet, and both entropy and contraction rate
are computed in the original coordinate, for every prefix length. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.History
open Components TestGeometry

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] {φ : A → ℂ → ℂ} {Δ : Set ℂ}

theorem nonreal_plane (family : RealMultipliers.OpenFamily Δ φ)
    (nr : ¬ RealMultipliers.AllReal Δ φ)
    (p : Process A) (hp : p.Positive) : SourceConclusion Δ φ p 2 :=
  nonreal_source family nr p hp fun L _ {_} q d live sep =>
    q.increments d live (p.blocked L) (p.positive_blocks hp L) sep

theorem plane_formula (op : IsOpen Δ) (conn : IsConnected Δ)
    (hol : ∀ i, DifferentiableOn ℂ (φ i) Δ) (inj : ∀ i, InjOn (φ i) Δ)
    (compact : ∀ i, IsCompact (closure (φ i '' Δ))) (sub : ∀ i, closure (φ i '' Δ) ⊆ Δ)
    (moves : ¬ ∃ z ∈ Δ, ∀ i, φ i z = z)
    (nr : ¬ RealMultipliers.AllReal Δ φ) (p : Process A) (hp : p.Positive) :
    SourceConclusion Δ φ p 2 :=
  nonreal_plane (RealMultipliers.OpenFamily.of_data op conn hol inj compact sub moves) nr p hp

end CutOverlaps.History
