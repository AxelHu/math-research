import CutOverlaps.HistoryComplexOpen
import CutOverlaps.DifferenceComplexTargets

/-! The planar formula with only the angular test left in the
subcritical case. The core and its inverse room are chosen before
the process is specified. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.History

open Components MobiusOverlaps.Cuts Geometric Angles

variable {A : Type*} {φ : A → ℂ → ℂ} {K V U W Ω Δ E : Set ℂ}
    {F H : ℂ → ℂ} {o : ℂ} {w : List A}

theorem plane [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (family : RealMultipliers.OpenFamily Δ φ) (nr : ¬ RealMultipliers.AllReal Δ φ)
    (nonlinear : ¬ AffineIn Δ φ)
    (compact : IsCompact K) (live : K.Nonempty) (conn : IsPreconnected K) (inside : K ⊆ Δ)
    (forward : ∀ i, MapsTo (φ i) K (interior K))
    (strict : ∀ i, ∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist (φ i x) (φ i y) < dist x y)
    (small : ∀ i, ∀ x ∈ K, ‖deriv (φ i) x‖ < 1) :
    ∃ r : Realized φ K Bool, r.core = K ∧ r.outer ⊆ Δ ∧ r.Closing ∧
      ∀ p : Process A, p.Positive →
        (r.observation.ratio p < 2 → FiniteAngles p r.observation polar) →
        r.Formula p 2 := by
  have moves : ¬ ∃ x ∈ K, ∀ i, φ i x = x := by
    rintro ⟨x,hx,fix⟩
    obtain ⟨i,move⟩ := family.moves x (inside hx)
    exact move (fix i)
  obtain ⟨r,core,outer,formula⟩ := Realized.plane_angular compact live conn family.op inside
    forward strict small (fun i => (family.letter i).inj)
    (fun i => (family.letter i).hol.differentiableOn) moves
  have close := open_closing family nr nonlinear r (by rw [core]; exact conn)
    (by rw [core]; exact inside) compact live (fun i => (forward i).mono_right interior_subset)
  exact ⟨r,core,outer,close,fun p hp angle => formula p hp (fun thin => ⟨angle thin,close⟩)⟩

end CutOverlaps.History
