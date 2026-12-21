import CutOverlaps.IntervalIntrinsic

/-! The plane version does not require connectedness of
the compact domain, a directional hypothesis or a choice
of a line or a plane as the expected dimension cap. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Components.Realized

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {g : A → ℂ → ℂ} {I Ω : Set ℂ}

theorem plane_intrinsic (compact : IsCompact I) (live : I.Nonempty)
    (openΩ : IsOpen Ω) (sub : I ⊆ Ω)
    (forward : ∀ i, MapsTo (g i) I (interior I))
    (strict : ∀ i, ∀ x ∈ I, ∀ y ∈ I, x ≠ y → dist (g i x) (g i y) < dist x y)
    (small : ∀ i, ∀ x ∈ I, ‖deriv (g i) x‖ < 1)
    (inj : ∀ i, InjOn (g i) Ω) (smooth : ∀ i, DifferentiableOn ℂ (g i) Ω) :
    ∃ r : Realized g I Bool, r.core = I ∧ r.outer ⊆ Ω ∧
      ∀ p : Process A, p.Positive → r.Intrinsic p := by
  obtain ⟨r,core,outer⟩ := plane compact live openΩ sub forward strict small inj smooth
  exact ⟨r,core,outer,fun p hp => r.intrinsic p hp compact live
    (fun i _ h => interior_subset (forward i h)) (fun i => ((smooth i).analyticOnNhd openΩ).mono sub)
    small⟩

end CutOverlaps.Components.Realized
