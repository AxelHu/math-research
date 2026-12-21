import CutOverlaps.ProbeSchedule

/-! Full rate comparison with single-difference disk estimates
and the remaining single-proposal experiments. The height-restricted
argument is for positive exponents. The unrestricted argument
remains separately available in Realized.geometric. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Components.Realized
open Geometric

variable {A 𝕜 D : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace A]
    {g : A → 𝕜 → 𝕜} {I Z : Set 𝕜}

theorem outer_compact (r : Realized g I D) : CompactSpace r.outer :=
  isCompact_iff_compactSpace.mp r.system.compact

attribute [local instance] outer_compact

variable [CompleteSpace 𝕜] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype D]

theorem localized (r : Realized g I D) (ι : Type*) (p : Process A) (hp : p.Positive)
    (compact : IsCompact Z) (live : Z.Nonempty) (sub : Z ⊆ r.core)
    (forward : ∀ a, MapsTo (g a) Z Z)
    (small : ∀ a, ∀ x ∈ Z, ‖deriv (g a) x‖ < 1)
    (moves : ¬ ∃ x ∈ Z, ∀ a, g a x = x)
    (zero : ∀ a : ℕ, 0 < a → ∃ q : ℕ, 0 < q ∧ OffDiscs r.system (a+3) q) :
    ∃ R θ : ℝ,
      Tendsto (fun n : ℕ => entropyOf p (originalLabel g I n) / (n:ℝ)) atTop (𝓝 R) ∧
      r.observation.coding.Good p.law θ ∧
      ∃ H D₀ : ℕ → ℕ, ∃ L : ℕ → ℝ, (∀ a, 0 < H a ∧ 0 ≤ L a) ∧
        ∀ S : ℝ, OrdinaryReports r.system.inner p S →
          (∀ a : ℕ, 0 < a → Nonempty
            (ProbeLaw ι p r.system r.observation θ a (H a) (D₀ a) (L a))) →
          ExpReports r.system.inner p S ∧
            ∀ (B c₀ : ℝ) (ℓ : ℕ), 1 ≤ B → 0 < c₀ → 0 < ℓ →
              SectionLaw r.system.extension B c₀ ℓ → R ≤ S := by
  obtain ⟨R,θ,limit,good,main⟩ := r.geometric ι p hp
  obtain ⟨H,D₀,L,bounds,ready⟩ := probe_schedule ι r.observation hp
    compact live sub forward small moves zero
  exact ⟨R,θ,limit,good,H,D₀,L,bounds,fun S reports probes =>
    (main S reports).2 (ready θ probes)⟩

end CutOverlaps.Components.Realized
