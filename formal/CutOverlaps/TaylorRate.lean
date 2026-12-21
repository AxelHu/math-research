import CutOverlaps.TaylorSampling
import CutOverlaps.PackedRate

/-! Comparison from a dyadic grid on actual word derivatives
and linearized geometric estimates at the coding point. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Components.Realized
open Geometric Angles

variable {A 𝕜 D : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace A]
    {g : A → 𝕜 → 𝕜} {I Z : Set 𝕜} {d₁ : ℝ}

attribute [local instance] outer_compact

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] [CompleteSpace 𝕜] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype D]

theorem taylor (r : Realized g I D) (f : Angles.Readout 𝕜 D) (ι : Type*) (p : Process A) (hp : p.Positive)
    (compact : IsCompact Z) (live : Z.Nonempty) (sub : Z ⊆ r.core)
    (forward : ∀ a, MapsTo (g a) Z Z)
    (small : ∀ a, ∀ x ∈ Z, ‖deriv (g a) x‖ < 1)
    (moves : ¬ ∃ x ∈ Z, ∀ a, g a x = x)
    (zero : ∀ a : ℕ, 0 < a → ∃ q : ℕ, 0 < q ∧ OffDiscs r.system (a+3) q)
    (nn : 0 ≤ d₁) (thin : d₁ < Fintype.card D) (prof : UniformProfile p r.observation.coding d₁) :
    ∃ R θ : ℝ,
      Tendsto (fun n : ℕ => entropyOf p (originalLabel g I n) / (n:ℝ)) atTop (𝓝 R) ∧
      r.observation.coding.Good p.law θ ∧
      ∃ H D₀ : ℕ → ℕ, ∃ L : ℕ → ℝ, (∀ a, 0 < H a ∧ 0 ≤ L a) ∧
        ∃ e : Exponents d₁ (Fintype.card D), ∃ W : ℕ, 0 < W ∧
          ∀ S : ℝ, OrdinaryReports r.system.inner p S →
            (∀ a : ℕ, 0 < a → Nonempty
              (TaylorLaw ι p r.observation f θ a (H a) (D₀ a) (L a) e W)) →
            ExpReports r.system.inner p S ∧
              ∀ (B c₀ : ℝ) (ℓ : ℕ), 1 ≤ B → 0 < c₀ → 0 < ℓ →
                SectionLaw r.system.extension B c₀ ℓ → R ≤ S := by
  obtain ⟨R,θ,limit,good,H,D₀,L,bounds,e,W,hW,main⟩ :=
    r.packed ι p hp compact live sub forward small moves zero nn thin prof
  refine ⟨R,θ,limit,good,H,D₀,L,bounds,e,W,hW,?_⟩
  intro S reports samples
  refine main S reports fun a ha => ?_
  obtain ⟨t⟩ := samples a ha
  exact ⟨t.packed⟩

end CutOverlaps.Components.Realized
