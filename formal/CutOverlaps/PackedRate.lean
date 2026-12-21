import CutOverlaps.PackedSampling
import CutOverlaps.AngleRate

/-! A uniform entropy profile, high derivative entropy, and
geometric packing for individual cells suffice. The entropy
exponents and the sampling-length threshold are outputs. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Components.Realized
open Geometric Angles

variable {A 𝕜 D : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace A]
    {g : A → 𝕜 → 𝕜} {I Z : Set 𝕜} {d₁ d₀ : ℝ}

attribute [local instance] outer_compact

variable [CompleteSpace 𝕜] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype D]

theorem packed (r : Realized g I D) (ι : Type*) (p : Process A) (hp : p.Positive)
    (compact : IsCompact Z) (live : Z.Nonempty) (sub : Z ⊆ r.core)
    (forward : ∀ a, MapsTo (g a) Z Z)
    (small : ∀ a, ∀ x ∈ Z, ‖deriv (g a) x‖ < 1)
    (moves : ¬ ∃ x ∈ Z, ∀ a, g a x = x)
    (zero : ∀ a : ℕ, 0 < a → ∃ q : ℕ, 0 < q ∧ OffDiscs r.system (a+3) q)
    (nn : 0 ≤ d₁) (thin : d₁ < d₀) (prof : UniformProfile p r.observation.coding d₁) :
    ∃ R θ : ℝ,
      Tendsto (fun n : ℕ => entropyOf p (originalLabel g I n) / (n:ℝ)) atTop (𝓝 R) ∧
      r.observation.coding.Good p.law θ ∧
      ∃ H D₀ : ℕ → ℕ, ∃ L : ℕ → ℝ, (∀ a, 0 < H a ∧ 0 ≤ L a) ∧
        ∃ e : Exponents d₁ d₀, ∃ W : ℕ, 0 < W ∧
          ∀ S : ℝ, OrdinaryReports r.system.inner p S →
            (∀ a : ℕ, 0 < a → Nonempty
              (PackedLaw ι p r.system r.observation θ a (H a) (D₀ a) (L a) e W)) →
            ExpReports r.system.inner p S ∧
              ∀ (B c₀ : ℝ) (ℓ : ℕ), 1 ≤ B → 0 < c₀ → 0 < ℓ →
                SectionLaw r.system.extension B c₀ ℓ → R ≤ S := by
  obtain ⟨R,θ,limit,good,H,D₀,L,bounds,main⟩ :=
    r.angles ι p hp compact live sub forward small moves zero
  obtain ⟨e⟩ := choose_exponents nn thin
  obtain ⟨W,hW,pay⟩ := e.budgets (rare A)
  refine ⟨R,θ,limit,good,H,D₀,L,bounds,e,W,hW,?_⟩
  intro S reports samples
  refine main S reports fun a ha => ?_
  obtain ⟨t⟩ := samples a ha
  exact ⟨t.angles prof hW (pay _ _)⟩

end CutOverlaps.Components.Realized
