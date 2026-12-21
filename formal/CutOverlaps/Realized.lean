import CutOverlaps.OriginalLabels
import CutOverlaps.OrdinaryRate

/-! A concrete realization uses the coding point of the
original system. Its rate is the entropy rate of equality of
the original functions on their original compact domain. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Components

variable {A 𝕜 D : Type*} [NontriviallyNormedField 𝕜]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {g : A → 𝕜 → 𝕜} {I : Set 𝕜}

structure Realized (g : A → 𝕜 → 𝕜) (I : Set 𝕜) (D : Type*) where
  core : Set 𝕜
  outer : Set 𝕜
  [compact : CompactSpace core]
  contains : I ⊆ core
  system : RegularSystem g core outer
  observation : Phase.Presentation system.inner D
  coded : ∀ w, (observation.point w).val ∈ I
  same : ∀ n w v,
    multiply system.inner n w = multiply system.inner n v ↔ EqOn (composeMaps g n w) (composeMaps g n v) I

attribute [instance] Realized.compact

namespace Realized

variable (r : Realized g I D)

theorem label : productLabel r.system.inner = originalLabel g I :=
  r.system.label_eq r.same

theorem rate (p : Process A) :
    Tendsto (fun n : ℕ => entropyOf p (originalLabel g I n) / (n:ℝ))
      atTop (𝓝 (rateOf r.system.inner p)) := by
  rw [←r.label]
  exact rate_limit _ _

theorem comparison [CompleteSpace 𝕜] [Fintype D] (κ ι : Type*) (p : Process A)
    (hp : p.Positive) :
    ∃ θ : ℝ, r.observation.coding.Good p.law θ ∧
      ∀ S : ℝ, OrdinaryReports r.system.inner p S →
        (First.Tests κ p r.observation θ (originalLabel g I) → rateOf r.system.inner p ≤ S) ∧
        (First.AllTargets κ p r.observation θ → ExpReports r.system.inner p S ∧
          ∀ (b : ι → ℕ → ℤ) (k : ℕ) (R : ι → Set (Path A)) (δ ε B c₀ : ℝ) (ℓ : ℕ),
            0 < δ → (∀ j, MeasurableSet (R j)) →
            (∀ j, δ ≤ (p.reference (b j) k).real (R j)) → 0 < ε →
            (∀ᶠ η : ℝ in 𝓝[>] 0, ∀ d : Ends p (selected p b k R) ε η,
              Phase.Reports r.observation θ d) →
            1 ≤ B → 0 < c₀ → 0 < ℓ → SectionLaw r.system.extension B c₀ ℓ →
              rateOf r.system.inner p ≤ S) := by
  rw [←r.label]
  exact rate_from_ordinary κ ι p hp _ r.system.extension r.observation

end Realized
end CutOverlaps.Components
