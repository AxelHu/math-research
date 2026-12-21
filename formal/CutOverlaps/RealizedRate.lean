import CutOverlaps.OuterNorm
import CutOverlaps.GeometricRate

/-! After realizing the given real or complex maps, the
limiting entropy is taken for the exact compositions on the
original compact set. The geometric hypotheses no longer
mention the retention, the scales of the tree, or its charge. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Components.Realized

variable {A 𝕜 D : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] [Fintype D]
    {g : A → 𝕜 → 𝕜} {I : Set 𝕜}

theorem geometric (r : Realized g I D) (ι : Type*) (p : Process A) (hp : p.Positive) :
    ∃ R θ : ℝ,
      Tendsto (fun n : ℕ => entropyOf p (originalLabel g I n) / (n:ℝ)) atTop (𝓝 R) ∧
      r.observation.coding.Good p.law θ ∧
      ∀ S : ℝ, OrdinaryReports r.system.inner p S →
        (Geometric.Law ι p r.observation θ 0 → R ≤ S) ∧
        (Geometric.Families ι p r.observation θ → ExpReports r.system.inner p S ∧
          ∀ (B c₀ : ℝ) (ℓ : ℕ), 1 ≤ B → 0 < c₀ → 0 < ℓ →
            SectionLaw r.system.extension B c₀ ℓ → R ≤ S) := by
  obtain ⟨θ,good,h⟩ := rate_from_products ι p hp _ r.system.extension r.observation
  exact ⟨rateOf r.system.inner p,θ,r.rate p,good,h⟩

end CutOverlaps.Components.Realized
