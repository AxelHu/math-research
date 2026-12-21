import CutOverlaps.FirstUpgrade

/-! One phase, chosen before all endpoints and tests. The
exact-label route stops after the first refinement. The general
route uses the first refinement to enter the tower argument. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps
open Components

variable {A X Y I : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] [Fintype I]

theorem rate_from_ordinary (κ ι : Type*) (p : Process A) (hp : p.Positive)
    (f : A → Action X) (g : Extension f Y) (s : Phase.Presentation f I) :
    ∃ θ : ℝ, s.coding.Good p.law θ ∧
      ∀ S : ℝ, OrdinaryReports f p S →
        (First.Tests κ p s θ (productLabel f) → rateOf f p ≤ S) ∧
        (First.AllTargets κ p s θ → ExpReports f p S ∧
          ∀ (b : ι → ℕ → ℤ) (k : ℕ) (R : ι → Set (Path A)) (δ ε B c₀ : ℝ) (ℓ : ℕ),
            0 < δ → (∀ j, MeasurableSet (R j)) →
            (∀ j, δ ≤ (p.reference (b j) k).real (R j)) → 0 < ε →
            (∀ᶠ η : ℝ in 𝓝[>] 0, ∀ d : Ends p (selected p b k R) ε η, Phase.Reports s θ d) →
            1 ≤ B → 0 < c₀ → 0 < ℓ → SectionLaw g B c₀ ℓ → rateOf f p ≤ S) := by
  obtain ⟨θ,good⟩ := s.coding.phase p.law
  obtain ⟨D,room⟩ := g.room
  have d := s.distortion room
  refine ⟨θ,good,?_⟩
  intro S reports
  refine ⟨fun h => h.exact_rate d good reports,?_⟩
  intro first
  have exp := first.integer d good reports
  refine ⟨exp,?_⟩
  intro b k R δ ε B c₀ ℓ hδ hm mass hε tests base h₀ hℓ sections
  exact rate_from_charts p hp f g s good S b k R hδ hm mass hε exp tests base h₀ hℓ sections

end CutOverlaps
