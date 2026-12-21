import CutOverlaps.PhaseReports
import CutOverlaps.ProbeScale

/-! The translation precedes all choices of endpoint data.
The tests must work at just this one translation. Their dyadic
and exponential formulations are connected by Grid.raw_band. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps
open Components

variable {A X Y ι I : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] [Fintype I]

theorem rate_at_one_phase (p : Process A) (hp : p.Positive)
    (f : A → Components.Action X) (g : Extension f Y) (s : Phase.Presentation f I) :
    ∃ θ : ℝ, s.coding.Good p.law θ ∧
      ∀ (S : ℝ) (b : ι → ℕ → ℤ) (k : ℕ) (R : ι → Set (Path A)) (δ ε B c₀ : ℝ) (ℓ : ℕ),
        0 < δ → (∀ j, MeasurableSet (R j)) →
        (∀ j, δ ≤ (p.reference (b j) k).real (R j)) → 0 < ε →
        ExpReports f p S →
        (∀ᶠ η : ℝ in 𝓝[>] 0, ∀ d : Ends p (selected p b k R) ε η, Phase.Reports s θ d) →
        1 ≤ B → 0 < c₀ → 0 < ℓ → SectionLaw g B c₀ ℓ → rateOf f p ≤ S := by
  obtain ⟨θ,good⟩ := s.coding.phase p.law
  refine ⟨θ,good,?_⟩
  intro S b k R δ ε B c₀ ℓ hδ hm mass hε exp tests base h₀ hℓ sections
  exact rate_from_charts p hp f g s good S b k R hδ hm mass hε exp tests base h₀ hℓ sections

end CutOverlaps
