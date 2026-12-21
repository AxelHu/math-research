import CutOverlaps.Assembly

/-! The rate comparison for the non-affine argument. The three
geometric inputs are the ordinary double exponential report, the
conditional tree estimate at remote scales and the cardinal
estimate for first-return completions. The process carries the
one-direction absolute continuity of the independent past/future
splice. There is no mixing or rate-of-convergence assumption. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps

open Components

variable {A X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

theorem rate_transfer (p : Process A) (hp : p.Positive)
    (f : A → Components.Action X) (g : Extension f Y) (S : ℝ)
    (b : ι → ℕ → ℤ) (k : ℕ) (R : ι → Set (Path A))
    {δ : ℝ} (hδ : 0 < δ) (hm : ∀ j, MeasurableSet (R j))
    (mass : ∀ j, δ ≤ (p.reference (b j) k).real (R j))
    {ε : ℝ} (hε : 0 < ε)
    (reports : ExpReports f p S)
    (tree : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ d : Ends p (selected p b k R) ε η, TreeReports f d)
    {B c₀ : ℝ} {ℓ : ℕ} (base : 1 ≤ B) (h₀ : 0 < c₀) (hℓ : 0 < ℓ)
    (sections : SectionLaw g B c₀ ℓ) :
    rateOf f p ≤ S := by
  obtain ⟨D,room⟩ := g.room
  apply component_rate room.internal hp hℓ h₀ b k R hδ hm mass hε
  filter_upwards [tree] with η prices
  intro d
  exact assemble room base hℓ sections reports (prices d)

end CutOverlaps
