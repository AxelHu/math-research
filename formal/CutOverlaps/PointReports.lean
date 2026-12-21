import CutOverlaps.GridPlot

/-! The rate comparison with only pointwise, dyadic tests and
the two coordinate scale bounds in place of the tree inequality. -/

noncomputable section
open MeasureTheory Filter Topology Set MobiusOverlaps.Cuts
namespace CutOverlaps
open Components
namespace Grid

universe uX uS

variable {A ι M : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {p : Process A} {ν : ι → Measure (Future A)}
    {ε η : ℝ} {e : Ends p ν ε η} [Monoid M] [MetricSpace M] {f : A → M}

def PointsAt (f : A → M) (e : Ends p ν ε η) (u : Profile) (β : ℝ) (N : ℕ) : Prop :=
  ∀ b ≤ N, ∀ F V : Cells (Path A), (words A b).refines F →
    (productLabel f b).refines V →
    Accurate f b F (tolerance (magnitude N / 2)) →
    Apart f b V (tolerance (magnitude N ^ 4)) →
    Nonempty (Plot.{uX,uS,_,_} e b N F V u.C (drop u N) β)

def PointReports (f : A → M) (e : Ends p ν ε η) : Prop :=
  ∃ u, ∃ β : ℝ, 0 < β ∧ ∀ᶠ N in atTop, PointsAt.{uX,uS,_,_,_} f e u β N

theorem PointReports.proposals [∀ i, IsProbabilityMeasure (ν i)]
    (h : PointReports.{uX,uS,_,_,_} f e) : ProposalReports.{uS,_,_,_} f e := by
  obtain ⟨u,β,hb,all⟩ := h
  refine ⟨u,β,hb,?_⟩
  filter_upwards [all] with N hn
  intro b len F V word product acc apart
  obtain ⟨t⟩ := hn b len F V word product acc apart
  exact ⟨t.trial⟩

theorem PointReports.tree [∀ i, IsProbabilityMeasure (ν i)] (h : PointReports f e) :
    TreeReports f e := h.proposals.tree

end Grid

variable {A X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

theorem rate_from_points (p : Process A) (hp : p.Positive)
    (f : A → Components.Action X) (g : Extension f Y) (S : ℝ)
    (b : ι → ℕ → ℤ) (k : ℕ) (R : ι → Set (Path A))
    {δ : ℝ} (hδ : 0 < δ) (hm : ∀ j, MeasurableSet (R j))
    (mass : ∀ j, δ ≤ (p.reference (b j) k).real (R j))
    {ε : ℝ} (hε : 0 < ε)
    (reports : ExpReports f p S)
    (tests : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ d : Ends p (selected p b k R) ε η, Grid.PointReports f d)
    {B c₀ : ℝ} {ℓ : ℕ} (base : 1 ≤ B) (h₀ : 0 < c₀) (hℓ : 0 < ℓ)
    (sections : SectionLaw g B c₀ ℓ) :
    rateOf f p ≤ S := by
  letI := selected_probability p b k R hδ mass
  exact rate_from_proposals p hp f g S b k R hδ hm mass hε reports
    (tests.mono fun _ h d => (h d).proposals) base h₀ hℓ sections

end CutOverlaps
