import CutOverlaps.StationaryTrial
import CutOverlaps.PointReports

/-! Rate comparison with a fixed nested family of finite
observations. No entropy profile or grid trace is assumed. -/

noncomputable section
open MeasureTheory Filter Topology Set MobiusOverlaps.Cuts
namespace CutOverlaps
open Components
namespace Grid

universe uX uS

variable {A ι M : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {p : Process A} {ν : ι → Measure (Future A)}
    {ε η : ℝ} {e : Ends p ν ε η} [Monoid M] [MetricSpace M] {f : A → M}

def StationaryAt (g : Scales A) (f : A → M) (e : Ends p ν ε η)
    (C β : ℝ) (q N : ℕ) : Prop :=
  ∀ b ≤ N, ∀ F V : Cells (Path A), (words A b).refines F →
    (productLabel f b).refines V →
    Accurate f b F (tolerance (magnitude N / 2)) →
    Apart f b V (tolerance (magnitude N ^ 4)) →
    Nonempty (StationaryTrial.{uX,uS,_,_} g e b N F V C β q)

def StationaryReports (f : A → M) (e : Ends p ν ε η) : Prop :=
  ∃ g : Scales A, ∃ C β : ℝ, ∃ q : ℕ, 0 ≤ C ∧ 0 < β ∧ 0 < q ∧
    ∀ᶠ N in atTop, StationaryAt.{uX,uS,_,_,_} g f e C β q N

theorem StationaryReports.points [∀ i, IsProbabilityMeasure (ν i)]
    (h : StationaryReports.{uX,uS,_,_,_} f e) : PointReports.{uX,uS,_,_,_} f e := by
  obtain ⟨g,C,β,q,hC,hb,hq,all⟩ := h
  refine ⟨g.profile p (allowance C q) (hC.trans (allowance_length hq _)),β,hb,?_⟩
  filter_upwards [all] with N hn
  intro b len F V word product acc apart
  obtain ⟨t⟩ := hn b len F V word product acc apart
  exact t.plot hC hq

theorem StationaryReports.tree [∀ i, IsProbabilityMeasure (ν i)] (h : StationaryReports f e) :
    TreeReports f e := h.points.tree

end Grid

variable {A X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

theorem rate_from_static_grids (p : Process A) (hp : p.Positive)
    (f : A → Components.Action X) (g : Extension f Y) (S : ℝ)
    (b : ι → ℕ → ℤ) (k : ℕ) (R : ι → Set (Path A))
    {δ : ℝ} (hδ : 0 < δ) (hm : ∀ j, MeasurableSet (R j))
    (mass : ∀ j, δ ≤ (p.reference (b j) k).real (R j))
    {ε : ℝ} (hε : 0 < ε)
    (reports : ExpReports f p S)
    (tests : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ d : Ends p (selected p b k R) ε η, Grid.StationaryReports f d)
    {B c₀ : ℝ} {ℓ : ℕ} (base : 1 ≤ B) (h₀ : 0 < c₀) (hℓ : 0 < ℓ)
    (sections : SectionLaw g B c₀ ℓ) :
    rateOf f p ≤ S := by
  letI := selected_probability p b k R hδ mass
  exact rate_from_points p hp f g S b k R hδ hm mass hε reports
    (tests.mono fun _ h d => (h d).points) base h₀ hℓ sections

end CutOverlaps
