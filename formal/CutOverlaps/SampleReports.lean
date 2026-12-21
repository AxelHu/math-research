import CutOverlaps.GridWitness
import CutOverlaps.GridRate

/-! The remaining grid inputs can be given directly on samples
constructed from the cut laws. The constants used for density
transfer are absorbed after the endpoint tests have been chosen. -/

noncomputable section
open MeasureTheory Filter Topology Set MobiusOverlaps.Cuts
namespace CutOverlaps
open Components
namespace Grid

universe uS

variable {A ι M : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {p : Process A} {ν : ι → Measure (Future A)}
    {ε η : ℝ} {e : Ends p ν ε η} [Monoid M] [MetricSpace M] {f : A → M}

structure Trial (e : Ends p ν ε η) (b N : ℕ) (F V : Cells (Path A)) (K d : ℝ) where
  j : ι
  β : ℝ
  a : Selection e j b N β
  S : Type uS
  [ms : MeasurableSpace S]
  shiftLaw : Measure S
  [prob : IsProbabilityMeasure shiftLaw]
  witness : Witness a shiftLaw F V K d

attribute [instance] Trial.ms Trial.prob

def SampleAt (f : A → M) (e : Ends p ν ε η) (u : Profile) (N : ℕ) : Prop :=
  ∀ b ≤ N, ∀ F V : Cells (Path A), (words A b).refines F →
    (productLabel f b).refines V →
    Accurate f b F (tolerance (magnitude N / 2)) →
    Apart f b V (tolerance (magnitude N ^ 4)) →
    Nonempty (Trial.{uS,_,_} e b N F V u.C (drop u N))

def SampleReports (f : A → M) (e : Ends p ν ε η) : Prop :=
  ∃ u, ∀ᶠ N in atTop, SampleAt.{uS,_,_,_} f e u N

theorem SampleReports.tree [∀ i, IsProbabilityMeasure (ν i)] (h : SampleReports f e) :
    TreeReports f e := by
  obtain ⟨u,all⟩ := h
  let K := max u.C (4*e.D)
  have hk : 0 ≤ K := le_trans u.cost (le_max_left _ _)
  refine ⟨{ u with C := constant K, cost := constant_nonneg hk },?_⟩
  filter_upwards [all] with N hn
  intro b hb F V word product acc apart
  obtain ⟨t⟩ := hn b hb F V word product acc apart
  exact ⟨t.j,t.witness.certificate.charge hk (drop_nonneg u N) word product⟩

end Grid

variable {A X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

theorem rate_from_samples (p : Process A) (hp : p.Positive)
    (f : A → Components.Action X) (g : Extension f Y) (S : ℝ)
    (b : ι → ℕ → ℤ) (k : ℕ) (R : ι → Set (Path A))
    {δ : ℝ} (hδ : 0 < δ) (hm : ∀ j, MeasurableSet (R j))
    (mass : ∀ j, δ ≤ (p.reference (b j) k).real (R j))
    {ε : ℝ} (hε : 0 < ε)
    (reports : ExpReports f p S)
    (tests : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ d : Ends p (selected p b k R) ε η, Grid.SampleReports f d)
    {B c₀ : ℝ} {ℓ : ℕ} (base : 1 ≤ B) (h₀ : 0 < c₀) (hℓ : 0 < ℓ)
    (sections : SectionLaw g B c₀ ℓ) :
    rateOf f p ≤ S := by
  letI := selected_probability p b k R hδ mass
  exact rate_transfer p hp f g S b k R hδ hm mass hε reports
    (tests.mono fun _ h d => (h d).tree) base h₀ hℓ sections

end CutOverlaps
