import CutOverlaps.PhaseTrial

/-! A deterministic translate works simultaneously for every
family of selected futures and every endpoint experiment. Only
the point tests and their two coordinate scales are needed in
the remote tree argument. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps
open Components
namespace Phase

universe uX

variable {A ι I X Y : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype I] [MetricSpace X] [CompactSpace X] [MetricSpace Y]
    {f : A → Action X} {p : Process A} {ν : ι → Measure (Future A)}
    {ε η θ : ℝ} {e : Ends p ν ε η} {s : Presentation f I}

def AtScale (s : Presentation f I) (θ : ℝ) (e : Ends p ν ε η) (C β : ℝ) (N : ℕ) : Prop :=
  ∀ b ≤ N, ∀ F V : Cells (Path A), (words A b).refines F →
    (productLabel f b).refines V →
    Accurate f b F (tolerance (magnitude N / 2)) →
    Apart f b V (tolerance (magnitude N ^ 4)) →
    Nonempty (Trial.{uX,_,_,_,_} s θ e b N F V C β)

def Reports (s : Presentation f I) (θ : ℝ) (e : Ends p ν ε η) : Prop :=
  ∃ C β : ℝ, 0 < β ∧ ∀ᶠ N in atTop, AtScale.{uX,_,_,_,_} s θ e C β N

theorem Reports.stationary (r : Reports.{uX,_,_,_,_} s θ e)
    (good : s.coding.Good p.law θ) (g : Extension f Y) :
    Grid.StationaryReports.{uX,0,_,_,_} f e := by
  obtain ⟨C,β,pos,h⟩ := r
  obtain ⟨D,room⟩ := g.room
  let K := max C (2*(Fintype.card I:ℝ))
  have hK : 0 ≤ K := le_trans (by positivity : 0 ≤ 2*(Fintype.card I:ℝ)) (le_max_right _ _)
  have all := Coding.all_recoveries (s.distortion room) good (show 2*Fintype.card I ≤ K from
    le_max_right _ _)
  refine ⟨s.coding.scales θ,K,β,count I,hK,pos,count_pos _,?_⟩
  filter_upwards [h,all,eventually_ge_atTop 2] with N hn recovers big
  intro b len F V word product acc apart
  obtain ⟨t⟩ := hn b len F V word product acc apart
  exact ⟨t.stationary big acc (le_max_left _ _) recovers⟩

theorem Reports.tree [∀ i, IsProbabilityMeasure (ν i)] (r : Reports s θ e)
    (good : s.coding.Good p.law θ) (g : Extension f Y) : TreeReports f e :=
  (r.stationary good g).tree

end Phase

variable {A X Y ι I : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] [Fintype I]

theorem rate_from_charts (p : Process A) (hp : p.Positive)
    (f : A → Components.Action X) (g : Extension f Y) (s : Phase.Presentation f I)
    {θ : ℝ} (good : s.coding.Good p.law θ) (S : ℝ)
    (b : ι → ℕ → ℤ) (k : ℕ) (R : ι → Set (Path A))
    {δ : ℝ} (hδ : 0 < δ) (hm : ∀ j, MeasurableSet (R j))
    (mass : ∀ j, δ ≤ (p.reference (b j) k).real (R j))
    {ε : ℝ} (hε : 0 < ε)
    (reports : ExpReports f p S)
    (tests : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ d : Ends p (selected p b k R) ε η, Phase.Reports s θ d)
    {B c₀ : ℝ} {ℓ : ℕ} (base : 1 ≤ B) (h₀ : 0 < c₀) (hℓ : 0 < ℓ)
    (sections : SectionLaw g B c₀ ℓ) :
    rateOf f p ≤ S :=
  rate_from_static_grids p hp f g S b k R hδ hm mass hε reports
    (tests.mono fun _ h d => (h d).stationary good g) base h₀ hℓ sections

end CutOverlaps
