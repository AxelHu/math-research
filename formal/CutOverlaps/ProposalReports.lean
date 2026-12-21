import CutOverlaps.OfferTrial

/-! From one-step tests under the unrestricted reference law to
the comparison for the rate of distinct products. The scale used
by the binary predictor is automatic at fixed β. -/

noncomputable section
open MeasureTheory Filter Topology Set MobiusOverlaps.Cuts
namespace CutOverlaps
open Components
namespace Grid

universe uS

variable {A ι M : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {p : Process A} {ν : ι → Measure (Future A)}
    {ε η : ℝ} {e : Ends p ν ε η} [Monoid M] [MetricSpace M] {f : A → M}

def ProposalAt (f : A → M) (e : Ends p ν ε η) (u : Profile) (β : ℝ) (N : ℕ) : Prop :=
  ∀ b ≤ N, ∀ F V : Cells (Path A), (words A b).refines F →
    (productLabel f b).refines V →
    Accurate f b F (tolerance (magnitude N / 2)) →
    Apart f b V (tolerance (magnitude N ^ 4)) →
    Nonempty (OfferTrial.{uS,_,_} e b N F V u.C (drop u N) β)

def ProposalReports (f : A → M) (e : Ends p ν ε η) : Prop :=
  ∃ u, ∃ β : ℝ, 0 < β ∧ ∀ᶠ N in atTop, ProposalAt.{uS,_,_,_} f e u β N

theorem large_scale {β : ℝ} (hb : 0 < β) :
    ∀ᶠ N : ℕ in atTop, 48 ≤ β*(1+2*(N:ℝ)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (48 / β)
  filter_upwards [eventually_ge_atTop n] with N hN
  have h : (n:ℝ) ≤ N := by exact_mod_cast hN
  rw [mul_comm]
  exact (div_le_iff₀ hb).mp (hn.le.trans (by linarith only [h,Nat.cast_nonneg (α := ℝ) N]))

theorem ProposalReports.samples [∀ i, IsProbabilityMeasure (ν i)]
    (h : ProposalReports.{uS,_,_,_} f e) : SampleReports.{uS,_,_,_} f e := by
  obtain ⟨u,β,hb,all⟩ := h
  refine ⟨{ u with C := max u.C (24/β), cost := u.cost.trans (le_max_left _ _) },?_⟩
  filter_upwards [all,large_scale hb] with N hn scale
  intro b len F V word product acc apart
  obtain ⟨t⟩ := hn b len F V word product acc apart
  exact ⟨t.trial word scale⟩

theorem ProposalReports.tree [∀ i, IsProbabilityMeasure (ν i)] (h : ProposalReports f e) :
    TreeReports f e := h.samples.tree

end Grid

variable {A X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

theorem rate_from_proposals (p : Process A) (hp : p.Positive)
    (f : A → Components.Action X) (g : Extension f Y) (S : ℝ)
    (b : ι → ℕ → ℤ) (k : ℕ) (R : ι → Set (Path A))
    {δ : ℝ} (hδ : 0 < δ) (hm : ∀ j, MeasurableSet (R j))
    (mass : ∀ j, δ ≤ (p.reference (b j) k).real (R j))
    {ε : ℝ} (hε : 0 < ε)
    (reports : ExpReports f p S)
    (tests : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ d : Ends p (selected p b k R) ε η, Grid.ProposalReports f d)
    {B c₀ : ℝ} {ℓ : ℕ} (base : 1 ≤ B) (h₀ : 0 < c₀) (hℓ : 0 < ℓ)
    (sections : SectionLaw g B c₀ ℓ) :
    rateOf f p ≤ S := by
  letI := selected_probability p b k R hδ mass
  exact rate_from_samples p hp f g S b k R hδ hm mass hε reports
    (tests.mono fun _ h d => (h d).samples) base h₀ hℓ sections

end CutOverlaps
