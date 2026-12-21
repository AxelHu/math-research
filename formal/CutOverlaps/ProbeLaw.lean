import CutOverlaps.LocalizedSampling

/-! The angle experiment, considered only after the constants in
localization are fixed. The D used for a test may be any sufficiently
large integer, chosen together with the sampling law. -/

noncomputable section
open Set Filter MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Geometric
open Components Phase

variable {A 𝕜 ι K : Type*} [NontriviallyNormedField 𝕜] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Fintype K]
    {g : A → 𝕜 → 𝕜} {I J : Set 𝕜} [CompactSpace I] [CompactSpace J]
    {r : RegularSystem g I J} {s : Presentation r.inner K} {p : Process A}
    {a R D₀ : ℕ} {B L θ : ℝ}

structure ProbeLaw (ι : Type*) (p : Process A) (r : RegularSystem g I J)
    (s : Presentation r.inner K) (θ : ℝ) (a R D₀ : ℕ) (L : ℝ) where
  cuts : ι → ℕ → ℤ
  k : ℕ
  events : ι → Set (Path A)
  δ : ℝ
  measurable : ∀ j, MeasurableSet (events j)
  positive : 0 < δ
  mass : ∀ j, δ ≤ (p.reference (cuts j) (k+1)).real (events j)
  D : ℕ
  large : D₀ ≤ D
  β : ℝ
  pos : 0 < β
  le : β ≤ 1
  tests : ∀ᶠ N : ℕ in atTop, ∀ b ≤ N, b = N ∨ a = 4 →
    Nonempty (ProbeSample p r s θ cuts k events b N a D R L β)

def ProbeLaw.law (h : ProbeLaw ι p r s θ a R D₀ L) (ha : 0 < a)
    (loc : Localization p r (a+3) R L (1/4))
    (base : 0 ≤ B) (loss : 0 ≤ L) (size : width A ≤ D₀) (enough : 1+L*(1+B) ≤ D₀)
    (bounded : ∀ b, ∀ u v : Path A, 0 < difference r.inner b u v →
      0 < difference r.outer b u v ∧ difference r.outer b u v ≤ (2:ℝ)^B) :
    Law ι p s θ a := by
  have high : (D₀:ℝ) ≤ h.D := Nat.cast_le.mpr h.large
  refine ⟨h.cuts,h.k+1,h.events,h.δ,h.measurable,h.positive,h.mass,h.D,size.trans high,
    h.β,h.pos,h.le,?_⟩
  filter_upwards [h.tests,loc,eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (1+B))]
    with N samples good n small
  intro b len kind
  obtain ⟨t⟩ := samples _ len kind
  exact ⟨t.sample (h.positive.trans_le (h.mass _)) (h.measurable _) ha
    base loss (enough.trans high) n small (bounded b) (good _ len)⟩

end CutOverlaps.Geometric
