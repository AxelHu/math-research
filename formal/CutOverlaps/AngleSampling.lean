import CutOverlaps.AngleChart
import CutOverlaps.ProbeLaw

/-! Construct the former probe input from screened samples.
All event choices are functions of the chart and the common flag. -/

noncomputable section
open Set MeasureTheory Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Geometric
open Components Phase Grid Angles

variable {A 𝕜 ι K : Type*} [NontriviallyNormedField 𝕜] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Fintype K]
    {g : A → 𝕜 → 𝕜} {I J : Set 𝕜} [CompactSpace I] [CompactSpace J]
    {r : RegularSystem g I J} {s : Presentation r.inner K} {p : Process A}
    {b N a D R k D₀ : ℕ} {L β θ : ℝ}
    {c : ι → ℕ → ℤ} {S : ι → Set (Path A)}

structure AngleSample (p : Process A) (r : RegularSystem g I J) (s : Presentation r.inner K)
    (θ : ℝ) (c : ι → ℕ → ℤ) (k : ℕ) (S : ι → Set (Path A)) (b N a D R : ℕ) (L β : ℝ) where
  j : ι
  m : ℕ
  l : ℕ
  long : R*N ≤ m
  len : b+(m+l) ≤ D*N
  draw : Draw p (c j) k (S j) m l β
  geometry : ∀ F : Cells (Path A), (words A b).refines F →
    Accurate r.inner b F (period (2*(D*N))) → ∀ M : ℕ, ∀ z : Path A,
      Localized r (a+3) N b L (block b m z) →
      Nonempty (AngleChart r draw s.coding θ (block b m z)
        ((F.pair (continuation A b m)).atPoint z) b N a D M)

def AngleSample.probes (t : AngleSample p r s θ c k S b N a D R L β) :
    ProbeSample p r s θ c k S b N a D R L β where
  j := t.j
  m := t.m
  n := t.m+t.l
  long := t.long
  short := Nat.le_add_right _ _
  len := t.len
  first := t.draw.first
  tail := t.draw.screened.after
  observe := by
    intro F word accurate M
    refine ⟨t.draw.flag b,t.draw.flag_measurable b,?_⟩
    intro z loc
    obtain ⟨chart⟩ := t.geometry F word accurate M z loc
    exact ⟨chart.probes (fun _ hv => hv.2)⟩

structure AngleLaw (ι : Type*) (p : Process A) (r : RegularSystem g I J)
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
  samples : ∀ᶠ N : ℕ in atTop, ∀ b ≤ N, b = N ∨ a = 4 →
    Nonempty (AngleSample p r s θ cuts k events b N a D R L β)

def AngleLaw.probes (t : AngleLaw ι p r s θ a R D₀ L) : ProbeLaw ι p r s θ a R D₀ L := by
  refine ⟨t.cuts,t.k,t.events,t.δ,t.measurable,t.positive,t.mass,t.D,t.large,t.β,t.pos,t.le,?_⟩
  filter_upwards [t.samples] with N all
  intro b size kind
  obtain ⟨sample⟩ := all b size kind
  exact ⟨sample.probes⟩

end CutOverlaps.Geometric
