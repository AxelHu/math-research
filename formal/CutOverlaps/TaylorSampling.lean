import CutOverlaps.TaylorChart
import CutOverlaps.PackedSampling

/-! The angular partition is now fixed by the measured
derivatives. Only the geometric estimates and the entropy
lower bound remain in the experiment. -/

noncomputable section
open Set MeasureTheory Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Geometric
open Components Phase Grid Angles

variable {A 𝕜 ι K : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace 𝕜]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] [Fintype K]
    {g : A → 𝕜 → 𝕜} {I J : Set 𝕜} [CompactSpace I] [CompactSpace J]
    {r : RegularSystem g I J} {s : Presentation r.inner K} {p : Process A}
    {b N a D R k D₀ B W : ℕ} {L₀ θ d₁ : ℝ} {e : Exponents d₁ (Fintype.card K)}
    {c : ι → ℕ → ℤ} {S : ι → Set (Path A)} {f : Angles.Readout 𝕜 K}

structure TaylorSample (p : Process A) (s : Presentation r.inner K) (f : Angles.Readout 𝕜 K)
    (θ : ℝ) (c : ι → ℕ → ℤ) (k : ℕ) (S : ι → Set (Path A)) (b N a D R : ℕ)
    (L₀ : ℝ) (e : Exponents d₁ (Fintype.card K)) (W B : ℕ) where
  j : ι
  m : ℕ
  l : ℕ
  L : ℕ
  long : R*N ≤ m
  len : b+(m+l) ≤ D*N
  layer : W*N ≤ L
  positive : 0 < L
  sample : SlopeExperiment p s f (c j) k (S j) m l e L B
  geometry : ∀ F : Cells (Path A), (words A b).refines F →
    Accurate r.inner b F (period (2*(D*N))) → ∀ M : ℕ, ∀ x : Path A,
      Localized r (a+3) N b L₀ (block b m x) →
      Nonempty (TaylorChart sample θ (block b m x)
        ((F.pair (continuation A b m)).atPoint x) b N a D M)

structure TaylorLaw (ι : Type*) (p : Process A) (s : Presentation r.inner K)
    (f : Angles.Readout 𝕜 K) (θ : ℝ) (a R D₀ : ℕ) (L₀ : ℝ)
    (e : Exponents d₁ (Fintype.card K)) (W : ℕ) where
  cuts : ι → ℕ → ℤ
  k : ℕ
  events : ι → Set (Path A)
  δ : ℝ
  measurable : ∀ j, MeasurableSet (events j)
  positive : 0 < δ
  mass : ∀ j, δ ≤ (p.reference (cuts j) (k+1)).real (events j)
  D : ℕ
  large : D₀ ≤ D
  B : ℕ
  samples : ∀ᶠ N : ℕ in atTop, ∀ b ≤ N, b = N ∨ a = 4 →
    Nonempty (TaylorSample p s f θ cuts k events b N a D R L₀ e W B)

variable [CompleteSpace 𝕜] [BorelSpace 𝕜]

def TaylorSample.packed (t : TaylorSample p s f θ c k S b N a D R L₀ e W B) :
    PackedSample p r s θ c k S b N a D R L₀ e W (tileCost K B) (tileDegree K) := by
  refine ⟨t.j,t.m,t.l,t.L,t.long,t.len,t.layer,t.sample.draw t.positive,?_⟩
  intro F word accurate M x loc
  obtain ⟨h⟩ := t.geometry F word accurate M x loc
  exact ⟨h.packed t.positive⟩

def TaylorLaw.packed (t : TaylorLaw ι p s f θ a R D₀ L₀ e W) :
    PackedLaw ι p r s θ a R D₀ L₀ e W := by
  refine ⟨t.cuts,t.k,t.events,t.δ,t.measurable,t.positive,t.mass,t.D,t.large,
    tileCost K t.B,tileDegree K,?_⟩
  filter_upwards [t.samples] with N all
  intro b len kind
  obtain ⟨q⟩ := all _ len kind
  exact ⟨q.packed⟩

end CutOverlaps.Geometric
