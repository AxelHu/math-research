import CutOverlaps.DyadicChart
import CutOverlaps.TaylorSampling

/-! The dyadic sample needs a length bound on G and the
entropy of the actual derivative grid. It no longer supplies
any rank, annulus or derivative-coordinate estimates. -/

noncomputable section
open Set MeasureTheory Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Geometric
open Components Phase Grid Angles

variable {A 𝕜 ι K : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] [Fintype K]
    {g : A → 𝕜 → 𝕜} {I J : Set 𝕜} [CompactSpace I] [CompactSpace J]
    {r : RegularSystem g I J} {s : Presentation r.inner K} {p : Process A}
    {b N a D R k D₀ B T W : ℕ} {L₀ θ d₁ : ℝ} {e : Exponents d₁ (Fintype.card K)}
    {c : ι → ℕ → ℤ} {S : ι → Set (Path A)} {f : Angles.Readout 𝕜 K}
    {x : I} {B₀ : ℕ → ℕ}

structure DyadicSample (p : Process A) (s : Presentation r.inner K) (f : Angles.Readout 𝕜 K)
    (x : I) (θ : ℝ) (c : ι → ℕ → ℤ) (k : ℕ) (S : ι → Set (Path A)) (b N a D R : ℕ)
    (L₀ : ℝ) (e : Exponents d₁ (Fintype.card K)) (W T B : ℕ) where
  j : ι
  m : ℕ
  l : ℕ
  L : ℕ
  long : R*N ≤ m
  len : b+(m+l) ≤ D*N
  layer : W*N ≤ L
  positive : 0 < L
  width : l ≤ T*L
  room : B*L ≤ D*N
  draw : DyadicDraw p s f (c j) k (S j) m l e L
  geometry : ∀ F : Cells (Path A), (words A b).refines F →
    Accurate r.inner b F (period (2*(D*N))) → ∀ M : ℕ, ∀ y : Path A,
      Localized r (a+3) N b L₀ (block b m y) →
      Nonempty (DyadicChart draw x θ (block b m y)
        ((F.pair (continuation A b m)).atPoint y) b N a D M B)

structure DyadicLaw (ι : Type*) (p : Process A) (s : Presentation r.inner K)
    (f : Angles.Readout 𝕜 K) (x : I) (θ : ℝ) (a R D₀ : ℕ) (L₀ : ℝ)
    (e : Exponents d₁ (Fintype.card K)) (W : ℕ) (B₀ : ℕ → ℕ) where
  cuts : ι → ℕ → ℤ
  k : ℕ
  events : ι → Set (Path A)
  δ : ℝ
  measurable : ∀ j, MeasurableSet (events j)
  positive : 0 < δ
  mass : ∀ j, δ ≤ (p.reference (cuts j) (k+1)).real (events j)
  D : ℕ
  large : D₀ ≤ D
  T : ℕ
  B : ℕ
  slack : B₀ T ≤ B
  samples : ∀ᶠ N : ℕ in atTop, ∀ b ≤ N, b = N ∨ a = 4 →
    Nonempty (DyadicSample p s f x θ cuts k events b N a D R L₀ e W T B)

def DyadicSample.taylor (t : DyadicSample p s f x θ c k S b N a D R L₀ e W T B)
    (bounds : Bands f s (Distortion.rank (l := t.l) g x) t.L B) :
    TaylorSample p s f θ c k S b N a D R L₀ e W B := by
  refine ⟨t.j,t.m,t.l,t.L,t.long,t.len,t.layer,t.positive,t.draw.sample x bounds,?_⟩
  intro F word accurate M y loc
  obtain ⟨h⟩ := t.geometry F word accurate M y loc
  exact ⟨h.taylor bounds t.room⟩

def DyadicLaw.taylor (t : DyadicLaw ι p s f x θ a R D₀ L₀ e W B₀)
    (uniform : ∀ T : ℕ, ∀ B ≥ B₀ T, ∀ l L : ℕ, l ≤ T*L → 0 < L →
      Bands f s (Distortion.rank (l := l) g x) L B) :
    TaylorLaw ι p s f θ a R D₀ L₀ e W := by
  refine ⟨t.cuts,t.k,t.events,t.δ,t.measurable,t.positive,t.mass,t.D,t.large,t.B,?_⟩
  filter_upwards [t.samples] with N all
  intro b len kind
  obtain ⟨q⟩ := all _ len kind
  exact ⟨q.taylor (uniform t.T t.B t.slack q.l q.L q.width q.positive)⟩

end CutOverlaps.Geometric
