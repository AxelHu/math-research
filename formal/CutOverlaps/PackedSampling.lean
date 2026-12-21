import CutOverlaps.PackedChart
import CutOverlaps.AngleSampling

/-! Turn the asymptotic profile and local geometric data into
an angle experiment. The length can be selected separately at
every word length, including all short remote-scale tests. -/

noncomputable section
open Set MeasureTheory Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Geometric
open Components Phase Grid Angles

variable {A 𝕜 ι K : Type*} [NontriviallyNormedField 𝕜] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Fintype K]
    {g : A → 𝕜 → 𝕜} {I J : Set 𝕜} [CompactSpace I] [CompactSpace J]
    {r : RegularSystem g I J} {s : Presentation r.inner K} {p : Process A}
    {b N a D R k D₀ z W : ℕ} {L₀ θ d₁ d₀ C : ℝ} {e : Exponents d₁ d₀}
    {c : ι → ℕ → ℤ} {S : ι → Set (Path A)}

structure PackedSample (p : Process A) (r : RegularSystem g I J) (s : Presentation r.inner K)
    (θ : ℝ) (c : ι → ℕ → ℤ) (k : ℕ) (S : ι → Set (Path A)) (b N a D R : ℕ)
    (L₀ : ℝ) (e : Exponents d₁ d₀) (W : ℕ) (C : ℝ) (z : ℕ) where
  j : ι
  m : ℕ
  l : ℕ
  L : ℕ
  long : R*N ≤ m
  len : b+(m+l) ≤ D*N
  layer : W*N ≤ L
  draw : DerivativeDraw p (c j) k (S j) m l e C z L
  geometry : ∀ F : Cells (Path A), (words A b).refines F →
    Accurate r.inner b F (period (2*(D*N))) → ∀ M : ℕ, ∀ x : Path A,
      Localized r (a+3) N b L₀ (block b m x) →
      Nonempty (PackedChart r draw s.coding θ (block b m x)
        ((F.pair (continuation A b m)).atPoint x) b N a D M)

def PackedSample.angles (t : PackedSample p r s θ c k S b N a D R L₀ e W C z)
    (meas : MeasurableSet (S t.j)) (mass : 0 < (p.reference (c t.j) (k+1)).real (S t.j))
    (budget : Budget e (rare A) C z t.L N) (prof : Profile p s.coding t.L (e.d*t.L) e.β) :
    AngleSample p r s θ c k S b N a D R L₀ e.β := by
  refine ⟨t.j,t.m,t.l,t.long,t.len,t.draw.draw meas mass budget,?_⟩
  intro F word accurate M x loc
  obtain ⟨h⟩ := t.geometry F word accurate M x loc
  exact ⟨h.chart meas mass budget prof⟩

structure PackedLaw (ι : Type*) (p : Process A) (r : RegularSystem g I J)
    (s : Presentation r.inner K) (θ : ℝ) (a R D₀ : ℕ) (L₀ : ℝ)
    (e : Exponents d₁ d₀) (W : ℕ) where
  cuts : ι → ℕ → ℤ
  k : ℕ
  events : ι → Set (Path A)
  δ : ℝ
  measurable : ∀ j, MeasurableSet (events j)
  positive : 0 < δ
  mass : ∀ j, δ ≤ (p.reference (cuts j) (k+1)).real (events j)
  D : ℕ
  large : D₀ ≤ D
  C : ℝ
  z : ℕ
  samples : ∀ᶠ N : ℕ in atTop, ∀ b ≤ N, b = N ∨ a = 4 →
    Nonempty (PackedSample p r s θ cuts k events b N a D R L₀ e W C z)

def PackedLaw.angles (t : PackedLaw ι p r s θ a R D₀ L₀ e W)
    (prof : UniformProfile p s.coding d₁) (pos : 0 < W)
    (pay : ∀ᶠ L : ℕ in atTop, ∀ N : ℕ, W*N ≤ L → Budget e (rare A) t.C t.z L N) :
    AngleLaw ι p r s θ a R D₀ L₀ := by
  refine ⟨t.cuts,t.k,t.events,t.δ,t.measurable,t.positive,t.mass,t.D,t.large,e.β,
    e.hit,e.small,?_⟩
  obtain ⟨n,stable⟩ := eventually_atTop.1 (pay.and (prof.eventual e))
  filter_upwards [t.samples,eventually_ge_atTop n] with N samples large
  intro b size kind
  obtain ⟨h⟩ := samples b size kind
  have le : N ≤ W*N := by simpa using Nat.mul_le_mul_right N (show 1 ≤ W from pos)
  obtain ⟨bd,profile⟩ := stable h.L (large.trans (le.trans h.layer))
  exact ⟨h.angles (t.measurable _) (t.positive.trans_le (t.mass _))
    (bd _ h.layer) profile⟩

end CutOverlaps.Geometric
