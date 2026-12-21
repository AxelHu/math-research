import CutOverlaps.UniformAnnulus
import CutOverlaps.TaylorChart

/-! The same base point fixes the depth of every derivative
annulus and the center of each localized difference. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped NNReal
namespace CutOverlaps.Geometric
open Components Angles Phase Grid Avoid

variable {A 𝕜 K : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] [Fintype K]
    {g : A → 𝕜 → 𝕜} {I J : Set 𝕜} [CompactSpace I] [CompactSpace J]
    {r : RegularSystem g I J} {p : Process A} {c : ℕ → ℤ} {S U : Set (Path A)}
    {b N a D M k m l B L : ℕ} {θ d₁ : ℝ} {H : Word A m}
    {s : Presentation r.inner K} {f : Angles.Readout 𝕜 K} {e : Exponents d₁ (Fintype.card K)}

structure DyadicDraw (p : Process A) (s : Presentation r.inner K) (f : Angles.Readout 𝕜 K)
    (c : ℕ → ℤ) (k : ℕ) (S : Set (Path A)) (m l : ℕ)
    (e : Exponents d₁ (Fintype.card K)) (L : ℕ) where
  first : FirstCut c m (k+1)
  last : c k = ((m+l:ℕ):ℤ)
  screened : Screening m l S
  label : Cells (Word A l)
  entropy : ∀ y, ((Fintype.card K:ℝ)-e.δ)*L ≤
    Cells.entropy (angleLaw p c k S m l) univ (f.cells s L y) label

variable {w : DyadicDraw p s f c k S m l e L} {x : I}

def DyadicDraw.sample (w : DyadicDraw p s f c k S m l e L) (x : I)
    (bounds : Bands f s (Distortion.rank (l := l) g x) L B) :
    SlopeExperiment p s f c k S m l e L B :=
  ⟨w.first,w.last,w.screened,w.label,Distortion.rank g x,bounds,w.entropy⟩

structure DyadicChart (w : DyadicDraw p s f c k S m l e L)
    (x : I) (θ : ℝ) (H : Word A m) (U : Set (Path A)) (b N a D M B : ℕ) where
  factor : ℝ≥0
  lower : 1 ≤ (factor:ℝ)
  upper : (factor:ℝ) ≤ 2^(D*N)
  t : ℝ
  positive : 0 ≤ t
  slope : Fintype.card K * t ≤ e.τ
  estimates : ∀ j : ℕ, D*N ≤ j → 2*j+D*N ≤ M → ∀ u ∈ U,
    ∀ v ∈ U, permitted a N (difference r.outer b u v) (difference r.inner b u v) →
      tolerance ((j:ℝ)+width A*N) ≤ gap r.inner b (centerAt r H x) factor u v →
      gap r.inner b (centerAt r H x) factor u v ≤ tolerance j →
      Taylor s w.label θ M (block 0 b u) H (block 0 b v) (Distortion.rank g x) j L B t

def DyadicChart.taylor (h : DyadicChart w x θ H U b N a D M B)
    (bounds : Bands f s (Distortion.rank (l := l) g x) L B) (room : B*L ≤ D*N) :
    TaylorChart (w.sample x bounds) θ H U b N a D M :=
  ⟨x,h.factor,h.lower,h.upper,h.t,h.positive,h.slope,room,h.estimates⟩

end CutOverlaps.Geometric
