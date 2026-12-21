import CutOverlaps.SlopeReading
import CutOverlaps.PolynomialScreen

/-! The derivative observation is the real grid applied to
the actual derivative and a fixed measurable readout. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Angles
open Components Phase Grid Avoid

variable {A 𝕜 K : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace 𝕜]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] [Fintype K]
    {g : A → 𝕜 → 𝕜} {I J : Set 𝕜} {r : RegularSystem g I J}
    {k m l B L : ℕ} {d₁ : ℝ} {e : Exponents d₁ (Fintype.card K)}
    {s : Presentation r.inner K} {p : Process A} {c : ℕ → ℤ} {S : Set (Path A)}
    {f : Readout 𝕜 K}

structure SlopeExperiment (p : Process A) (s : Presentation r.inner K) (f : Readout 𝕜 K)
    (c : ℕ → ℤ) (k : ℕ) (S : Set (Path A)) (m l : ℕ)
    (e : Exponents d₁ (Fintype.card K)) (L B : ℕ) where
  first : FirstCut c m (k+1)
  last : c k = ((m+l:ℕ):ℤ)
  screened : Screening m l S
  label : Cells (Word A l)
  rank : Word A l → ℕ
  bounds : Bands f s rank L B
  entropy : ∀ y, ((Fintype.card K:ℝ)-e.δ)*L ≤
    Cells.entropy (angleLaw p c k S m l) univ (f.cells s L y) label

variable [CompactSpace I] [CompleteSpace 𝕜] [BorelSpace 𝕜]

def SlopeExperiment.draw (w : SlopeExperiment p s f c k S m l e L B) (pos : 0 < L) :
    DerivativeDraw p c k S m l e (tileCost K B) (tileDegree K) L where
  first := w.first
  last := w.last
  screened := w.screened
  label := w.label
  angle := f.cells s L
  compare := f.compare s
  future := f.future s
  size y := global_tiles (w.bounds.size y) pos
  entropy := w.entropy

end CutOverlaps.Angles
