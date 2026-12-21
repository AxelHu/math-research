import CutOverlaps.MeasuredChart

/-! The angular hypothesis concerns the derivative of a sampled
word and a coarse observation of the map. It has no reference
to later tests, proposals, or the entropy of the original reports. -/

noncomputable section
open Set MeasureTheory Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Geometric
open Components Phase Angles Avoid TestGeometry

variable {𝕜 A K : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Fintype K]
    {g : A → 𝕜 → 𝕜} {I J : Set 𝕜} {r : RegularSystem g I J}
    {s : Presentation r.inner K} {f : Angles.Readout 𝕜 K} {p : Process A}
    {L k T m : ℕ} {ε κ d₁ : ℝ}

structure AngularDraw (p : Process A) (s : Presentation r.inner K) (f : Angles.Readout 𝕜 K)
    (ε κ : ℝ) (T k m L : ℕ) where
  cuts : ℕ → ℤ
  event : Set (Path A)
  measurable : MeasurableSet event
  mass : κ ≤ (p.reference cuts (k+1)).real event
  l : ℕ
  width : l ≤ T*L
  first : FirstCut cuts m (k+1)
  last : cuts k = ((m+l:ℕ):ℤ)
  screened : Screening m l event
  label : Cells (Word A l)
  tight : Tight s label L
  entropy : ∀ y, ((Fintype.card K:ℝ)-ε)*L ≤
    Cells.entropy (angleLaw p cuts k event m l) univ (f.cells s L y) label

def AngularInput (p : Process A) (s : Presentation r.inner K) (f : Angles.Readout 𝕜 K) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ κ : ℝ, 0 < κ ∧ ∃ T k : ℕ,
    ∀ᶠ L : ℕ in atTop, ∀ m : ℕ, Nonempty (AngularDraw p s f ε κ T k m L)

def AngularDraw.dyadic (e : Exponents d₁ (Fintype.card K))
    (q : AngularDraw p s f e.δ κ T k m L) :
    DyadicDraw p s f q.cuts k q.event m q.l e L :=
  ⟨q.first,q.last,q.screened,q.label,q.entropy⟩

end CutOverlaps.Geometric
