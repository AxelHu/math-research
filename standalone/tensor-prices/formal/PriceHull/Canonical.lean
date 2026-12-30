module

public import PriceHull.Minimal
public import PriceHull.ZoomPrice

/-!
# Canonical interface using actual metric and price limits

For finitely many slots, transport constructs limit prices on the same
metric quotient for all tests. Only the convex-region diagonal law on
this rescaling is needed from the spectral limit theorems.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Hull
open MeasureTheory Set Filter Topology

variable {E X I J U : Type} [MetricSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Nonempty I] [Fintype J] [MeasurableSpace E]

/-- The specialized external spectral input. The Gaussian measure absorbs
the constant for a binary label. It suffices that the label law hold on
convex regions of the canonical pointed limit, separately for each tag.
See ATG Proposition 3.3 and Theorem 4.2. -/
def ZoomDiagonal (μ : Measure (Ambient E)) (P : Prices U (I ⊕ J) X) (tag : J → U) : Prop :=
  ∀ (o : X) j, ∃ width : (I → Zoom o) → Zoom o → ℝ, FlatWidths μ width ∧
    ∀ x z, zoomPrice P o (tag j) (pair x z) = width x (z j)

/-- Construct the limit package used for every center in a realization.
The assumptions concern the original CN inequality, convexity, transport,
and the external diagonal law. -/
theorem construct_tangent {μ : Measure (Ambient E)} {P : Prices U (I ⊕ J) X}
    {tag : J → U} {C : CN X} (hc : ConvexPrices C P) (hm : Transport P)
    (hw : ZoomDiagonal μ P tag) (o : X) :
    ∃ (Y : Type) (_ : MetricSpace Y) (T : Tangent o Y), Nonempty (TangentValues μ T P tag) :=
  ⟨Zoom o, inferInstance, pointedTangent C o,
    ⟨⟨zoomPrice P o, zoom_price_limit C o hc hm, hw o⟩⟩⟩

/-- Concrete hypotheses on one extension, without an existential metric
or functional limit assumption. -/
structure Geometry (μ : Measure (Ambient E)) (x : I → E)
    (H : Prices U (I ⊕ J) E) (p : U → ℝ) (X : Type) [MetricSpace X] where
  cn : CN X
  chart : E → X
  flat : FlatOn chart (hull x)
  aux : J → X
  price : Prices U (I ⊕ J) X
  convex : ConvexPrices cn price
  transport : Transport price
  agrees : ∀ A q, (∀ k, q k ∈ hull x) → price A (chart ∘ q) = H A q
  value : ∀ A, price A (pair (chart ∘ x) aux) = p A
  tag : J → U
  anchor : I
  same : ∀ j, p (tag j) ≤ H (tag j) (pair x (fun _ => x anchor))
  labels : ZoomDiagonal μ price tag

variable {x : I → E} {H : Prices U (I ⊕ J) E} {p : U → ℝ} {μ : Measure (Ambient E)}

def Geometry.realization (G : Geometry μ x H p X) : Realization μ x H p X where
  cn := G.cn
  chart := G.chart
  flat := G.flat
  aux := G.aux
  price := G.price
  convex := G.convex
  agrees := G.agrees
  value := G.value
  tag := G.tag
  anchor := G.anchor
  same := G.same
  tangents a _ := construct_tangent G.convex G.transport G.labels (G.chart a)

variable [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsOpenPosMeasure]

theorem geometric_domination (hint : Integrable (fun g => ‖g‖) μ)
    (ho : (interior (hull x)).Nonempty) (hH : Homogeneous H)
    (G : Geometry μ x H p X) :
    ∃ z, Admissible x z ∧ ∀ A, H A (pair x z) ≤ p A :=
  simultaneous_domination hint ho hH G.realization

/-- Supply geodesic realization and a placement test, then obtain the
system used by the minimum and minimality theorems. -/
def geometric_system (hint : Integrable (fun g => ‖g‖) μ)
    (ho : (interior (hull x)).Nonempty) (hH : Homogeneous H)
    {extensions : Set (U → ℝ)}
    (hplaced : ∀ z, Admissible x z → evaluation H x z ∈ extensions)
    (external : ∀ p ∈ extensions, ∃ (X : Type) (_ : MetricSpace X),
      Nonempty (Geometry μ x H p X)) : FlatSystem H x extensions where
  interior_nonempty := ho
  homogeneous := hH
  placed := hplaced
  μ := μ
  positive := inferInstance
  moment := hint
  represented p hp := by
    obtain ⟨X,m,⟨G⟩⟩ := external p hp
    exact ⟨X,m,⟨G.realization⟩⟩

end PhasePrices.Hull
