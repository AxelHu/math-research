import CutOverlaps.ProbeLift
import CutOverlaps.LayoutCut

/-! Coordinate and testing hypotheses on paths, with no
auxiliary random variable. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Grid
open Components Decision

universe uX

variable {A ι S : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [MeasurableSpace S]
    {p : Process A} {ν : ι → Measure (Future A)}
    {ε η β : ℝ} {b N : ℕ} {e : Ends p ν ε η} {j : ι}
    {a : Selection e j b N β} {σ : Measure S}
    {F V O : Cells (Path A)} {U : Set (Path A)}

structure Chart (a : Selection e j b N β) (V O : Cells (Path A)) (U : Set (Path A)) where
  X : Type uX
  [metric : PseudoMetricSpace X]
  x : Word A b → X
  lo : ℕ
  hi : ℕ
  order : lo ≤ hi
  narrow : spans x (block 0 b '' U) lo
  resolves : ∀ z ∈ U, ∀ y ∈ U, dist (x (block 0 b z)) (x (block 0 b y)) ≤ tolerance hi →
    y ∈ V.atPoint z
  probes : ∀ k, lo ≤ k → k < hi →
    AtBand (experiment p b (ν j)) a.WH O U (block 0 b) x k β (decisionFloor A N / 2)

attribute [instance] Chart.metric

def Chart.lift (c : Chart.{uX,_,_} a V O U) (σ : Measure S) [IsProbabilityMeasure σ] :
    Layout.{uX,_,_,_} a σ V (O.read measurable_fst) (Prod.fst ⁻¹' U) where
  X := c.X
  x := c.x
  lo := c.lo
  hi := c.hi
  order := c.order
  narrow := by
    rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩
    exact c.narrow _ ⟨z.1,hz,rfl⟩ _ ⟨w.1,hw,rfl⟩
  resolves z hz y hy := c.resolves z.1 hz y.1 hy
  probes k h t := (c.probes k h t).fst σ

def Charts (a : Selection e j b N β) (F V O : Cells (Path A)) :=
  ∀ z ∈ a.T, Nonempty (Chart.{uX,_,_} a V O ((F.pair a.H).atPoint z ∩ a.T))

theorem Charts.pieces (c : Charts.{uX,_,_} a F V O) (σ : Measure S)
    [IsProbabilityMeasure σ] : Pieces.{uX,_,_,_} a σ F V (O.read measurable_fst) := by
  intro z hz
  obtain ⟨l⟩ := c z.1 hz
  exact ⟨l.lift σ⟩

end CutOverlaps.Grid
