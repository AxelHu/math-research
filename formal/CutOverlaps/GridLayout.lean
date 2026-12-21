import CutOverlaps.OrientCut
import CutOverlaps.Offers

/-! A fixed coordinate system on each report and short
continuation. The atom count in a test is the actual number
of spellings, including repeated products. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Grid
open Components Decision

universe uX

variable {A ι S : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [MeasurableSpace S]
    {p : Process A} {ν : ι → Measure (Future A)} [∀ i, IsProbabilityMeasure (ν i)]
    {ε η β : ℝ} {b N : ℕ} {e : Ends p ν ε η} {j : ι}
    {a : Selection e j b N β} {σ : Measure S} [IsProbabilityMeasure σ]
    {O : Cells (Path A × S)} {U D : Set (Path A × S)} {F V : Cells (Path A)}

def spelling (b : ℕ) (z : Path A × S) := block 0 b z.1

omit [Nonempty A] [∀ i, IsProbabilityMeasure (ν i)] in
theorem spelling_known (a : Selection e j b N β) :
    Indexing (a.WH.read measurable_fst) (spelling (S := S) b) := fun _ _ h => h.1

structure Layout (a : Selection e j b N β) (σ : Measure S) (V : Cells (Path A))
    (O : Cells (Path A × S)) (U : Set (Path A × S)) where
  X : Type uX
  [metric : PseudoMetricSpace X]
  x : Word A b → X
  lo : ℕ
  hi : ℕ
  order : lo ≤ hi
  narrow : spans x (spelling b '' U) lo
  resolves : ∀ z ∈ U, ∀ y ∈ U, dist (x (spelling b z)) (x (spelling b y)) ≤ tolerance hi →
    y.1 ∈ V.atPoint z.1
  probes : ∀ k, lo ≤ k → k < hi →
    AtBand ((experiment p b (ν j)).prod σ) (a.WH.read measurable_fst)
      O U (spelling b) x k β (decisionFloor A N / 2)

attribute [instance] Layout.metric

theorem solved_on {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {V : Cells Ω} {T D : Set Ω} (supp : ∀ᵐ z ∂μ, z ∈ T)
    (h : ∀ z ∈ D ∩ T, ∀ y ∈ D ∩ T, y ∈ V.atPoint z) : Solved μ V D :=
  supp.mono fun z hz zd => supp.mono fun y hy yd => h z ⟨zd,hz⟩ y ⟨yd,hy⟩

theorem Layout.band (l : Layout a σ V O U)
    (sub : D ∩ (Prod.fst ⁻¹' a.T) ⊆ U)
    (unsolved : ¬ Solved (a.sample.prod σ) (V.read measurable_fst) D) :
    ∃ k, l.lo ≤ k ∧ k < l.hi ∧ spans l.x (spelling b '' (D ∩ (Prod.fst ⁻¹' a.T))) k ∧
      ¬ spans l.x (spelling b '' (D ∩ (Prod.fst ⁻¹' a.T))) (k+1) := by
  have inc := image_mono (f := spelling b) sub
  refine last_span l.order (fun i hi j hj => l.narrow i (inc hi) j (inc hj)) ?_
  intro h
  apply unsolved
  refine solved_on (a.supported σ) ?_
  intro z hz y hy
  exact l.resolves z (sub hz) y (sub hy)
    (h _ (mem_image_of_mem _ hz) _ (mem_image_of_mem _ hy))

end CutOverlaps.Grid
