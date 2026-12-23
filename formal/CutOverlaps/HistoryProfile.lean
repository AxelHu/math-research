import CutOverlaps.HistoryTailPacket
import CutOverlaps.GroupGainCondition

/-! The total positive deficit in short entropy increments.
Summation is over all starting levels 0,...,N−1. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Profile
open Cells Phase Tail

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l c e u v N : ℕ} {a b d δ ε t : ℝ}
    {D : Distortion.Data G.map Line.segment}

def deficit (μ : Measure unitInterval) (N J : ℕ) (δ : ℝ) :=
  ∑ v ∈ Finset.range N, max 0 (δ*J - (level μ (v+J) - level μ v))

def gap (μ : Measure unitInterval) (J : ℕ) (δ : ℝ) (v : ℕ) :=
  max 0 (δ*J - (level μ (v+J) - level μ v))

theorem zero_le_gap (μ : Measure unitInterval) (J : ℕ) (δ : ℝ) (v : ℕ) :
    0 ≤ gap μ J δ v := le_max_left _ _

theorem gap_le (μ : Measure unitInterval) [IsFiniteMeasure μ] (pos : 0 ≤ δ) (J v : ℕ) :
    gap μ J δ v ≤ δ*J := by
  have h : level μ v ≤ level μ (v+J) := H_mono (bins_nested (Nat.le_add_right v J))
  exact max_le (by positivity) (sub_le_self _ (sub_nonneg.mpr h))

variable {X Y Z : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {τ : Measure Z} [IsProbabilityMeasure τ]

def observed (μ : Measure X) (f : X → unitInterval) : Measure unitInterval := μ.map f

instance prob (f : X → unitInterval) : IsProbabilityMeasure (observed μ f) :=
  Measure.isProbabilityMeasure_map (measurable_of_finite f).aemeasurable

theorem projected (μ : Measure X) (f : X → unitInterval) :
    MeasurePreserving f μ (observed μ f) := ⟨measurable_of_finite f,rfl⟩

omit [Fintype X] [MeasurableSingletonClass X] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem mapped {π : X → Y} (mp : MeasurePreserving π μ ν) (f : Y → unitInterval) :
    observed μ (f ∘ π) = observed ν f := by
  rw [observed,observed,←Measure.map_map (measurable_of_finite f) mp.measurable,mp.map_eq]

def code (f : X → unitInterval) (v : ℕ) (x : X) := digit v 0 (f x).val

theorem on_code (μ : Measure X) [IsProbabilityMeasure μ] (f : X → unitInterval) (v : ℕ) :
    level (observed μ f) v = GroupGain.cost μ (code f v) := by
  rw [Tail.level,←pull (projected μ f)]
  have e : (bins v).read (projected μ f).measurable = Dictionary.label (code f v) :=
    Cells.ext fun _ => Set.ext fun _ => bins_eq _ _ _
  rw [e]
  rfl

theorem finer (f : X → unitInterval) (v J : ℕ) :
    (Dictionary.label (code f (v+J))).refines (Dictionary.label (code f v)) :=
  fun x y h => (bins_eq v (f x) (f y)).mp
    (bins_nested (Nat.le_add_right v J) _ ((bins_eq (v+J) (f x) (f y)).mpr h))

end CutOverlaps.History.Profile
