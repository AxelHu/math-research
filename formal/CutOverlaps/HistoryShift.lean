import CutOverlaps.HistoryGateGain

/-! Averaged growth of the real difference after choosing the
short shift uniformly. The bad levels include both end strips. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Shift
open Cells Phase
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {N J F c m n u v : ℕ} {δ ε : ℝ}
    {X Y W : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (τ : Measure W) [IsProbabilityMeasure τ]

variable {S : Type} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

def increment (τ : Measure W) [IsProbabilityMeasure τ] (Z : S → Bool → W → ℝ)
    (m F : ℕ) (s : S) :=
  GroupGain.H τ (m+F) (fun w => Z s false w - Z s true w) -
    GroupGain.H τ m (fun w => Z s false w - Z s true w)

def Mean (ρ : Measure S) (τ : Measure W) [IsProbabilityMeasure τ]
    (Z : S → Bool → W → ℝ) (N J F : ℕ) (δ ε : ℝ) :=
  ∃ bad : Finset ℕ, bad ⊆ Finset.range N ∧ (bad.card:ℝ) ≤ 4*ε/δ*N + J + F ∧
    ∀ m ∈ Finset.range N, m ∉ bad →
      J ≤ m ∧ m+F ≤ N ∧ (δ/2)*F ≤ ∫ s, increment τ Z m F s ∂ρ

def Controlled (g : X × Fin J → unitInterval → ℝ) (c : ℕ) :=
  ∀ x (j : Fin J) (u v : unitInterval), period (j.val+c)*dist u v ≤ dist (g (x,j) u) (g (x,j) v) ∧
    dist (g (x,j) u) (g (x,j) v) ≤ (2:ℝ)^c*period j.val*dist u v

end CutOverlaps.History.Shift
