import CutOverlaps.PlaceSelectPortShape
import CutOverlaps.PacketGainStageProduct

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Port
open Shield Cells Dictionary DistinctPressure.PacketGain
namespace Kit

variable {s j t h b E N J M : ℕ} [NeZero s] [NeZero j] (k : Kit A s j t h)
    {X : Type} [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {W : Plan φ I M} (Q : Slotted W.S) (u : Target φ I M n X)
    (κ : Measure X) [IsProbabilityMeasure κ]

local notation "T₀" => k.box.draw u Q κ m
local notation "X₀" => k.box.target (m := m) u Q κ
local notation "E₀" => k.box.outside (m := m) u Q κ
local notation "V₀" => k.box.copies (m := m) u Q κ

private theorem nonneg {Z : Type} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] : 0 ≤ Dictionary.price μ id :=
  entropy_nonneg _ MeasurableSet.univ _ _

theorem income {a : ℝ} {B W₀ : ℕ} (head : a*(B*n:ℝ) ≤ Dictionary.price k.H.ν id)
    (gate : a*(W₀*n:ℝ) ≤ Dictionary.price k.γ id) :
    a*((B+W₀:ℕ)*n:ℝ) ≤ Dictionary.price k.box.ν id := by
  change _ ≤ Dictionary.price (k.ρ.prod (k.γ.prod (Cylinder.coin s))) id
  rw [Stage.independent_price k.ρ _,Stage.independent_price k.γ _,
    Stage.independent_price (Clock.dialLaw t h) k.beginLaw,
    Stage.independent_price (Cylinder.coin s) ((Oriented.selector j).prod ((Cylinder.coin s).prod k.H.ν)),
    Stage.independent_price (Oriented.selector j) _,Stage.independent_price (Cylinder.coin s) k.H.ν,
    Nat.cast_add]
  linarith only [head,gate,nonneg (Clock.dialLaw t h),nonneg (Cylinder.coin s),
    nonneg (Oriented.selector j)]

end Kit
end Port

end CutOverlaps.History.Sets
