import CutOverlaps.HistoryDiskMarkers
import CutOverlaps.HistoryStagePrice

/-! Five scalar bins of (m+1)^2 choices cost at most
10 log₂(m+1), independently of the exterior report. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Disks
open Dictionary Cells Phase Ground
variable {A : Type*} {φ : A → ℂ → ℂ} {I : Set ℂ} {m s b E H F N : ℕ}
    {B : Fin s → List A} {a : List A} {J X : Type} {Y Z : Type*}
    {O : Type*} [Fintype O] [MeasurableSpace O] [MeasurableSingletonClass O]

def feeStamp (m : ℕ) := 10*Real.log (m+1)/Real.log 2

theorem stamp_cost (μ : Measure O) [IsProbabilityMeasure μ] (tag : O → Stamp m) :
    Dictionary.price μ tag ≤ feeStamp m := by
  refine (Route.choices μ tag).trans_eq ?_
  have c : Fintype.card (Stamp m) = (m+1)^10 := by
    simp only [Stamp,Cylinder.Bin,Fintype.card_prod,Fintype.card_fin]
    ring
  rw [c,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Real.log_pow,feeStamp]
  norm_num

theorem stamp_small {τ : ℝ} (p : 0 < τ) :
    ∀ᶠ m : ℕ in atTop, feeStamp m ≤ τ*m := by
  have p2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  filter_upwards [Cylinder.stamp_small (show 0 < 2*τ/5 by positivity)] with m h
  rw [Cylinder.feeStamp,div_le_iff₀ p2] at h
  rw [feeStamp,div_le_iff₀ p2]
  linarith

end CutOverlaps.History.Disks
