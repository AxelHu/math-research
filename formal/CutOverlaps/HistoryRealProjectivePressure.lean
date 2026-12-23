import CutOverlaps.HistoryRealProjectiveSums
import DistinctPressure.DefectAllDimensions

/-! The real distinct-map pressure is the original-length pressure
in the complex tube, at each nonnegative exponent. -/
noncomputable section
open Set Filter Topology Metric RealMultipliers MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.Pressure DistinctPressure.Pressure.Interval
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets.IntervalCase
variable {A : Type*} {G : Generators A} {f : A → ℂ → ℂ} {Ω : Set ℂ} {K : Set unitInterval}
    {x y : ℂ} {n : ℕ}

namespace Bridge
variable (b : Bridge G)

open PacketGain Components
variable [Fintype A] [Nonempty A] {s : ℝ}

theorem pressure_eq (c : Core b.F (copy K))
    (an : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval) (hs : 0 ≤ s) :
    pressure (copy K) b.F s = G.family.system.pressure s := by
  obtain ⟨D⟩ := original_distortions G an
  have pos : 0 < D.maximum^s := Real.rpow_pos_of_pos (zero_lt_one.trans_le D.large) _
  have lim := G.family.system.tendsto_pressure hs
  apply le_antisymm
  · refine le_of_tendsto_of_tendsto' (c.limit hs) lim fun n => ?_
    exact div_le_div_of_nonneg_right
      (bits_le (c.Z_pos s n) (b.ratio c D hs n).1) (Nat.cast_nonneg _)
  have small : Tendsto (fun n : ℕ => Pressure.bits (D.maximum^s) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have high := small.add (c.limit hs)
  rw [zero_add] at high
  refine le_of_tendsto_of_tendsto' lim high fun n => ?_
  simp only [←add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact (bits_le (G.family.system.Z_pos s n) (b.ratio c D hs n).2).trans_eq
    (bits_mul pos (c.Z_pos s n))

theorem zero_iff (c : Core b.F (copy K))
    (an : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval) (hs : 0 ≤ s) :
    Defect.ZeroPressure G s ↔ pressure (copy K) b.F s = 0 := by
  rw [b.pressure_eq c an hs,Defect.zeroPressure_iff _ hs]

end Bridge

end CutOverlaps.History.Sets.IntervalCase
