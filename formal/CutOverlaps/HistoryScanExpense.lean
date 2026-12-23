import CutOverlaps.HistoryScanSingle
import CutOverlaps.HistoryDiskRate

/-! The logarithmic size of a word is measured at zero. Both
the distortion and the conversion from length to bits come
from the original univalent family. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

open Disks RealMultipliers
variable [Fintype A] (g : Ground F K D I V i r)
include g
local notation "W" => RealMultipliers.word φ

omit [Fintype A] g in
theorem allowance {x : ℝ} (p : 0 < x) : tolerance (bits x) = x := by
  have id : -bits x = DistinctPressure.Pressure.bits x := by
    rw [bits,DistinctPressure.Pressure.bits,neg_div,neg_neg]
  rw [tolerance,id,pow_bits p]

omit [Fintype A] g in
theorem anti {x y : ℝ} (p : 0 < x) (h : x ≤ y) : bits y ≤ bits x :=
  div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log p h)) log_two_pos.le

omit [Fintype A] g in
theorem scale_bits (j : ℕ) : bits (period j) = j := by
  rw [period,tolerance_nat,one_div,inv_pow,←one_div]
  simpa using Clock.binary_price j

def speed (g : Ground F K D I V i r) := bits g.data.ρ

theorem speed_pos : 0 < speed g :=
  div_pos (neg_pos.mpr (Real.log_neg g.data.small.1 g.data.small.2)) log_two_pos

theorem shrink (w : List A) {z : ℂ} (hz : z ∈ V) :
    ‖deriv (W w) z‖ ≤ g.data.ρ^w.length := by
  letI : Nonempty A := ⟨i⟩
  obtain ⟨v,eq⟩ := one_block φ (w := w) rfl
  rw [←eq]
  exact g.data.derivative_upper _ (extend v) hz

theorem expense (w : List A) {z : ℂ} (hz : z ∈ V) :
    (w.length:ℝ)*speed g ≤ bits ‖deriv (W w) z‖ ∧
      bits ‖deriv (W w) z‖ ≤ (g.P:ℝ)*w.length := by
  have start := anti (g.large w hz) (shrink g w hz)
  have end' := anti (period_pos _) (g.slope w hz).1
  rw [scale_bits,Nat.cast_mul] at end'
  refine ⟨le_trans ?_ start,end'⟩
  rw [speed,bits,bits,Real.log_pow]
  exact le_of_eq (by ring)

def distortion (g : Ground F K D I V i r) :=
  DistinctPressure.Pressure.bits (g.data.maximum^2)

theorem distortion_nn : 0 ≤ distortion g :=
  div_nonneg (Real.log_nonneg (one_le_pow₀ g.data.large)) log_two_pos.le


end CutOverlaps.History.Sets.Scan
