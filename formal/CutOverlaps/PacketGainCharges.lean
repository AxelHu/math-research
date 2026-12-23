import CutOverlaps.PacketGainBaseForward

/-! Add inverse Lipschitz costs in bits on the closed interval.
The derivative inequality includes both endpoints, by passing to
secants taken inside the interval. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise Topology

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k : ℕ} {B : Type*}
    {u v : unitInterval → unitInterval} {a b : ℝ}

def Charge (u : unitInterval → unitInterval) (a : ℝ) : Prop :=
  ∀ x y, dist x y ≤ (2:ℝ)^a * dist (u x) (u y)

theorem Charge.weaken (h : Charge u a) (more : a ≤ b) : Charge u b :=
  fun x y => (h x y).trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) more) dist_nonneg)

theorem Charge.comp (hu : Charge u a) (hv : Charge v b) :
    Charge (u ∘ v) (a+b) := by
  intro x y
  rw [add_comm,Real.rpow_add (by norm_num : (0:ℝ)<2),mul_assoc]
  exact (hv x y).trans (mul_le_mul_of_nonneg_left (hu _ _) (by positivity))

theorem Charge.id : Charge id 0 := by
  intro x y
  simp

theorem pow_bits {r : ℝ} (pos : 0 < r) : (2:ℝ)^Pressure.bits r = r := by
  rw [Pressure.bits,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
    mul_div_cancel₀ _ Pressure.log_two_pos.ne',Real.exp_log pos]

theorem Charge.derivative {f : ℝ → ℝ} (h : Charge u a) (hf : Extends u f) (x : unitInterval) :
    1 ≤ (2:ℝ)^a * |deriv f x| := by
  have lim := hasDerivWithinAt_iff_tendsto_slope.mp
    ((hf.diff x x.property).hasDerivAt.hasDerivWithinAt (s := unitInterval))
  haveI := accPt_principal_iff_nhdsWithin.mp
    (uniqueDiffOn_Icc_zero_one x x.property).accPt
  apply ge_of_tendsto (lim.abs.const_mul ((2:ℝ)^a))
  filter_upwards [self_mem_nhdsWithin] with y hy
  have neq : y ≠ (x:ℝ) := hy.2
  have val := h (⟨y,hy.1⟩ : unitInterval) x
  rw [Subtype.dist_eq,Subtype.dist_eq,Real.dist_eq,Real.dist_eq,hf.agrees,hf.agrees] at val
  rw [slope_def_field,abs_div,←mul_div_assoc]
  apply (le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr neq))).mpr
  rw [one_mul]
  exact val

theorem Charge.loss {f : ℝ → ℝ} (h : Charge u a) (hf : Extends u f) (x : unitInterval) :
    Source.loss f x ≤ a := by
  have lower := h.derivative hf x
  have pos : 0 < |deriv f x| := pos_of_mul_pos_right (zero_lt_one.trans_le lower)
    (by positivity)
  have high := Real.log_nonneg lower
  rw [Real.log_mul (by positivity) pos.ne',Real.log_rpow (by norm_num : (0:ℝ)<2)] at high
  rw [Source.loss,Real.norm_eq_abs,CutOverlaps.bits]
  exact (div_le_iff₀ Pressure.log_two_pos).mpr (by linarith only [high])

end DistinctPressure.PacketGain
