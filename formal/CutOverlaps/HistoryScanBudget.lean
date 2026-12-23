import CutOverlaps.HistoryScanStart

/-! Paying the geometric charges with a single fixed linear
budget. Constants from the diameter of I are absorbed before
the experiment begins. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

variable {J a v : ℕ} {θ : ℝ}

theorem fee_upper (positive : 0 ≤ θ) (small : θ ≤ 1)
    (base : (J:ℝ)+5 ≤ θ*n) (long : 0 < l) (cap : v ≤ a*l*n) :
    fee J l v n θ ≤ (2*(a:ℝ)+10)*θ*l*n := by
  have one : (1:ℝ) ≤ l := by exact_mod_cast long
  have pn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have top : (J:ℝ)+5 ≤ θ*l*n := by
    exact base.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right positive one) pn)
  have size : (J:ℝ)+3 ≤ (l:ℝ)*n := by
    have m := mul_le_mul_of_nonneg_right small pn
    linarith only [m,base,mul_le_mul_of_nonneg_right one pn]
  have cost : (J:ℝ)+v+3 ≤ ((a:ℝ)+1)*l*n := by
    have pay := Nat.cast_le (α := ℝ) |>.mpr cap
    push_cast at pay
    linarith only [size,pay]
  unfold fee
  linarith only [top,mul_le_mul_of_nonneg_left cost positive]

theorem reserve_room (θ : ℝ) (pos : 0 < θ) (J : ℕ) :
    ∀ᶠ n : ℕ in atTop, (J:ℝ)+5 ≤ θ*n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (((J:ℝ)+5)/θ))] with n high
  rw [mul_comm]
  exact (div_le_iff₀ pos).mp high


end CutOverlaps.History.Sets.Scan
