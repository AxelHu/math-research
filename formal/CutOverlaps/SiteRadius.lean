import CutOverlaps.SiteFee

/-! The scale is chosen by the proposal, before seeing its
rival. The lower and upper exponents can meet the dyadic
endpoints without a convention for ties. -/

noncomputable section
open Filter
namespace CutOverlaps.Guarded
open Components Angles Grid Phase TestGeometry Distortion

variable {q a b h : ℝ} {j k : ℕ}

theorem dyadic_band (lo : period k < q) (hi : q ≤ period j) :
    j ≤ index q ∧ index q ≤ k ∧ q ≤ period (index q) ∧ period (index q) ≤ 2*q := by
  have pos := (period_pos k).trans lo
  have small : q ≤ 1 := hi.trans (by
    rw [period,tolerance_nat]
    exact pow_le_one₀ (by norm_num) (by norm_num))
  have left : j ≤ index q := by
    have bound := bits_mono pos hi
    rw [period,bits_tolerance] at bound
    exact Nat.le_floor bound
  have right : index q ≤ k := by
    have bound := bits_mono (period_pos k) lo.le
    rw [period,bits_tolerance] at bound
    exact (Nat.floor_le (bits_nonneg pos.le small)).trans bound |> Nat.cast_le.mp
  obtain ⟨near,far⟩ := scaled_index pos small
  refine ⟨left,right,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^index q)
    exact near.trans_eq (cancel_period _).symm
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^index q)
  rw [cancel_period,mul_left_comm]
  exact far.le

theorem thin_enough {C : ℝ} (nn : 0 ≤ C) {t δ γ : ℝ} (pt : 0 ≤ t)
    (slack : γ < t*δ) :
    ∀ᶠ n : ℕ in atTop, 8*C*tolerance (t*Signal.linearLevel δ n) ≤ tolerance (γ*n) := by
  filter_upwards [Anchor.absorb slack (8*C)] with n small
  have le : t*δ*n ≤ t*Signal.linearLevel δ n := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (Signal.lower δ n) pt
  exact (mul_le_mul_of_nonneg_left (tolerance_anti le) (by positivity : 0 ≤ 8*C)).trans small

end CutOverlaps.Guarded
