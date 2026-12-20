import DistinctPressure.PressureRoot
import Mathlib.Analysis.SpecificLimits.Normed

/-! Above the zero of the pressure the sum of partition functions is
finite. The upper bound for small covers uses this series. -/

noncomputable section
namespace DistinctPressure.Pressure.System
open Filter
open scoped Topology

variable {α : Type*} [Monoid α] (S : System α)

theorem pressure_neg_above {s₀ s : ℝ} (h0 : 0 ≤ s₀) (hroot : S.pressure s₀ = 0)
    (hs : s₀ < s) : S.pressure s < 0 := by
  simpa only [hroot] using S.pressure_strict h0 (h0.trans hs.le) hs

theorem Z_eventually_geometric {s : ℝ} (hs : 0 ≤ s) (h : S.pressure s < 0) :
    ∀ᶠ n : ℕ in atTop, S.Z s n ≤ ((2 : ℝ) ^ (S.pressure s / 2)) ^ n := by
  have ht := (S.tendsto_pressure hs).eventually_lt_const
    (show S.pressure s < S.pressure s / 2 by linarith)
  filter_upwards [ht, eventually_gt_atTop (0 : ℕ)] with n hn hn'
  have hp : 0 < ((2 : ℝ) ^ (S.pressure s / 2)) ^ n := by positivity
  apply (bits_le_iff (S.Z_pos s n) hp).mp
  rw [bits_pow, bits_two_rpow, mul_comm]
  exact ((div_lt_iff₀ (by positivity : (0 : ℝ) < n)).mp hn).le

theorem Z_summable {s : ℝ} (hs : 0 ≤ s) (h : S.pressure s < 0) : Summable (S.Z s) := by
  have hr := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
    (show S.pressure s / 2 < 0 by linarith)
  apply (summable_geometric_of_lt_one (by positivity) hr).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [S.Z_eventually_geometric hs h] with n hn
  rw [Real.norm_of_nonneg (S.Z_pos s n).le]
  exact hn

theorem Z_summable_above {s₀ s : ℝ} (h0 : 0 ≤ s₀) (hroot : S.pressure s₀ = 0)
    (hs : s₀ < s) : Summable (S.Z s) :=
  S.Z_summable (h0.trans hs.le) (S.pressure_neg_above h0 hroot hs)

theorem depth_exists {r : ℝ} (hr : 0 < r) : ∃ n : ℕ, S.hi ^ n ≤ r := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one S.hi_pos.le S.hi_lt
  obtain ⟨n, hn⟩ := (h.eventually_lt_const hr).exists
  exact ⟨n, hn.le⟩

end DistinctPressure.Pressure.System
