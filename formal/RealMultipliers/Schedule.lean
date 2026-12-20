import RealMultipliers.ScoreGain
import Mathlib.Analysis.SpecificLimits.Normed

/-! Choosing a linear number of active positions for every sufficiently
large k, and rounding the number of repetitions without changing the rate. -/
noncomputable section
open Filter Topology
namespace RealMultipliers.Example

/-- A slot budget is per-mask count times the number of active bits,
with the factor r^(k-1) shared by every rectangular difference. -/
def budget (r : ℝ) (ℓ m : ℕ) : ℝ := (2 * (2:ℝ)^m) * m * r^(ℓ+2)

theorem budget_pos {r : ℝ} (hr : 0 < r) (ℓ : ℕ) {m : ℕ} (hm : 0 < m) :
    0 < budget r ℓ m := by unfold budget; positivity

theorem schedules {r : ℝ} (hr : 0 < r) (hs : r < 1) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ ℓ : ℕ in atTop, ∃ m : ℕ, 0 < m ∧ m ≤ ℓ ∧
      ℓ+3 ≤ D*m ∧ budget r ℓ m ≤ 1 := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hs
  obtain ⟨d, hd, he⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num))).exists
  have hq : 2*r^d < 1 := by linarith
  have hu := tendsto_self_mul_const_pow_of_lt_one (by positivity) hq
  obtain ⟨M, hM⟩ := eventually_atTop.1
    (hu.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num))
  refine ⟨2*d+3, by omega, ?_⟩
  filter_upwards [eventually_ge_atTop ((M+1)*d)] with ℓ hℓ
  let m := ℓ / d
  have hm : M+1 ≤ m := (Nat.le_div_iff_mul_le hd).mpr hℓ
  have hm' : 1 ≤ m := by omega
  have hmd : m*d ≤ ℓ := Nat.div_mul_le_self _ _
  have hlo : ℓ < (m+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self m)
  have hd' : d ≤ m*d := Nat.le_mul_of_pos_left d hm'
  refine ⟨m, hm', Nat.div_le_self _ _, ?_, ?_⟩
  · rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm d m]
    rw [Nat.add_mul, Nat.one_mul] at hlo
    omega
  · have hm'' := hM m (by omega)
    unfold budget
    apply (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr.le hs.le (show d*m ≤ ℓ+2 by rw [Nat.mul_comm]; omega))
      (show (0 : ℝ) ≤ 2 * 2^m * m by positivity)).trans
    rw [pow_mul]
    rw [mul_pow] at hm''
    linarith

theorem repetitions {H w a : ℝ} (hH : 0 < H) (hw : 0 < w) (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ n : ℕ, 0 < n ∧ H ≤ n*(w*a) ∧ n*a ≤ H/w + 1 := by
  let n := ⌈H / (w*a)⌉₊
  have hp : 0 < H / (w*a) := by positivity
  have hn : H / (w*a) ≤ (n:ℝ) := Nat.le_ceil _
  have hn' : 0 < n := by exact_mod_cast hp.trans_le hn
  refine ⟨n, hn', (div_le_iff₀ (by positivity)).mp hn, ?_⟩
  have hh : (n : ℝ) < H / (w*a) + 1 := Nat.ceil_lt_add_one hp.le
  apply (mul_le_mul_of_nonneg_right hh.le ha.le).trans
  rw [add_mul, one_mul, show H/(w*a)*a=H/w by field_simp]
  exact add_le_add le_rfl ha'

end RealMultipliers.Example
