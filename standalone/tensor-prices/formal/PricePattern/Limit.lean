module

public import PricePattern.Optimal

/-! The rate of any test is a lower bound, without attainment. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

namespace Pattern




theorem repeat_rate {r : ℕ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => ((n / r : ℕ) : ℝ) * r / n) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => (r : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl := (tendsto_const_nhds (x := (1:ℝ))).sub ht
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h : (n : ℝ) < ((n/r : ℕ) : ℝ) * r + r := by
      exact_mod_cast Nat.lt_div_mul_add (a := n) hr
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_le_iff₀ (by positivity : (0:ℝ)< n),one_mul]
    exact_mod_cast Nat.div_mul_le_self n r

/-- A finite test of length r, repeated and padded, gives a lower
bound on each block optimum. The scalar V can be any upper bound
approached by such tests. -/
theorem block_limit {b : ℕ → ℝ} {V : ℝ}
    (upper : ∀ n, b n ≤ n * V)
    (tests : ∀ w < V, ∃ r : ℕ, 0 < r ∧ ∃ p : ℝ, w < p / r ∧
        ∀ n : ℕ, ((n / r : ℕ) : ℝ) * p ≤ b n) :
    Tendsto (fun n => b n / n) atTop (𝓝 V) := by
  apply tendsto_order.mpr
  constructor
  · intro w hw
    obtain ⟨r,hr,p,hp,rep⟩ := tests w hw
    have ht := (repeat_rate hr).mul_const (p / r)
    rw [one_mul] at ht
    filter_upwards [ht.eventually_const_lt hp,eventually_gt_atTop 0] with n hl hn
    apply hl.trans_le
    rw [show ((n / r : ℕ) : ℝ) * r / n * (p / r) =
        ((n / r : ℕ) : ℝ) * p / n by field_simp]
    exact div_le_div_of_nonneg_right (rep n) (by positivity)
  · intro w hw
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact lt_of_le_of_lt ((div_le_iff₀' (by positivity : (0:ℝ)< n)).mpr (upper n)) hw

theorem exponential_bound {m n : ℕ} (hm : 1 < m) {a y : ℝ}
    (h : exp ((copies m n : ℝ) * a) ≤
      2 * (((copies m n : ℝ)+1) ^ size m n) * exp y) :
    (copies m n : ℝ) * a ≤ y + addr m n * log m := by
  have hh := log_le_log (by positivity) h
  rw [log_exp,log_mul (by positivity) (by positivity),log_exp] at hh
  exact hh.trans (by rw [add_comm y]; exact add_le_add (log_tables hm) le_rfl)

theorem optimal {m : ℕ} (hm : 1 < m) {y b : ℕ → ℝ} {V : ℝ}
    (up : ∀ n, y n ≤ b n) (upper : ∀ n, b n ≤ n * V)
    (tests : ∀ w < V, ∃ r : ℕ, 0 < r ∧ ∃ p : ℝ, w < p / r ∧
        ∀ n : ℕ, ((n / r : ℕ) : ℝ) * p ≤ b n)
    (h : ∀ᶠ n in atTop, exp ((copies m n : ℝ) * b (block m n)) ≤
      2 * (((copies m n : ℝ)+1) ^ size m n) * exp (y n)) :
    Tendsto (fun n => y n / n) atTop (𝓝 V) :=
  transfer hm (block_limit upper tests)
    (Eventually.of_forall fun n => (up n).trans (upper n))
    (h.mono fun _ he => exponential_bound hm he)

end Pattern
end PhasePrices
