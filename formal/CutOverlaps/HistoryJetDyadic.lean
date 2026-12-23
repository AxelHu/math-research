import CutOverlaps.DyadicScales

/-! Fixed multiplicative losses can be absorbed by any positive
linear loss in the dyadic exponent, uniformly over longer rows. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Jet

variable {n : ℕ} {g f : ℝ → ℝ} {x M V v : ℝ}
open Components Phase Angles

theorem power (a n : ℕ) : period (a*n) = period n ^ a := by
  rw [period,period,tolerance_nat,tolerance_nat,Nat.mul_comm,pow_mul]

theorem anti : Antitone period := by
  intro a b le
  rw [period,period,tolerance_nat,tolerance_nat]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) le

theorem unit (n : ℕ) : period n ≤ 1 := by
  simpa only [period,tolerance_nat,pow_zero] using anti (Nat.zero_le n)

theorem decay (a : ℕ) (p : 0 < a) :
    Tendsto (fun n => period (a*n)) atTop (𝓝 0) := by
  exact Ball.periods_zero.comp (tendsto_atTop_mono
    (show id ≤ (fun n : ℕ => a*n) from fun _ => Nat.le_mul_of_pos_left _ p) tendsto_id)

theorem absorb {a b : ℕ} (le : b < a) (M : ℝ) :
    ∀ᶠ n in atTop, M * period (a*n) ≤ period (b*n) := by
  have t := (decay (a-b) (Nat.sub_pos_of_lt le)).const_mul M
  rw [mul_zero] at t
  filter_upwards [t.eventually (gt_mem_nhds zero_lt_one)] with n hn
  have eq := Nat.sub_add_cancel le.le
  conv_lhs => rhs; arg 1; lhs; rw [←eq]
  rw [add_mul,period_add,←mul_assoc]
  exact mul_le_of_le_one_left (period_pos _).le hn.le

theorem power_slope {c : ℝ} (pos : 0 < c) :
    ∃ N : ℕ, 0 < N ∧ ∀ m : ℕ, period (N*m) ≤ c^m := by
  obtain ⟨N,b,h⟩ := ((eventually_gt_atTop 0).and
    (Ball.periods_zero.eventually (gt_mem_nhds pos))).exists
  refine ⟨N,b,fun m => ?_⟩
  rw [Nat.mul_comm,power]
  exact pow_le_pow_left₀ (period_pos _).le h.le _

theorem exponent {c : ℝ} (nonneg : 0 ≤ c) (small : c < 1) (K : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ m : ℕ, c^(N*m) ≤ period (K*m) := by
  obtain ⟨N,b,h⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one nonneg small).eventually
      (gt_mem_nhds (period_pos K)))).exists
  refine ⟨N,b,fun m => ?_⟩
  rw [Nat.mul_comm K,power,pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg nonneg _) h.le _

end CutOverlaps.History.Jet
