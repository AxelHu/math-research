module

public import PricePattern.Budget

/-! Vanishing fraction of address and padding coordinates. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

namespace Pattern




theorem negligible {m : ℕ} (hm : 1 < m)
    (f : ℕ → ℕ) (hf : ∀ᶠ n in atTop, f n ≤ addr m n + block m n) :
    Tendsto (fun n => (f n : ℝ) / n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => (size m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (size_grows hm)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (a := (7:ℝ)) ht)
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_gt_atTop 0,hf] with n hn hn'
  have hpos : (0:ℝ) < size m n := by
    unfold size
    have : 0 < m := by omega
    positivity
  rw [div_le_div_iff₀ (by positivity) hpos]
  have hh : f n * size m n ≤ 7*n := by
    refine (Nat.mul_le_mul_right _ (hn'.trans (addr_bound hm n))).trans ?_
    rw [mul_assoc,← pow_succ]
    exact Nat.mul_le_mul_left 7 (size_cube hm hn.ne')
  exact_mod_cast hh

theorem addr_rate {m : ℕ} (hm : 1 < m) :
    Tendsto (fun n => (addr m n : ℝ) / n) atTop (𝓝 0) :=
  negligible hm _ (Eventually.of_forall fun _ => Nat.le_add_right _ _)

theorem covered (m n : ℕ) : copies m n * block m n ≤ n :=
  (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)

theorem payload_rate {m : ℕ} (hm : 1 < m) :
    Tendsto (fun n => (copies m n : ℝ) * block m n / n) atTop (𝓝 1) := by
  have h := negligible hm (fun n => n - copies m n * block m n) (by
    filter_upwards [(block_grows hm).eventually (eventually_gt_atTop 0)] with n hn
    have hr := Nat.lt_div_mul_add (a := n - addr m n) hn
    unfold copies
    omega)
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub h
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Nat.cast_sub (covered m n),Nat.cast_mul,sub_div,div_self (by positivity)]
  ring

theorem log_tables {m n : ℕ} (hm : 1 < m) :
    log (2 * ((copies m n : ℝ) + 1) ^ size m n) ≤ (addr m n : ℝ) * log m := by
  have hl : copies m n ≤ n := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  rw [← log_pow]
  apply log_le_log (by positivity)
  have h : 2 * (copies m n + 1) ^ size m n ≤ m ^ addr m n := by
    refine le_trans ?_ (address_count hm n)
    have := Nat.pow_le_pow_left (Nat.add_le_add_right hl 1) (size m n)
    unfold tables
    omega
  exact_mod_cast h

end Pattern
end PhasePrices
