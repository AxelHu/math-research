import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semiring

/-! At the genuine scale t=2 log R a polynomial in the number of
clock steps is eventually absorbed into half the power-saving of
the fixed-state Fourier exception. -/
noncomputable section
namespace MultiplicativeConvolutions.PolylogStateLoss
open Filter Topology

theorem counts_absorbed {a c : ℝ} (ha : 0<a) (hc : 0<c) (d : ℕ) :
    ∀ᶠ R : ℝ in atTop,((⌈2*Real.log R/a⌉₊+1:ℕ):ℝ)^d≤R^(c/2) := by
  let L := 2/a+2
  have hL : 0<L := by dsimp [L];positivity
  have ho := (isLittleO_log_rpow_rpow_atTop (d:ℝ) (half_pos hc)).bound
    (inv_pos.mpr (pow_pos hL d))
  filter_upwards [ho,Real.tendsto_log_atTop.eventually_ge_atTop 1,eventually_gt_atTop (0:ℝ)] with R h hh hR
  have hk : ((⌈2*Real.log R/a⌉₊+1:ℕ):ℝ)≤L*Real.log R := by
    push_cast
    have hceil := (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) (zero_le_one.trans hh)) ha.le)).le
    dsimp only [L]
    rw [add_mul,div_mul_eq_mul_div]
    linarith only [hceil,hh]
  have hlog : (Real.log R)^d ≤ (L^d)⁻¹*R^(c/2) := by
    simpa only [Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hh) d),
      Real.norm_of_nonneg (Real.rpow_nonneg hR.le _)] using h
  calc
    _ ≤ (L*Real.log R)^d := pow_le_pow_left₀ (by positivity) hk _
    _ = L^d*(Real.log R)^d := mul_pow _ _ _
    _ ≤ L^d*((L^d)⁻¹*R^(c/2)) := mul_le_mul_of_nonneg_left hlog (pow_nonneg hL.le _)
    _ = _ := by rw [←mul_assoc,mul_inv_cancel₀ (pow_pos hL d).ne',one_mul]

theorem power_price {a c : ℝ} (ha : 0<a) (hc : 0<c) (d : ℕ) :
    ∀ᶠ R : ℝ in atTop,((⌈2*Real.log R/a⌉₊+1:ℕ):ℝ)^d*R^(-c)≤R^(-(c/2)) := by
  filter_upwards [counts_absorbed ha hc d,eventually_gt_atTop (0:ℝ)] with R h hR
  refine (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hR.le _)).trans_eq ?_
  rw [←Real.rpow_add hR];congr 1;ring
end MultiplicativeConvolutions.PolylogStateLoss
