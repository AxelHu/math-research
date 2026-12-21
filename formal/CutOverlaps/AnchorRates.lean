import CutOverlaps.AnchorNearby

/-! A strict inequality of slopes absorbs every fixed factor,
including the change from real exponents to integer grids. -/

noncomputable section
open Filter Topology
namespace CutOverlaps.Anchor
open Components Angles Phase TestGeometry Signal

variable {ρ a b c w : ℝ}

theorem decay_exponent (pos : 0 < ρ) (small : ρ < 1) :
    ∃ ν : ℝ, 0 < ν ∧ ρ ≤ tolerance ν := by
  let ν := bits ρ
  have high : 0 < ν := div_pos (neg_pos.mpr (Real.log_neg pos small)) log_two_pos
  have eq : bits (tolerance ν) ≤ bits ρ := (bits_tolerance _).le
  refine ⟨ν,high,?_⟩
  rwa [bits,bits,div_le_div_iff_of_pos_right log_two_pos,neg_le_neg_iff,
    Real.log_le_log_iff pos (tolerance_pos _)] at eq

theorem absorb (gap : a < b) (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, D*tolerance (b*n) ≤ tolerance (a*n) := by
  obtain ⟨j,big⟩ := pow_unbounded_of_one_lt D (by norm_num : (1:ℝ) < 2)
  filter_upwards [Signal.line gap (j:ℝ)] with n room
  refine (mul_le_mul big.le (tolerance_anti room) (tolerance_pos _).le
    (by positivity)).trans_eq ?_
  rw [add_comm (a*n),Grid.tolerance_add,←mul_assoc]
  change (2:ℝ)^j*period j*tolerance (a*n) = _
  rw [cancel_period,one_mul]

theorem pay_mesh (gap : a < b) (D : ℝ) (nn : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, D*period (linearLevel b n) ≤ tolerance (a*n) := by
  filter_upwards [absorb gap D] with n le
  exact (mul_le_mul_of_nonneg_left (tolerance_anti (Signal.lower b n)) nn).trans le

theorem pay_inside (gap : c < a) (pc : 0 ≤ c) (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, D*tolerance (a*n) ≤ period (linearLevel c n) := by
  filter_upwards [absorb gap (2*D)] with n le
  refine le_trans ?_ (tolerance_anti (Signal.upper pc n))
  rw [Grid.tolerance_add,show tolerance 1 = 1/2 by simpa using tolerance_nat 1]
  linarith only [le]

theorem pay_width (gap : c < w+a) (pc : 0 ≤ c) (pw : 0 < w)
    (D : ℝ) (nn : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, 2*period (linearLevel c n) + D*tolerance (a*n) ≤
      (2:ℝ)*2^(linearLevel w n) * period (linearLevel c n) := by
  filter_upwards [pay_inside gap pc D,(diverge pw).eventually (eventually_ge_atTop 1)]
    with n le high
  let L := linearLevel c n
  let W := linearLevel w n
  have bound : D*tolerance (a*n) ≤ (2:ℝ)^W * period L := by
    have lhs : D*tolerance (a*n)*period W ≤ period L := by
      rw [add_mul,Grid.tolerance_add] at le
      rw [mul_assoc,mul_comm (tolerance _)]
      exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (tolerance_anti (Signal.lower w n)) (tolerance_pos _).le) nn) le
    have q := mul_le_mul_of_nonneg_left lhs (by positivity : (0:ℝ) ≤ 2^W)
    rwa [mul_comm (D*tolerance _),←mul_assoc,cancel_period,one_mul] at q
  have big : (2:ℝ) ≤ 2^W := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) high
  change 2*period L + D*tolerance (a*n) ≤ (2:ℝ)*2^W*period L
  linarith only [bound,mul_le_mul_of_nonneg_right big (period_pos L).le]

end CutOverlaps.Anchor
