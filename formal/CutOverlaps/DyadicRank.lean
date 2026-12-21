import CutOverlaps.AngleLogs

/-! Floor of minus the base-two logarithm, with both dyadic
endpoints and a linear index bound from an exponential lower bound. -/

noncomputable section
namespace CutOverlaps.Distortion

def index (q : ℝ) := ⌊-Real.log q / Real.log 2⌋₊

variable {q C : ℝ} {n D : ℕ}

theorem two_pos : 0 < Real.log 2 :=
  (by norm_num : (0:ℝ) < 1/2).trans_le Angles.log_half

theorem floor_bound (nn : 0 ≤ q) (le : q ≤ 1) :
    (index q:ℝ)*Real.log 2 ≤ -Real.log q := by
  have pos := div_nonneg (neg_nonneg.mpr (Real.log_nonpos nn le)) two_pos.le
  exact (le_div_iff₀ two_pos).mp (Nat.floor_le pos)

theorem scaled_index (pos : 0 < q) (small : q ≤ 1) :
    (2:ℝ)^index q * q ≤ 1 ∧ 1 < 2 * (2^index q * q) := by
  have low := floor_bound pos.le small
  have high : -Real.log q < ((index q:ℝ)+1)*Real.log 2 :=
    (div_lt_iff₀ two_pos).mp (Nat.lt_floor_add_one _)
  have eq : Real.log ((2:ℝ)^index q * q) = (index q:ℝ)*Real.log 2 + Real.log q := by
    rw [Real.log_mul (by positivity) pos.ne',Real.log_pow]
  constructor
  · apply (Real.log_le_log_iff (by positivity) zero_lt_one).mp
    rw [eq,Real.log_one]
    linarith only [low]
  apply (Real.log_lt_log_iff zero_lt_one (by positivity)).mp
  rw [Real.log_mul (by norm_num) (by positivity),eq,Real.log_one]
  linarith only [high]

theorem index_bound (base : 0 < C) (pos : 0 < q) (le : q ≤ 1)
    (live : 1 ≤ C^n*q) (slope : Real.log C ≤ D*Real.log 2) :
    index q ≤ D*n := by
  have up := Real.log_nonneg live
  rw [Real.log_mul (by positivity) pos.ne',Real.log_pow] at up
  have h : (index q:ℝ) ≤ D*(n:ℝ) := by
    apply le_of_mul_le_mul_right _ two_pos
    linarith only [up,floor_bound pos.le le,
      mul_le_mul_of_nonneg_left slope (Nat.cast_nonneg n)]
  exact_mod_cast h

end CutOverlaps.Distortion
