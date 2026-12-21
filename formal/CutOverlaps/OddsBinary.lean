import CutOverlaps.CutResolution

/-! A weighted binary row costs at most eight times
the geometric mean of its two masses. All logarithms
in the information score are in bits. -/

noncomputable section
namespace CutOverlaps.Dictionary.Odds

theorem log_one {z : ℝ} (nn : 0 ≤ z) :
    Real.log (1+z) ≤ 2*Real.sqrt z := by
  have top : 1+z ≤ (1+Real.sqrt z)^2 := by
    nlinarith only [Real.sq_sqrt nn,Real.sqrt_nonneg z]
  have h := Real.log_le_log (by positivity) top
  rw [Real.log_pow,Nat.cast_ofNat] at h
  linarith only [h,Real.log_le_sub_one_of_pos (by positivity : 0 < 1+Real.sqrt z)]

theorem one_side {a b : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b) :
    a*(bits a - bits (a+b)) ≤ 4*Real.sqrt (a*b) := by
  rcases pa.eq_or_lt with eq|pos
  · simp [←eq]
  have h := log_one (div_nonneg pb pos.le)
  rw [show 1 + b/a = (a+b)/a by field_simp,Real.log_div (by positivity) pos.ne'] at h
  have root : a*Real.sqrt (b/a) = Real.sqrt (a*b) := by
    nth_rw 1 [←Real.sqrt_sq pos.le]
    rw [←Real.sqrt_mul (sq_nonneg _)]
    congr 1
    field_simp
  have p := mul_le_mul_of_nonneg_left Decision.half_le_log
    (Real.sqrt_nonneg (a*b))
  rw [bits,bits,←sub_div,←mul_div_assoc,div_le_iff₀ log_two_pos]
  linarith only [mul_le_mul_of_nonneg_left h pos.le,root,p]

theorem row {a b : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b) :
    a*(bits a - bits (a+b)) + b*(bits b - bits (a+b)) ≤ 8*Real.sqrt (a*b) := by
  have h := one_side pb pa
  rw [add_comm b a,mul_comm b a] at h
  linarith only [one_side pa pb,h]

end CutOverlaps.Dictionary.Odds
