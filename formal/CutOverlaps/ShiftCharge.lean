import CutOverlaps.ShiftRows

/-! The scalar test constant is multiplied by 24.
Four comes from the enclosing grid width, three from
the test interval, and two from the inserted anchor. -/

noncomputable section
open Finset
namespace CutOverlaps.Dictionary.Narrow

variable {Ω : Type*} {m : ℕ}

theorem scale_cost (n : ℕ) : (2:ℝ)^n * (size n / 3) = 1/12 := by
  rw [size,Phase.period,Components.tolerance_nat,←mul_div_assoc,←mul_div_assoc,
    ←mul_pow]
  norm_num

theorem from_threshold (B : Fin m → Bill Ω) (C : Set Ω) (i : Fin m)
    (n : ℕ) {u v c M H : ℝ} (hv : 0 ≤ v) (pos : 0 < M) (nn : 0 ≤ c)
    (first : (2:ℝ)^n*u ≤ 2*M*B i C)
    (rest : (2:ℝ)^n*v ≤ 2*M*∑ j ∈ univ.erase i, B j C)
    (test : size n/3*M*H ≤ c*Real.sqrt (u*v)) :
    H ≤ 24*c*pairs B C := by
  have high := geometric_pair B C i (by positivity) hv (by positivity) first rest
  have h := mul_le_mul_of_nonneg_left test (by positivity : 0 ≤ (2:ℝ)^n)
  rw [←mul_assoc,←mul_assoc,scale_cost,mul_left_comm (2^n:ℝ) c] at h
  apply le_of_mul_le_mul_left _ pos
  linarith only [h.trans (mul_le_mul_of_nonneg_left high nn)]

end CutOverlaps.Dictionary.Narrow
