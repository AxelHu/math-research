import CutOverlaps.PeakChain

/-! Convert the natural growth rank and radius loss into the
precise exponents used by the localization experiment. -/

noncomputable section
namespace CutOverlaps.Zeros
open Components

variable {d M H b : ℝ} {k T C N : ℕ}

theorem modulus_price (nonnegative : 0 ≤ d) (order : d ≤ M)
    (loss : (C+1:ℝ) * N * k ≤ H) (big : 1 ≤ N)
    (h : M * tolerance ((C*N:ℕ):ℝ)^k ≤ (2:ℝ)^k * b) :
    d * tolerance H ≤ b := by
  have budget : ((C*N:ℕ):ℝ) * k ≤ H - k := by
    push_cast
    have n : (1:ℝ) ≤ N := by exact_mod_cast big
    linarith only [loss,mul_le_mul_of_nonneg_right n (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have power : tolerance (((C*N:ℕ):ℝ) * k) = tolerance ((C*N:ℕ):ℝ)^k := by
    rw [←Nat.cast_mul,tolerance_nat,tolerance_nat,pow_mul]
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<2^k)).mp
  rw [mul_left_comm,tolerance_cost]
  refine le_trans ?_ h
  rw [←power]
  exact mul_le_mul order (tolerance_anti budget) (tolerance_pos _).le
    (nonnegative.trans order)

theorem slope_price (h : tolerance ((C*N:ℕ):ℝ) * b ≤ H) :
    b ≤ H * magnitude (C*N) := by
  rw [tolerance_nat,one_div,inv_pow,mul_comm,←div_eq_mul_inv] at h
  exact (div_le_iff₀ (by positivity : (0:ℝ) < 2^(C*N))).mp h

theorem price_rank {a n : ℕ} (bound : (n:ℝ) ≤ 2*H) :
    ((8*(a*n):ℕ):ℝ) ≤ 16*a*H := by
  push_cast
  linarith only [mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg a)]

theorem budget_rank {a n : ℕ} (bound : (n:ℝ) ≤ 2*H) (C N : ℕ) :
    ((C:ℝ)+1)*N*((8*(a*n):ℕ):ℝ) ≤ (16*(a:ℝ)*(C+1))*N*H := by
  refine (mul_le_mul_of_nonneg_left (price_rank bound) (by positivity :
    (0:ℝ) ≤ (C+1:ℝ)*N)).trans_eq ?_
  ring

theorem cardinal_rank {a n q : ℕ} (bound : (n:ℝ) ≤ 2*H) (pos : 0 ≤ H) :
    ((q*(a*n):ℕ):ℝ) ≤ ((2*q*a+1:ℕ):ℝ)*H := by
  push_cast
  linarith only [pos,mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ (q:ℝ)*a)]

end CutOverlaps.Zeros
