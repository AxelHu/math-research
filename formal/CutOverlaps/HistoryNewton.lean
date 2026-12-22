import HolomorphicOverlaps.PlaneEstimate

/-! On a small disk centered above the real axis, real polynomials
approximate the constant i. The cubic Newton iteration gives a uniform
geometric bound and preserves real coefficients throughout. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.History

open Polynomial
def upper (t : ℝ) := (t:ℂ)*Complex.I

def refineI (z : ℂ) := z * (3+z^2) / 2

lemma refineI_error {z : ℂ} (h : ‖z - Complex.I‖ ≤ 1/4) :
    ‖refineI z - Complex.I‖ ≤ 1/2 * ‖z - Complex.I‖ := by
  have eq : refineI z - Complex.I = (z-Complex.I)^2 * (z+2*Complex.I) / 2 := by
    unfold refineI
    linear_combination (3*z-2*Complex.I)/2 * Complex.I_sq
  have other : ‖z + 2 * Complex.I‖ ≤ 4 := by
    rw [show z+2*Complex.I=z-Complex.I+3*Complex.I by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_I,mul_one]
    norm_num
    linarith
  rw [eq,norm_div,norm_mul,norm_pow]
  norm_num
  have ub := mul_le_mul_of_nonneg_left other (sq_nonneg ‖z - Complex.I‖)
  nlinarith only [ub,mul_le_mul_of_nonneg_right h (norm_nonneg (z-Complex.I))]

def iterateI (t : ℝ) : ℕ → ℝ[X]
  | 0 => C t⁻¹ * X
  | n+1 =>
    let P := iterateI t n
    P * (C 3 + P^2) * C (1/2)

def evaluate (P : ℝ[X]) (z : ℂ) := P.eval₂ (algebraMap ℝ ℂ) z

lemma evaluate_next (t : ℝ) (n : ℕ) (z : ℂ) :
    evaluate (iterateI t (n+1)) z = refineI (evaluate (iterateI t n) z) := by
  simp only [iterateI,evaluate,refineI,eval₂_mul,eval₂_add,eval₂_C,eval₂_pow]
  push_cast
  ring

theorem iterateI_error {t : ℝ} (ht : 0 < t) (n : ℕ) {z : ℂ}
    (hz : z ∈ closedBall (upper t) (t/4)) :
    ‖evaluate (iterateI t n) z - Complex.I‖ ≤ (1/2:ℝ)^n * (1/4) := by
  induction n with
  | zero =>
    have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    simp only [pow_zero,one_mul,evaluate,iterateI,eval₂_mul,eval₂_C,eval₂_X,
      map_inv₀]
    have id : (t:ℂ)⁻¹ * z - Complex.I = (z - upper t) / (t:ℂ) := by
      unfold upper
      field_simp
    change ‖(t:ℂ)⁻¹ * z - Complex.I‖ ≤ 1/4
    rw [id,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,
      div_le_iff₀ ht, ← dist_eq_norm]
    linarith only [mem_closedBall.mp hz]
  | succ n ih =>
    have h : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [evaluate_next,pow_succ',mul_assoc]
    exact (refineI_error (ih.trans (by linarith only [h]))).trans
      (mul_le_mul_of_nonneg_left ih (by norm_num))

end CutOverlaps.History
