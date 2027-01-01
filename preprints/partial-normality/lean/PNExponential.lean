import PNProbability

/-! # Exponential lower bound from bounded real parts -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

open MeasureTheory

namespace Deviation

theorem exp_step {t x : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hx : |x| ≤ 1) :
    Real.exp (t*x - 2*t^2) ≤ 1+t*x := by
  have hu : |t*x| ≤ t := by
    rw [abs_mul,abs_of_nonneg ht]
    exact mul_le_of_le_one_right ht hx
  have hp : 0 < 1+t*x := by linarith [abs_le.mp hu]
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hi
  refine (Real.exp_le_exp.mpr (show t*x - 2*t^2 ≤ Real.log (1+t*x) from ?_)).trans
    (Real.exp_log hp).le
  have h : (1+t*x)⁻¹ ≤ 1-(t*x-2*t^2) := by
    rw [← one_div, div_le_iff₀ hp]
    have sq : (t*x)^2 ≤ t^2 := by nlinarith [sq_abs (t*x), abs_nonneg (t*x)]
    have h2 : 0 ≤ t^2 * (1 + 2*(t*x)) :=
      mul_nonneg (sq_nonneg _) (by linarith [abs_le.mp hu])
    nlinarith
  linarith

theorem exp_product {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (X : ℕ → ℝ) (hx : ∀ i, |X i| ≤ 1) (N : ℕ) :
    Real.exp (t * (∑ i ∈ range N, X i) - 2*t^2*N) ≤
      ∏ i ∈ range N, (1+t*X i) := by
  have id : t * (∑ i ∈ range N, X i) - 2*t^2*N =
      ∑ i ∈ range N, (t*X i-2*t^2) := by
    rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_comm (N:ℝ)]
  rw [id,Real.exp_sum]
  exact prod_le_prod (fun _ _ => (Real.exp_pos _).le) (fun i _ => exp_step ht ht' (hx i))

theorem markov {μ : Measure ℝ} [IsFiniteMeasure μ] (X : ℕ → ℝ → ℝ)
    (hx : ∀ i x, |X i x| ≤ 1) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) (N : ℕ)
    (hi : Integrable (fun x => ∏ i ∈ range N, (1+t*X i x)) μ) (a : ℝ) :
    Real.exp (t*a-2*t^2*N) * μ.real {x | a ≤ ∑ i ∈ range N, X i x} ≤
      ∫ x, ∏ i ∈ range N, (1+t*X i x) ∂μ := by
  have h (x : ℝ) := exp_product ht ht' (fun i => X i x) (fun i => hx i x) N
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le.trans (h x))) hi
    (Real.exp (t*a-2*t^2*N)))
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine measureReal_mono ?_ (measure_ne_top μ _)
  intro x hx'
  exact (Real.exp_le_exp.mpr (sub_le_sub_right (mul_le_mul_of_nonneg_left hx' ht) _)).trans (h x)

end Deviation

end Normality
