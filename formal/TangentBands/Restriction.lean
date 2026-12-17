import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The entropy-to-mass step for a simultaneous cap.
Work on the true past, before replacing a block projection by a net point.
Weights are unnormalised. Zero-probability labels need not be included. -/

namespace TangentBands

theorem net_hit {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P Q : E →L[ℝ] F} {b z : E} {y : F} {r ε C : ℝ}
    (hr : 0 < r)
    (hn : ‖P-Q‖ ≤ r) (hb : ‖b‖ ≤ C) (hz : ‖P z‖ ≤ C)
    (hhit : ‖P b + r • P z - y‖ ≤ ε) :
    ‖Q b - y‖ ≤ ε + 2*r*C := by
  have h₁ : ‖P b - Q b‖ ≤ r*C :=
    ((P-Q).le_opNorm b).trans (mul_le_mul hn hb (norm_nonneg _) hr.le)
  have h₂ : ‖r • P z‖ ≤ r*C := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left hz hr.le
  have h₃ := dist_triangle (Q b) (P b) y
  have h₄ := dist_triangle (P b) (P b + r • P z) y
  simp only [dist_eq_norm, norm_sub_rev (Q b) (P b), sub_add_cancel_left,
    norm_neg] at h₃ h₄
  linarith only [h₁,h₂,h₃,h₄,hhit]

variable {I J : Type*} [Fintype I] [DecidableEq J]

/-- The visit probability to a list of labels cancels against inverse label
weights, even for arbitrary nonnegative continuation probabilities. -/
theorem cancel_label (p : I → ℝ) (f : I → J) (q : J → ℝ)
    (L : Finset J) (a : I → ℝ) (K : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hK : 0 < K)
    (hq : ∀ j, ∑ i, (if f i = j then p i else 0) = q j)
    (hL : (L.card : ℝ) ≤ K)
    (ha : ∀ i, a i ≤ 1) (hout : ∀ i, f i ∉ L → a i = 0) :
    ∑ i, p i * a i / (K * q (f i)) ≤ 1 := by
  have hn (j : J) : 0 ≤ q j := by
    rw [← hq j]
    exact Finset.sum_nonneg fun i _ => by split <;> simp [hp]
  calc
    _ = ∑ i, ∑ j ∈ L, (if f i = j then p i * a i else 0) / (K * q j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : f i ∈ L
      · rw [Finset.sum_eq_single_of_mem (f i) h]
        · simp
        · exact fun j _ hj => by simp [Ne.symm hj]
      · simp [hout i h]
    _ ≤ ∑ _j ∈ L, 1 / K := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [div_eq_mul_inv, ← Finset.sum_mul]; rw [← div_eq_mul_inv, ← div_eq_mul_inv]
      have h : ∑ i, (if f i = j then p i * a i else 0) ≤ q j := by
        rw [← hq j]
        refine Finset.sum_le_sum fun i _ => ?_
        split
        · exact mul_le_of_le_one_right (hp i) (ha i)
        · exact le_rfl
      apply (div_le_div_of_nonneg_right h (mul_nonneg hK.le (hn j))).trans
      rcases (hn j).eq_or_lt with hj|hj
      · rw [← hj]; simp [hK.le]
      · exact le_of_eq (by field_simp)
    _ ≤ 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
      exact (div_le_one hK).mpr hL

omit [Fintype I] in
/-- Remove the surprisal weight on an arbitrary common good set. -/
theorem unweight (s : Finset I) (p w : I → ℝ) {B : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hB : 0 < B)
    (hgood : ∀ i ∈ s, B ≤ w i) (hw : ∑ i ∈ s, p i * w i ≤ 1) :
    ∑ i ∈ s, p i ≤ 1 / B := by
  rw [le_div_iff₀ hB, Finset.sum_mul]
  exact le_trans (Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (hgood i hi) (hp i)) hw

end TangentBands
