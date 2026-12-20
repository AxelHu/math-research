import ExactProfiles.Renewal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! The convolution inverse needed in the renewal estimate.
We use a recursion on its coefficients and bound every finite section. -/

noncomputable section
open Finset
namespace ExactProfiles.Renewal

variable {a W : ℕ → ℝ}

/-- Coefficients of the inverse of a series with constant term one. -/
def inverse (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => -∑ i ∈ range (n+1), a (i+1) * inverse a (n-i)
termination_by n => n
decreasing_by omega

theorem convolution_inverse (ha : a 0 = 1) (n : ℕ) :
    conv a (inverse a) n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [conv, ha, inverse]
  | succ n =>
    unfold conv
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, ha, Nat.sub_zero, one_mul,
      Nat.succ_ne_zero, if_false]
    rw [inverse, add_neg_cancel]

private theorem bound_coeff (hw : ∀ i, 0 ≤ W i)
    (hs : ∀ i j, W (i+j) ≤ W i * W j) (n : ℕ) :
    |inverse a (n+1)| * W (n+1) ≤
      ∑ i ∈ range (n+1), |a (i+1)| * W (i+1) * (|inverse a (n-i)| * W (n-i)) := by
  rw [inverse, abs_neg]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (hw _)).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  have ht : W (n+1) ≤ W (i+1) * W (n-i) := by
    have h := mem_range.mp hi
    rw [show n+1 = i+1+(n-i) by omega]
    exact hs _ _
  rw [abs_mul, mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left ht (mul_nonneg (abs_nonneg _) (abs_nonneg _))

private theorem bound_section (h0 : W 0 = 1) (hw : ∀ i, 0 ≤ W i)
    (hs : ∀ i j, W (i+j) ≤ W i * W j) (n : ℕ) :
    (∑ i ∈ range (n+1), |inverse a i| * W i) ≤
    (∑ i ∈ range n, |a (i+1)| * W (i+1)) * (∑ i ∈ range n, |inverse a i| * W i) + 1 := by
  rw [sum_range_succ']
  simp only [show inverse a 0 = 1 by rw [inverse], h0, abs_one, mul_one]
  apply add_le_add_left
  refine (sum_le_sum (fun m _ => bound_coeff (a := a) hw hs m)).trans ?_
  rw [sum_range_diag_flip n (fun i j => |a (i+1)| * W (i+1) * (|inverse a j| * W j)),
    sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) (hw _))
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le n i))
    (fun j _ _ => mul_nonneg (abs_nonneg _) (hw _))


/-- A submultiplicative weight gives an explicit norm budget for
the inverse as soon as the nonconstant terms cost less than one. -/
theorem inverse_estimate {κ : ℝ}
    (h0 : W 0 = 1) (hw : ∀ i, 0 ≤ W i)
    (hs : ∀ i j, W (i+j) ≤ W i * W j)
    (ht : Summable (fun i => |a (i+1)| * W (i+1)))
    (he : (∑' i, |a (i+1)| * W (i+1)) ≤ κ) (hk : κ < 1) :
    Summable (fun i => |inverse a i| * W i) ∧
      (∑' i, |inverse a i| * W i) ≤ (1-κ)⁻¹ := by
  have hp (i : ℕ) := mul_nonneg (abs_nonneg (inverse a i)) (hw i)
  have hp' (i : ℕ) := mul_nonneg (abs_nonneg (a (i+1))) (hw (i+1))
  have hn := sub_pos.mpr hk
  have h (n : ℕ) : ∑ i ∈ range n, |inverse a i| * W i ≤ (1-κ)⁻¹ := by
    induction n with
    | zero =>
      rw [range_zero, sum_empty]
      exact (inv_pos.mpr hn).le
    | succ n ih =>
      refine (bound_section h0 hw hs n).trans ?_
      have hnk := (tsum_nonneg hp').trans he
      have hl := (ht.sum_le_tsum (range n) (fun i _ => hp' i)).trans he
      refine (add_le_add_left (mul_le_mul hl ih (sum_nonneg fun i _ => hp i) hnk) 1).trans ?_
      linarith only [mul_inv_cancel₀ hn.ne']
  exact ⟨summable_of_sum_range_le hp h, Real.tsum_le_of_sum_range_le hp h⟩

end ExactProfiles.Renewal
