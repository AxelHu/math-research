import LabelledTrees.Moments
import LabelledTrees.CriticalTilt

/-!
# Identifying the limiting compact moments

The exponential of minus the scaled population takes values in [0,1].
The tilted expectations of polynomial tests converge without invoking
a distributional convergence theorem.
-/

namespace LabelledTrees

open Filter Topology Polynomial Finset

noncomputable section

theorem others_add (M : ℕ) (p : ℝ) (n : ℕ) (f g : ℕ → ℝ) :
    others M p n (fun z ↦ f z + g z) = others M p n f + others M p n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [others, others, others, ← ih]
    apply congrArg (others M p n)
    ext z
    simp [binomialMean, mul_add, sum_add_distrib]

theorem others_mono {M n : ℕ} (hM : 2 ≤ M) {f g : ℕ → ℝ} (h : ∀ j, f j ≤ g j) :
    others M (1 / M) n f ≤ others M (1 / M) n g := by
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have h1 : 0 ≤ 1 - 1 / (M : ℝ) := sub_nonneg.mpr (one_div_le_one_div_of_le
    zero_lt_one hm |>.trans_eq (by norm_num))
  induction n generalizing f g with
  | zero => exact h 0
  | succ n ih =>
    rw [others, others]
    apply ih
    intro j
    apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (h i) (by positivity)

def scaledCount (M n : ℕ) (K : ℝ) (j : ℕ) :=
  ((j : ℝ) + 1) / (n * varianceHalf M * K)

def tiltedMean (M n : ℕ) (K : ℝ) (P : ℝ[X]) :=
  others M (1 / M) n (fun j ↦ Real.exp ((K - 1) * scaledCount M n K j) *
    P.eval (Real.exp (-scaledCount M n K j))) / K ^ 2

private theorem tilted_monomial {M n : ℕ} {K : ℝ} (hM : 2 ≤ M)
    (hn : 0 < n) (hk : 0 < K) (j : ℕ) (a : ℝ) :
    tiltedMean M n K (monomial j a) = a * (others M (1 / M) n
      (fun i ↦ Real.exp ((1 - (1 + (j : ℝ)) / K) / (n * varianceHalf M)) ^ (i + 1))
      / K ^ 2) := by
  have ha := varianceHalf_pos hM
  unfold tiltedMean
  rw [← mul_div_assoc, ← others_mul]
  congr 1
  apply congrArg (others M (1 / M) n)
  ext i
  rw [eval_monomial, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
  congr 2
  unfold scaledCount
  push_cast
  field_simp
  ring

theorem polynomial_tilt {M : ℕ} {K : ℕ → ℝ} (hM : 2 ≤ M)
    (hK : Tendsto K atTop atTop)
    (hsmall : Tendsto (fun n ↦ K n ^ 2 / (n : ℝ)) atTop (𝓝 0)) (P : ℝ[X]) :
    Tendsto (fun n ↦ tiltedMean M n (K n) P) atTop (𝓝 (squareMean P)) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    rw [squareMean_add]
    apply (hp.add hq).congr'
    exact Eventually.of_forall fun n ↦ by
      simp only [tiltedMean, eval_add, mul_add, others_add, add_div]
  | monomial j a =>
    rw [squareMean_monomial]
    have ht := critical_tilt hM (by positivity : 0 < 1 + (j : ℝ)) hK hsmall
    apply (ht.const_mul a).congr'
    filter_upwards [hK.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with n hnk hn
    exact (tilted_monomial hM hn hnk j a).symm

end

end LabelledTrees
