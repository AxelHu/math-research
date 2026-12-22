import EntropySubgroups.Theta.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Poisson duality and a sharp second moment bound

The dual expression makes the normalized partition function antitone.
Supporting lines for the exponential then give the variance estimate
by a one-sided limit of finite differences. No differentiation of a
series is required.
-/

noncomputable section

open Filter Real
open scoped Topology

namespace EntropySubgroups.Theta

def dualScale (s : ℝ) := 1 / (2 * π * s)

variable {s r : ℝ}

theorem dualScale_pos (hs : 0 < s) : 0 < dualScale s := by unfold dualScale; positivity

theorem dualScale_antitone (hs : 0 < s) (hr : s ≤ r) : dualScale r ≤ dualScale s :=
  one_div_le_one_div_of_le (by positivity) (by gcongr)

theorem kernel_dual (hs : 0 < s) (z : ℤ) :
    kernel (dualScale s) z = exp (-2 * π^2 * s^2 * (z : ℝ)^2) := by
  unfold kernel dualScale
  congr 1
  field_simp

/-- The Gaussian transformation formula at the scale of the integer lattice. -/
theorem theta_dual (hs : 0 < s) :
    theta s = √(2 * π) * partition (dualScale s) := by
  let a := 1 / (2 * π * s^2)
  have ha : 0 < a := by unfold a; positivity
  have h₁ (z : ℤ) : exp (-π * a * (z : ℝ)^2) = kernel s z := by
    unfold kernel a
    congr 1
    field_simp
  have h₂ (z : ℤ) : exp (-π / a * (z : ℝ)^2) = kernel (dualScale s) z := by
    rw [kernel_dual hs]
    unfold a
    congr 1
    field_simp
  have h₃ : 1 / a ^ (1 / 2 : ℝ) = √(2 * π) * s := by
    rw [← sqrt_eq_rpow]
    unfold a
    rw [sqrt_div zero_le_one, sqrt_one, sqrt_mul (by positivity), sqrt_sq hs.le, one_div_one_div]
  have h := Real.tsum_exp_neg_mul_int_sq ha
  simp only [h₁, h₂, h₃] at h
  rw [theta, partition, partition, h]
  field_simp

theorem theta_antitone (hs : 0 < s) (hr : s ≤ r) : theta r ≤ theta s := by
  have hr' := hs.trans_le hr
  rw [theta_dual hr', theta_dual hs]
  exact mul_le_mul_of_nonneg_left
    (partition_mono (dualScale_pos hr') (dualScale_antitone hs hr)) (sqrt_nonneg _)

theorem partition_lower (hs : 0 < s) : √(2 * π) * s ≤ partition s := by
  apply (le_div_iff₀ hs).mp
  rw [← theta, theta_dual hs]
  exact le_mul_of_one_le_right (sqrt_nonneg _) (one_le_partition (dualScale_pos hs))

theorem partition_bound : ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → partition s ≤ C * (1 + s) := by
  have hp := partition_pos zero_lt_one
  refine ⟨partition 1, hp, fun s hs => ?_⟩
  rcases le_total s 1 with h | h
  · exact (partition_mono hs h).trans (le_mul_of_one_le_right hp.le (by linarith))
  have hu := theta_antitone zero_lt_one h
  rw [theta, theta, div_one, div_le_iff₀ hs] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (by linarith) hp.le)

/-- A two-sided comparison by reversing the order of the scales. -/
theorem partition_tangent (hs : 0 < s) (hr : 0 < r) :
    (1/(2*s^2) - 1/(2*r^2)) * rawSecond s ≤ partition r - partition s := by
  let d := 1/(2*s^2) - 1/(2*r^2)
  have h (z : ℤ) : d * ((z : ℝ)^2 * kernel s z) ≤ kernel r z - kernel s z := by
    have he : exp (d * (z : ℝ)^2) * kernel s z = kernel r z := by
      unfold kernel d
      rw [← exp_add]
      congr 1
      ring
    have ht := mul_le_mul_of_nonneg_right (add_one_le_exp (d * (z : ℝ)^2)) (kernel_pos s z).le
    rw [he] at ht
    linarith only [ht]
  have ht := ((kernel_second_summable hs).mul_left d).tsum_le_tsum h
    ((kernel_summable hr).sub (kernel_summable hs))
  rw [tsum_mul_left, (kernel_summable hr).tsum_sub (kernel_summable hs)] at ht
  exact ht

private theorem right_bound (hs : 0 < s) (hr : s < r) :
    (r+s) * rawSecond s ≤ 2*s*r^2 * partition s := by
  have hr' := hs.trans hr
  have ht := partition_tangent hs hr'
  have hp := theta_antitone hs hr.le
  rw [theta, theta, div_le_div_iff₀ hr' hs] at hp
  field_simp at ht
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hr)
  linarith only [ht, mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*s*r^2 by positivity)]

theorem law_second_le (hs : 0 < s) : (∑' z : ℤ, (z : ℝ)^2 * law s z) ≤ s^2 := by
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] s) (𝓝 s) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h : (s+s) * rawSecond s ≤ 2*s*s^2 * partition s := by
    refine le_of_tendsto_of_tendsto ((ht.add_const s).mul_const (rawSecond s))
      (((ht.pow 2).const_mul (2*s)).mul_const (partition s)) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact right_bound hs hr
  rw [law_second, div_le_iff₀ (partition_pos hs)]
  apply le_of_mul_le_mul_left _ (add_pos hs hs)
  linarith only [h]

end EntropySubgroups.Theta
