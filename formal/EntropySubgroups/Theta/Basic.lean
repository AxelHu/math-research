import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The discrete Gaussian on the integers

The unnormalised second moment admits an elementary quartic bound at
small scales. The majorant uses the reciprocal square series with its
zero term set to zero.
-/

noncomputable section

open Filter Real

namespace EntropySubgroups.Theta

def kernel (s : ℝ) (z : ℤ) := exp (-((z : ℝ)^2) / (2*s^2))

def partition (s : ℝ) := ∑' z : ℤ, kernel s z

def theta (s : ℝ) := partition s / s

def law (s : ℝ) (z : ℤ) := kernel s z / partition s

def rawSecond (s : ℝ) := ∑' z : ℤ, (z : ℝ)^2 * kernel s z

variable {s r : ℝ}

theorem kernel_pos (s : ℝ) (z : ℤ) : 0 < kernel s z := exp_pos _

@[simp] theorem kernel_zero (s : ℝ) : kernel s 0 = 1 := by simp [kernel]

private theorem second_majorant (hs : 0 < s) (z : ℤ) :
    (z : ℝ)^2 * kernel s z ≤ 16*s^4 * (1/(z : ℝ)^2) := by
  by_cases hz : z = 0
  · simp [hz]
  let x := (z : ℝ)^2 / (4*s^2)
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ exp x := by linarith only [add_one_le_exp x]
  have he : kernel s z = exp (-(2*x)) := by
    unfold kernel x
    congr 1
    ring
  have hb : x^2 * kernel s z ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hx' 2) (kernel_pos s z).le).trans
    rw [he, ← exp_nat_mul, Nat.cast_ofNat, ← exp_add, add_neg_cancel, exp_zero]
  have hz' : (z : ℝ) ≠ 0 := by exact_mod_cast hz
  calc
    _ = (16*s^4 * (1/(z : ℝ)^2)) * (x^2 * kernel s z) := by
      unfold x
      field_simp
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hb

private theorem summable_majorant (s : ℝ) :
    Summable (fun z : ℤ => 16*s^4 * (1/(z : ℝ)^2)) :=
  (Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).mul_left _

theorem kernel_second_summable (hs : 0 < s) :
    Summable (fun z : ℤ => (z : ℝ)^2 * kernel s z) :=
  Summable.of_nonneg_of_le (fun z => mul_nonneg (sq_nonneg _) (kernel_pos s z).le)
    (second_majorant hs) (summable_majorant s)

/-- One constant works at every scale. Only the small scales will need this estimate. -/
theorem rawSecond_quartic :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → rawSecond s ≤ C * s^4 := by
  let D := ∑' z : ℤ, 1/(z : ℝ)^2
  have hD : 0 ≤ D := tsum_nonneg (fun _ => by positivity)
  refine ⟨16*D+1, by positivity, fun s hs => ?_⟩
  have h := (kernel_second_summable hs).tsum_le_tsum (second_majorant hs)
    (summable_majorant s)
  rw [tsum_mul_left] at h
  change rawSecond s ≤ 16*s^4 * D at h
  linarith only [h, show 0 ≤ s^4 by positivity]

theorem kernel_summable (hs : 0 < s) : Summable (kernel s) := by
  refine Summable.of_norm_bounded_eventually (kernel_second_summable hs) ?_
  filter_upwards [eventually_cofinite_ne (0 : ℤ)] with z hz
  rw [Real.norm_of_nonneg (kernel_pos s z).le]
  apply le_mul_of_one_le_left (kernel_pos s z).le
  have hz' : (1 : ℤ) ≤ z^2 := Int.add_one_le_of_lt (sq_pos_of_ne_zero hz)
  exact_mod_cast hz'

theorem one_le_partition (hs : 0 < s) : 1 ≤ partition s := by
  simpa only [kernel_zero, partition] using
    (kernel_summable hs).le_tsum 0 (fun z _ => (kernel_pos s z).le)

theorem partition_pos (hs : 0 < s) : 0 < partition s :=
  zero_lt_one.trans_le (one_le_partition hs)

theorem theta_pos (hs : 0 < s) : 0 < theta s := div_pos (partition_pos hs) hs

theorem law_pos (hs : 0 < s) (z : ℤ) : 0 < law s z :=
  div_pos (kernel_pos s z) (partition_pos hs)

theorem law_hasSum (hs : 0 < s) : HasSum (law s) 1 := by
  have h : HasSum (kernel s) (partition s) := (kernel_summable hs).hasSum
  simpa only [law, div_self (partition_pos hs).ne'] using h.div_const (partition s)

theorem law_sum (hs : 0 < s) : ∑' z : ℤ, law s z = 1 := (law_hasSum hs).tsum_eq

theorem law_second_summable (hs : 0 < s) :
    Summable (fun z : ℤ => (z : ℝ)^2 * law s z) := by
  simpa only [law, ← mul_div_assoc] using
    (kernel_second_summable hs).div_const (partition s)

theorem law_second (s : ℝ) :
    (∑' z : ℤ, (z : ℝ)^2 * law s z) = rawSecond s / partition s := by
  simp only [law, ← mul_div_assoc, tsum_div_const, rawSecond]

theorem kernel_mono (hs : 0 < s) (hr : s ≤ r) (z : ℤ) : kernel s z ≤ kernel r z := by
  unfold kernel
  rw [neg_div, neg_div]
  exact exp_le_exp.mpr (neg_le_neg
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by gcongr)))

theorem partition_mono (hs : 0 < s) (hr : s ≤ r) : partition s ≤ partition r :=
  (kernel_summable hs).tsum_le_tsum (kernel_mono hs hr) (kernel_summable (hs.trans_le hr))

end EntropySubgroups.Theta
