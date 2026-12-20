import ThreeIndicators.Radical
import Mathlib.Tactic.Positivity

/-! Removing common bits and outward rounding preserve a real comparison. -/

noncomputable section
namespace ThreeIndicators

theorem bounds_two :
    141421356237309504880 ≤ 100000000000000000000 * Real.sqrt 2 ∧
    100000000000000000000 * Real.sqrt 2 ≤ 141421356237309504881 := by
  constructor <;> rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,
    Real.sq_sqrt (by norm_num)] <;> norm_num

theorem bounds_three :
    173205080756887729352 ≤ 100000000000000000000 * Real.sqrt 3 ∧
    100000000000000000000 * Real.sqrt 3 ≤ 173205080756887729353 := by
  constructor <;> rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,
    Real.sq_sqrt (by norm_num)] <;> norm_num

theorem bounds_six :
    244948974278317809819 ≤ 100000000000000000000 * Real.sqrt 2 * Real.sqrt 3 ∧
    100000000000000000000 * Real.sqrt 2 * Real.sqrt 3 ≤ 244948974278317809820 := by
  constructor <;> rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,mul_pow,
    Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)] <;> norm_num

def residual (x y : Four) : ℝ :=
  combine (trim x.a y.a) (trim x.b y.b) (trim x.c y.c) (trim x.d y.d)

theorem round_down (x y : Four) : (lower x y : ℝ) ≤ 100000000000000000000 * residual x y := by
  unfold lower residual combine
  push_cast
  linear_combination (trim x.b y.b : ℝ) * bounds_two.1 +
    (trim x.c y.c : ℝ) * bounds_three.1 + (trim x.d y.d : ℝ) * bounds_six.1

theorem round_up (x y : Four) : 100000000000000000000 * residual x y ≤ (upper x y : ℝ) := by
  unfold upper residual combine
  push_cast
  linear_combination (trim x.b y.b : ℝ) * bounds_two.2 +
    (trim x.c y.c : ℝ) * bounds_three.2 + (trim x.d y.d : ℝ) * bounds_six.2

theorem trim_difference (x y : ℕ) : (trim x y : ℝ) - trim y x = (x : ℝ) - y := by
  rw [trim,trim,Nat.cast_sub Nat.and_le_left,Nat.cast_sub Nat.and_le_left,Nat.and_comm]
  ring

theorem residual_difference (x y : Four) :
    residual x y - residual y x = x.value - y.value := by
  unfold residual Four.value combine
  linear_combination trim_difference x.a y.a + Real.sqrt 2 * trim_difference x.b y.b +
    Real.sqrt 3 * trim_difference x.c y.c + Real.sqrt 2 * Real.sqrt 3 * trim_difference x.d y.d

theorem rounding_sound {x y : Four} (h : upper y x ≤ lower x y) : y.value ≤ x.value := by
  have hn : (upper y x : ℝ) ≤ lower x y := Nat.cast_le.mpr h
  have hr := (round_up y x).trans (hn.trans (round_down x y))
  have hm := (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 100000000000000000000)).mp hr
  rw [← sub_nonneg,← residual_difference]
  exact sub_nonneg.mpr hm

end ThreeIndicators
