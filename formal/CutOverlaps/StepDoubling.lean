import CutOverlaps.StepBoxes

/-! A posterior test detects one step of the entropy deficit.
The same function tests both halves of the window. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.Step
open Dictionary

private theorem log_left {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    Real.log 2 + Real.log a - Real.log (a+b) ≤ 1 - 2*(b/(a+b)) := by
  have p := add_pos_of_pos_of_nonneg ha hb
  rw [← Real.log_mul (by norm_num) ha.ne',
    ← Real.log_div (by positivity) p.ne']
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
  field_simp
  ring

private theorem log_right {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Real.log 2 + Real.log b - Real.log (a+b) ≤ 2*(b/(a+b)) - 1 := by
  have p := add_pos_of_nonneg_of_pos ha hb
  rw [← Real.log_mul (by norm_num) hb.ne',
    ← Real.log_div (by positivity) p.ne', ← mul_div_assoc]
  exact Real.log_le_sub_one_of_pos (by positivity)

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X → ℤ)

def test (d : ℕ) := average d (fraction μ x d)

theorem test_mem {d : ℕ} (hd : 0 < d) (z : ℤ) : test μ x d z ∈ Icc 0 1 :=
  average_mem hd (fraction_mem μ x d) z

theorem test_dist {d : ℕ} (hd : 0 < d) (z w : ℤ) :
    |test μ x d z - test μ x d w| * d ≤ |(z:ℝ)-w| :=
  average_dist hd (fraction_mem μ x d) z w

theorem step_point {d : ℕ} {z : ℤ} (hz : 0 < mass μ x d z) :
    Real.log 2 + Real.log (mass μ x d z) -
      (Real.log (mass μ x (d+d) z) + Real.log (mass μ x (d+d) (z+d)))/2 ≤
      fraction μ x d (z+d) - fraction μ x d z := by
  have a := log_left hz (show 0 ≤ mass μ x d (z-d) from measureReal_nonneg)
  have b := log_right (show 0 ≤ mass μ x d (z+d) from measureReal_nonneg) hz
  unfold fraction
  rw [mass_add μ x d z, mass_add μ x d (z+d),add_sub_cancel_right]
  linarith only [a,b]

theorem step_average {d : ℕ} (hd : 0 < d) {y : X}
    (h : 0 < μ.real ((label x).atPoint y)) :
    Real.log 2 + potential μ x d (x y) - potential μ x (d+d) (x y) ≤
      test μ x d (x y+d) - test μ x d (x y) := by
  have pd : 0 < (d:ℝ) := by positivity
  have key := Finset.sum_le_sum (s := Finset.range d) fun i hi =>
    step_point μ x (mass_live μ x (Finset.mem_range.mp hi) h)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    show ∀ i : ℕ, x y + (i:ℤ) + d = x y + d + i by intro; ring] at key
  unfold potential test
  rw [average_double]
  unfold average
  field_simp
  linarith only [key]

end CutOverlaps.Step
