import CriticalAbsorption.Tilt

/-!
# A finite cutoff paid for by the fourth-order gain

The cutoff is arbitrary. The inequality on the tail uses the square
of a linear form and does not require an untruncated fourth moment.
-/

namespace CriticalAbsorption

open MeasureTheory Real Set Filter

noncomputable section

def tailSquare (a x : ℝ) := if a < |x| then x^2 else 0

theorem tailSquare_bounds (a x : ℝ) : 0 ≤ tailSquare a x ∧ tailSquare a x ≤ x^2 := by
  unfold tailSquare
  split <;> exact ⟨by positivity, by first | exact le_rfl | positivity⟩

private theorem third_cutoff {a B T : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (hT : 0 < T)
    (x : ℝ) :
    2 * B * (thirdCost x - a * x^2) ≤ B^2 / T * tailSquare a x + T * fourthGain x := by
  unfold tailSquare
  split
  next hx =>
    have hs : 2 * B * min |x| 1 ≤ B^2 / T + T * (min |x| 1)^2 := by
      rw [← sub_le_iff_le_add, le_div_iff₀ hT]
      nlinarith [sq_nonneg (B - T * min |x| 1)]
    unfold thirdCost fourthGain
    have hn : 0 ≤ 2 * B * (a * x^2) := by positivity
    linarith [mul_le_mul_of_nonneg_right hs (sq_nonneg x)]
  next hx =>
    have h : thirdCost x ≤ a*x^2 := by
      rw [thirdCost, mul_comm]
      exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (not_lt.mp hx)) (sq_nonneg _)
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h)).trans
      (add_nonneg (by simp) (mul_nonneg hT.le (fourthGain_bounds x).1))

namespace Step

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : Step μ)

def tail (a : ℝ) := ∫ ω, tailSquare a (S.X ω) ∂μ

theorem tail_int (a : ℝ) : Integrable (fun ω ↦ tailSquare a (S.X ω)) μ := by
  have hm : Measurable (fun ω ↦ tailSquare a (S.X ω)) :=
    Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp S.mx))
      (S.mx.pow_const 2) measurable_const
  refine S.sq.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (tailSquare_bounds _ _).1]
  exact (tailSquare_bounds _ _).2

theorem tail_tendsto : Tendsto (fun j : ℕ ↦ S.tail j) atTop (nhds 0) := by
  have he : (∫ _ : Ω, (0 : ℝ) ∂μ) = 0 := by simp
  rw [← he]
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ S.X ω ^ 2)
    (fun j ↦ (S.tail_int j).aestronglyMeasurable) S.sq ?_ ?_
  · intro j
    refine Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (tailSquare_bounds _ _).1]
    exact (tailSquare_bounds _ _).2
  · refine Eventually.of_forall fun ω ↦ ?_
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop |S.X ω|)] with i hi
    exact (if_neg (not_lt.mpr hi) : tailSquare i (S.X ω) = 0).symm

theorem third_sq {a T : ℝ} (ha : 0 ≤ a) (hT : 0 < T) (ht : S.tail a ≤ T) :
    S.third^2 ≤ 4 * (a * S.second)^2 + 2 * T * S.fourth := by
  have hp := integral_mono
    ((S.third_int.sub (S.sq.const_mul a)).const_mul (2 * S.third))
    (((S.tail_int a).const_mul (S.third^2 / T)).add (S.fourth_int.const_mul T))
    (fun w ↦ third_cutoff ha S.third_nonneg hT _)
  simp only [Pi.add_apply, Pi.sub_apply] at hp
  erw [integral_const_mul, integral_sub S.third_int (S.sq.const_mul _), integral_const_mul,
    integral_add ((S.tail_int a).const_mul _) (S.fourth_int.const_mul _),
    integral_const_mul, integral_const_mul] at hp
  change 2 * S.third * (S.third - a * S.second) ≤
    S.third^2 / T * S.tail a + T * S.fourth at hp
  have hs : S.third^2 / T * S.tail a ≤ S.third^2 :=
    (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ S.third^2 / T)).trans_eq
      (div_mul_cancel₀ _ hT.ne')
  nlinarith [sq_nonneg (S.third - 2 * (a * S.second))]

theorem third_small {a : ℝ} (ha : 0 ≤ a) :
    S.third ≤ a * S.second + S.tail a := by
  have hi := integral_mono S.third_int ((S.sq.const_mul a).add (S.tail_int a)) (fun ω ↦ by
    simp only [Pi.add_apply, tailSquare]
    split
    · exact (thirdCost_bounds _).2.trans (le_add_of_nonneg_left (by positivity))
    next hh =>
      rw [add_zero, thirdCost, mul_comm]
      exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (not_lt.mp hh)) (sq_nonneg _))
  simp only [Pi.add_apply] at hi
  rw [integral_add (S.sq.const_mul _) (S.tail_int _), integral_const_mul] at hi
  exact hi

end Step

end

end CriticalAbsorption
