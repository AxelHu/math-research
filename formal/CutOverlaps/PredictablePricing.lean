import CutOverlaps.PredictableHistory

noncomputable section

/-! Iterating over deterministic clock times also
covers a random terminal time known in advance, by
switching off all later rows. -/

open MeasureTheory Real Finset
namespace CutOverlaps.Dictionary.Predict.Rows

variable {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
    [Fintype I] {F : ℕ → I → Ω → ℝ} {G : ℕ → Set Ω}
    {Q : Measure Ω} [IsProbabilityMeasure Q] {D η : ℝ} {n : ℕ}
    (r : Rows F G Q D η n)
include r

theorem step (hd : 0 < D) (hn : 0 ≤ η) {k : ℕ} (hk : k < n) :
    (∫ y, exp (carry F G (k+1) y/D) ∂Q) ≤
      (∫ y, exp (carry F G k y/D) ∂Q) * exp (slope/D*η) := by
  have cells (f : Ω → ℝ) :
      (∫ x, f x ∂Q) = ∑ C ∈ (r.past k).parts, ∫ x in C, f x ∂Q := by
    simpa only [Set.univ_inter,Measure.restrict_univ] using
      (r.past k).integral_sum Q MeasurableSet.univ (f := f) Integrable.of_finite
  rw [cells,cells (fun y => exp (carry F G k y/D)),sum_mul]
  exact sum_le_sum fun C h => r.history hd hn hk C h

theorem iterate (hd : 0 < D) (hn : 0 ≤ η) {k : ℕ} (hk : k ≤ n) :
    (∫ y, exp (carry F G k y/D) ∂Q) ≤ exp ((k:ℝ) * (slope/D*η)) := by
  induction k with
  | zero => simp [carry]
  | succ k ih =>
    refine (r.step hd hn (show k < n by omega)).trans ?_
    rw [Nat.cast_succ,add_mul,one_mul,exp_add]
    exact mul_le_mul_of_nonneg_right (ih (by omega)) (exp_pos _).le

end CutOverlaps.Dictionary.Predict.Rows

/-! A predictable truncation controls the expected
true bill by the sum of the reference thresholds plus
one full-word relative entropy. -/

open MeasureTheory Real
namespace CutOverlaps.Dictionary.Predict.Rows

variable {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Ω]
    [Fintype I] {F : ℕ → I → Ω → ℝ} {G : ℕ → Set Ω}
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {D η : ℝ} {n : ℕ} (r : Rows F G Q D η n)
include r

theorem transfer (hd : 0 < D) (hn : 0 ≤ η) (dom : covers P Q) :
    (∫ y, carry F G n y ∂P) ≤ (exp 1 - 1)*(n:ℝ)*η + D*cost P Q := by
  refine (scaled dom hd _ _ (r.iterate hd hn le_rfl)).trans_eq ?_
  unfold slope
  field_simp
  ring

end CutOverlaps.Dictionary.Predict.Rows
