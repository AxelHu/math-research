import CutOverlaps.StepRectangleTest

/-! Alternate a horizontal and a vertical doubling. Thus a deficit
of joint entropy gives a single translation in one of two directions.
The test still sees both coordinates. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Classical
namespace CutOverlaps.Step.Plane
open Dictionary Cells

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X → GridPoint)

def contrast (d : ℕ) :=
  max (gain μ x d d) (gain μ (Prod.swap ∘ x) d (d+d))

def square (k : ℕ) := level μ x (2^k) (2^k)

omit [MeasurableSingletonClass X] [Finite X] [IsProbabilityMeasure μ] in
theorem level_swap (d e : ℕ) :
    level μ x d e = level μ (Prod.swap ∘ x) e d := by
  unfold level
  exact integral_congr_ae (Eventually.of_forall fun y => potential_swap μ x d e (x y))

theorem square_step (k : ℕ) :
    2 * Real.log 2 - (square μ x (k+1) - square μ x k) ≤ 2 * contrast μ x (2^k) := by
  let d : ℕ := 2^k
  have hd : 0 < (d:ℕ) := by unfold d; positivity
  have a := (doubling μ x hd hd).trans (le_max_left _ (gain μ (Prod.swap ∘ x) d (d+d)))
  have b := (doubling μ (Prod.swap ∘ x) hd (add_pos hd hd)).trans
    (le_max_right (gain μ x d d) _)
  rw [← level_swap μ x (d+d) d,← level_swap μ x (d+d) (d+d)] at b
  unfold square
  rw [pow_succ,mul_two]
  change 2 * Real.log 2 - (level μ x (d+d) (d+d) - level μ x d d) ≤
    2 * max (gain μ x d d) (gain μ (Prod.swap ∘ x) d (d+d))
  linarith only [a,b]

theorem telescope (L : ℕ) :
    (L - Dictionary.price μ x / 2) * Real.log 2 ≤
      ∑ k ∈ Finset.range L, contrast μ x (2^k) := by
  have start : square μ x 0 = -Dictionary.price μ x * Real.log 2 := by
    simpa [square,level] using initial μ x
  have h := Finset.sum_le_sum (s := Finset.range L) (fun k _ => square_step μ x k)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
      Finset.sum_range_sub,start,← Finset.mul_sum] at h
  have hn : square μ x L ≤ 0 := integral_nonpos fun y => potential_nonpos μ x _ _ _
  linarith only [h,hn]

theorem response_mem {f : GridPoint → ℝ} (hf : ∀ z, f z ∈ Icc 0 1) (z : GridPoint) :
    response μ x f z ∈ Icc 0 1 := by
  refine ⟨integral_nonneg (fun _ => (hf _).1),?_⟩
  simpa using integral_mono (μ := μ) (f := fun y => f (x y + z))
    (g := fun _ => (1:ℝ)) Integrable.of_finite Integrable.of_finite (fun _ => (hf _).2)

theorem gain_le {d e : ℕ} (hd : 0 < d) (he : 0 < e) : gain μ x d e ≤ 1 := by
  have h (z : GridPoint) : test μ x d e z ∈ Icc 0 1 :=
    smooth_mem hd he (fraction_mem μ x d e) z
  exact (sub_le_self _ (response_mem μ x h 0).1).trans (response_mem μ x h _).2

theorem contrast_le {d : ℕ} (hd : 0 < d) : contrast μ x d ≤ 1 :=
  max_le (gain_le μ x hd hd) (gain_le μ (Prod.swap ∘ x) hd (add_pos hd hd))

end CutOverlaps.Step.Plane
