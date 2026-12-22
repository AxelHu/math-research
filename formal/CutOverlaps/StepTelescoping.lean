import CutOverlaps.StepDoubling

/-! A scale-by-scale certificate for discrete entropy. The sum
of the expected differences for these tests controls the full
deficit, without an additive rounding loss. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.Step
open Dictionary

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X → ℤ)

def response (f : ℤ → ℝ) (z : ℤ) := ∫ y, f (x y + z) ∂μ

def contrast (d : ℕ) :=
  response μ x (test μ x d) d - response μ x (test μ x d) 0

def level (k : ℕ) := ∫ y, potential μ x (2^k) (x y) ∂μ

theorem level_zero : level μ x 0 = -Dictionary.price μ x * Real.log 2 := by
  simpa [level] using initial μ x

theorem doubling (k : ℕ) :
    Real.log 2 - (level μ x (k+1) - level μ x k) ≤ contrast μ x (2^k) := by
  have h :
      (∫ y, Real.log 2 + potential μ x (2^k) (x y) -
         potential μ x (2^k+2^k) (x y) ∂μ) ≤
      ∫ y, test μ x (2^k) (x y + ((2^k : ℕ):ℤ)) - test μ x (2^k) (x y) ∂μ := by
    refine integral_mono_ae Integrable.of_finite Integrable.of_finite ?_
    filter_upwards [Angles.live_ae μ (label x)] with y hy
    exact step_average μ x (by positivity) hy
  rw [integral_sub Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite,
      integral_const,probReal_univ,one_smul,
      integral_sub Integrable.of_finite Integrable.of_finite] at h
  unfold level contrast response
  rw [pow_succ,mul_two]
  simpa only [add_zero, sub_sub_eq_add_sub] using h

theorem telescope (L : ℕ) :
    (L - Dictionary.price μ x) * Real.log 2 ≤
      ∑ k ∈ Finset.range L, contrast μ x (2^k) := by
  have h := Finset.sum_le_sum (s := Finset.range L) (fun k _ => doubling μ x k)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_range_sub, level_zero] at h
  have hn : level μ x L ≤ 0 := integral_nonpos fun y => potential_nonpos μ x _ _
  linarith only [h,hn]

theorem response_mem {f : ℤ → ℝ} (hf : ∀ z, f z ∈ Icc 0 1) (z : ℤ) :
    response μ x f z ∈ Icc 0 1 := by
  refine ⟨integral_nonneg (fun _ => (hf _).1),?_⟩
  simpa using integral_mono (μ := μ) (f := fun y => f (x y + z))
    (g := fun _ => (1:ℝ)) Integrable.of_finite Integrable.of_finite (fun _ => (hf _).2)

theorem contrast_le {d : ℕ} (hd : 0 < d) : contrast μ x d ≤ 1 :=
  (sub_le_self _ (response_mem μ x (test_mem μ x hd) 0).1).trans
    (response_mem μ x (test_mem μ x hd) d).2

end CutOverlaps.Step
