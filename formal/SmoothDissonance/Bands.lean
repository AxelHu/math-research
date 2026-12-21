import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Averaging in the common frequency coordinate, after the local
Plancherel inequality. The auxiliary factor may depend on the word. -/

open MeasureTheory Finset
namespace SmoothDissonance.Bands

variable {W Q R : Type*} [Fintype W] [Fintype Q] [Fintype R]
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem weighted_square (w cost : W → ℝ) (hw : ∀ a, 0 ≤ w a) :
    (∑ a, w a * cost a)^2 ≤ (∑ a, w a) * ∑ a, w a * (cost a)^2 := by
  apply sum_sq_le_sum_mul_sum_of_sq_eq_mul univ
  · exact fun a _ => hw a
  · exact fun a _ => mul_nonneg (hw a) (sq_nonneg _)
  · intro a _
    ring

/-- The bound on the auxiliary factor is used inside the frequency integral.
The first factor only has a bound after averaging over the words. -/
theorem energy (w : W → ℝ) (f : X → ℝ) (g k : W → X → ℝ)
    {H J : ℝ} (hw : ∀ a, 0 ≤ w a) (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ a x, 0 ≤ g a x) (hJ : 0 ≤ J)
    (hdir : ∀ x, ∑ a, w a * g a x ≤ H) (haux : ∀ a x, k a x ≤ J)
    (hint : Integrable f μ)
    (hint' : ∀ a, Integrable (fun x => f x * g a x * k a x) μ) :
    ∑ a, w a * (∫ x, f x * g a x * k a x ∂μ) ≤ H * J * ∫ x, f x ∂μ := by
  have ha (a : W) : Integrable (fun x => w a * (f x * g a x * k a x)) μ :=
    (hint' a).const_mul _
  calc
    _ = ∫ x, ∑ a, w a * (f x * g a x * k a x) ∂μ := by
      rw [integral_finset_sum _ (fun a _ => ha a)]
      simp only [integral_const_mul]
    _ ≤ ∫ x, (H * J) * f x ∂μ := by
      apply integral_mono (integrable_finset_sum _ (fun a _ => ha a)) (hint.const_mul _)
      intro x
      calc
        _ ≤ ∑ a, (w a * g a x) * (J * f x) := by
          apply sum_le_sum
          intro a _
          calc
            _ ≤ w a * (f x * g a x * J) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (haux a x) (mul_nonneg (hf x) (hg a x))) (hw a)
            _ = _ := by ring
        _ ≤ _ := by
          dsimp only
          rw [← sum_mul, mul_assoc H J]
          exact mul_le_mul_of_nonneg_right (hdir x) (mul_nonneg hJ (hf x))
    _ = _ := integral_const_mul _ _

/-- Cost on a single pair of coarse cubes. The estimate hpl is the
square bound from the physical ball and Plancherel for a single word.
It allows any dependence on that word in the auxiliary average. -/
theorem pair (w cost : W → ℝ) (f : X → ℝ) (g k : W → X → ℝ)
    {H J A F : ℝ} (hw : ∀ a, 0 ≤ w a) (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ a x, 0 ≤ g a x) (hH : 0 ≤ H) (hJ : 0 ≤ J)
    (hdir : ∀ x, ∑ a, w a * g a x ≤ H) (haux : ∀ a x, k a x ≤ J)
    (hint : Integrable f μ)
    (hint' : ∀ a, Integrable (fun x => f x * g a x * k a x) μ)
    (hmass : ∑ a, w a ≤ A) (hgauss : (∫ x, f x ∂μ) ≤ F)
    (hpl : ∀ a, (cost a)^2 ≤ ∫ x, f x * g a x * k a x ∂μ) :
    (∑ a, w a * cost a)^2 ≤ A * (H * J * F) := by
  have hsum : 0 ≤ ∑ a, w a := sum_nonneg fun a _ => hw a
  apply (weighted_square w cost hw).trans
  apply mul_le_mul hmass _ (sum_nonneg fun a _ => mul_nonneg (hw a) (sq_nonneg _))
    (hsum.trans hmass)
  calc
    _ ≤ ∑ a, w a * (∫ x, f x * g a x * k a x ∂μ) :=
      sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpl a) (hw a)
    _ ≤ H * J * (∫ x, f x ∂μ) := energy w f g k hw hf hg hJ hdir haux hint hint'
    _ ≤ _ := mul_le_mul_of_nonneg_left hgauss (mul_nonneg hH hJ)

/-- Sum in the auxiliary cubes first. F is the product of the mass of
the second cube and its maximal mass in a fine ball. Only the number
of auxiliary cubes and their total mass enter. -/
theorem sum_pairs (cost : Q → R → ℝ) (F : Q → ℝ) (m : R → ℝ)
    {A H J T : ℝ} (hF : ∀ q, 0 ≤ F q)
    (hA : 0 ≤ A) (hH : 0 ≤ H) (hJ : 0 ≤ J)
    (hm : ∑ r, m r ≤ 1) (hnum : (Fintype.card R : ℝ) ≤ T)
    (hp : ∀ q r, (cost q r)^2 ≤ A * (H * (J * m r) * F q)) :
    ∑ q, ∑ r, cost q r ≤ Real.sqrt (T * (A * H * J)) * ∑ q, Real.sqrt (F q) := by
  rw [mul_sum]
  apply sum_le_sum
  intro q _
  have hs : (∑ r, cost q r)^2 ≤ (Fintype.card R : ℝ) * ∑ r, (cost q r)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : R => (1:ℝ)) (cost q)
  have hT : 0 ≤ T := (Nat.cast_nonneg _).trans hnum
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  apply hs.trans
  calc
    _ ≤ T * ∑ r, (A * H * J * F q) * m r := by
      apply mul_le_mul hnum _ (sum_nonneg fun r _ => sq_nonneg _) hT
      apply sum_le_sum
      intro r _
      exact (hp q r).trans_eq (by ring)
    _ ≤ T * ((A * H * J * F q) * 1) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hm (mul_nonneg (by positivity) (hF q))) hT
    _ = _ := by ring

end SmoothDissonance.Bands
