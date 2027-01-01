import PNCF
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Probability measures for the normalized tails -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

open MeasureTheory
open scoped ComplexConjugate

def fourier (μ : Measure ℝ) (t : ℝ) : ℂ := ∫ x, wave (t*x) ∂μ

theorem fourier_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    ‖fourier μ t‖ ≤ 1 := by
  unfold fourier
  exact (norm_integral_le_integral_norm _).trans (by
    simp [wave_unit,integral_const])

theorem fourier_neg (μ : Measure ℝ) (t : ℝ) : fourier μ (-t) = conj (fourier μ t) := by
  unfold fourier
  simp_rw [neg_mul,wave_negative]
  exact integral_conj

/-- The normalized tails are given by taking one digit independently
of the next tail. Continuity is used only for the bounded test waves. -/
structure Digits (b : ℕ) (a : ℝ) where
  w : ℕ → Law b a
  tail : ℕ → Measure ℝ
  prob : ∀ l, IsProbabilityMeasure (tail l)
  mix : ∀ l, ∀ f : ℝ → ℂ, Continuous f → (∀ x, ‖f x‖ ≤ 1) →
    (∫ x, f x ∂(tail l)) =
      ∑ j ∈ range b, ((w l).weight j:ℂ) *
        ∫ x, f ((j+x)/b) ∂(tail (l+1))

namespace Digits

variable {b : ℕ} {a : ℝ} (P : Digits b a)

theorem recursion (hb : 1 < b) (l : ℕ) (t : ℝ) :
    fourier (P.tail l) (b*t) =
    charDigit b (P.w l).weight t * fourier (P.tail (l+1)) t := by
  have b0 : (b:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hb).ne'
  have f : Continuous (fun x : ℝ => wave (b*t*x)) :=
    wave_cont.comp (continuous_const.mul continuous_id)
  have id (j : ℕ) (x : ℝ) :
      wave (b*t*((j+x)/b)) = wave (j*t) * wave (t*x) := by
    rw [← wave_add]
    congr 1
    field_simp
  unfold fourier charDigit
  rw [P.mix l _ f (fun x => (wave_unit _).le),sum_mul]
  refine sum_congr rfl (fun j _ => ?_)
  simp_rw [id j]
  rw [mul_assoc]
  congr 1
  exact integral_const_mul (wave (j*t)) (fun x => wave (t*x))

def toCF (hb : 1 < b) : DigitCF b a where
  w := P.w
  value l := fourier (P.tail l)
  bound l t := by
    letI := P.prob l
    exact fourier_le _ t
  step := P.recursion hb

end Digits

end Normality
