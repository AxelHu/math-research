import CutOverlaps.RungPosterior
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

noncomputable section

/-! Finite change of law. All relative entropies in
this calculation are in natural units. The reference
law need only dominate the sampled atoms. -/

open MeasureTheory Finset Real
namespace CutOverlaps.Dictionary.Predict

theorem tilted {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (support : 0 < p → 0 < q) (z t : ℝ) :
    p*t ≤ p*(log p - log q) + p*z + (q*exp (t-z)-p) := by
  rcases hp.eq_or_lt with rfl|pos
  · simpa using mul_nonneg hq (exp_pos (t-z)).le
  have qp := support pos
  have a := log_le_sub_one_of_pos (div_pos (mul_pos qp (exp_pos (t-z))) pos)
  rw [log_div (mul_pos qp (exp_pos (t-z))).ne' pos.ne',
    log_mul qp.ne' (exp_pos _).ne',log_exp] at a
  have h := mul_le_mul_of_nonneg_right a pos.le
  rw [sub_mul _ 1,div_mul_cancel₀ _ pos.ne',one_mul] at h
  linarith only [h]

variable {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)

def cost := ∫ x, log (P.real {x}) - log (Q.real {x}) ∂P

def covers := ∀ x, 0 < P.real {x} → 0 < Q.real {x}

variable [MeasurableSingletonClass Ω] [Fintype Ω] [IsProbabilityMeasure P]

theorem integral (g : Ω → ℝ) : (∫ x, g x ∂P) = ∑ x, P.real {x} * g x := by
  rw [integral_fintype Integrable.of_finite]
  exact sum_congr rfl fun _ _ => smul_eq_mul _ _

theorem unit : ∑ x, P.real {x} = 1 := by
  simpa only [integral_const,probReal_univ,one_smul,mul_one] using
    (integral P fun _ => 1).symm

end CutOverlaps.Dictionary.Predict

/-! A single global exponential estimate is enough.
The data that will later define a posterior do not
appear in the entropy penalty. -/

open MeasureTheory Finset Real
namespace CutOverlaps.Dictionary.Predict

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem relative (dom : covers P Q) (f : Ω → ℝ) (z : ℝ)
    (mgf : (∫ x, exp (f x) ∂Q) ≤ exp z) :
    (∫ x, f x ∂P) ≤ cost P Q + z := by
  have small : (∑ x, Q.real {x} * exp (f x-z)) ≤ 1 := by
    have h := (div_le_one (exp_pos z)).mpr mgf
    rw [integral,Finset.sum_div] at h
    simpa only [exp_sub,←mul_div_assoc] using h
  rw [cost,integral,integral]
  refine (sum_le_sum fun x _ => tilted measureReal_nonneg measureReal_nonneg
    (dom x) z (f x)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,←sum_mul,sum_sub_distrib,unit,one_mul]
  exact add_le_of_nonpos_right (sub_nonpos.mpr small)

theorem scaled (dom : covers P Q) {D : ℝ} (hd : 0 < D) (f : Ω → ℝ) (z : ℝ)
    (mgf : (∫ x, exp (f x / D) ∂Q) ≤ exp z) :
    (∫ x, f x ∂P) ≤ D * cost P Q + D*z := by
  have h := relative dom _ z mgf
  rw [integral_div] at h
  linarith only [(div_le_iff₀ hd).mp h]

omit [MeasurableSingletonClass Ω] [Fintype Ω] [IsProbabilityMeasure Q] in
theorem same : covers Q Q := fun _ h => h

theorem nonnegative (dom : covers P Q) : 0 ≤ cost P Q := by
  simpa using relative dom (fun _ => 0) 0 (by simp)

end CutOverlaps.Dictionary.Predict
