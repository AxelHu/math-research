import TwoStrips.Gram
import TwoStrips.Mahler
import Mathlib.RingTheory.Polynomial.Content

/-!
# Shifted polynomial rows and their monic residuals

Every residual obtained by adding a combination of previous rows has
coefficient polynomial F times a monic polynomial. This identifies all
quantities in the determinant estimate with actual recurrence data.
-/

open Polynomial Matrix
open scoped Polynomial Matrix

namespace TwoStrips
noncomputable section

variable {r k : ℕ} {p : ℤ[X]}

/-- Extend the coefficients to the complex numbers for Mahler measure. -/
def complexPoly (p : ℤ[X]) : ℂ[X] := p.map (Int.castRingHom ℂ)

/-- The real matrix of shifted coefficient rows. -/
def realShifts (r k : ℕ) (p : ℤ[X]) : Matrix (Fin k) (Fin r ⊕ Fin k) ℝ :=
  (shifts r k p.coeff).map (Int.castRingHom ℝ)

theorem primitive_coeffs (hp : p.IsPrimitive) (hr : p.natDegree ≤ r) :
    PrimitiveCoeffs r p.coeff := by
  intro l hl
  by_contra! h
  have hdiv : C (l : ℤ) ∣ p := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    by_cases hi : i ≤ r
    · exact h i hi
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr (lt_of_not_ge hi))]
      exact dvd_zero _
  have hprime : Prime (l : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  exact hprime.not_unit (isPrimitive_iff_isUnit_of_C_dvd.mp hp l hdiv)

/-- A shifted row is the coefficient vector of p times a pure power. -/
theorem shift_coeff (hr : p.natDegree ≤ r) (i : Fin k) (a : Fin r ⊕ Fin k) :
    (complexPoly p * X^i.val).coeff (finSumFinEquiv a).val =
      (rowSpace (realShifts r k p) i a : ℂ) := by
  let n := (finSumFinEquiv a).val
  rw [coeff_mul_X_pow']
  change (if i.val ≤ n then (complexPoly p).coeff (n-i.val) else 0) =
    (((if i.val ≤ n ∧ n ≤ i.val+r then p.coeff (n-i.val) else 0 : ℤ) : ℝ) : ℂ)
  rw [Complex.ofReal_intCast]
  by_cases h : i.val ≤ n
  · by_cases hu : n ≤ i.val+r
    · simp [h, hu, complexPoly, coeff_map]
    · have hz : p.coeff (n-i.val) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [h, hu, complexPoly, coeff_map, hz]
  · simp [h]

/-- Earlier shifted rows give multiples whose multiplier has no coefficient
in degree i or above. The assertion includes the empty initial segment. -/
theorem prior_shift_span (hr : p.natDegree ≤ r) (i : Fin k)
    {w : EuclideanSpace ℝ (Fin r ⊕ Fin k)}
    (hw : w ∈ Submodule.span ℝ (rowSpace (realShifts r k p) '' Set.Iio i)) :
    ∃ q : ℂ[X], (∀ n ≥ i.val, q.coeff n = 0) ∧
      ∀ a : Fin r ⊕ Fin k, (complexPoly p * q).coeff (finSumFinEquiv a).val = (w a : ℂ) := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    refine ⟨X^j.val, ?_, shift_coeff hr j⟩
    intro n hn
    rw [coeff_X_pow, if_neg]
    exact ne_of_gt (lt_of_lt_of_le (show j.val < i.val from hj) hn)
  | zero =>
    refine ⟨0, by simp, ?_⟩
    intro a
    simp
  | add x y _ _ hx hy =>
    obtain ⟨q, hq, hqx⟩ := hx
    obtain ⟨s, hs, hsy⟩ := hy
    refine ⟨q+s, ?_, ?_⟩
    · intro n hn
      rw [coeff_add, hq n hn, hs n hn, zero_add]
    · intro a
      rw [mul_add, coeff_add, hqx, hsy, PiLp.add_apply, Complex.ofReal_add]
  | smul c x _ hx =>
    obtain ⟨q, hq, hqx⟩ := hx
    refine ⟨q * C (c : ℂ), ?_, ?_⟩
    · intro n hn
      rw [coeff_mul_C, hq n hn, zero_mul]
    · intro a
      rw [← mul_assoc, coeff_mul_C, hqx, PiLp.smul_apply, smul_eq_mul,
        Complex.ofReal_mul, mul_comm]

theorem shift_residual_lower (hr : p.natDegree ≤ r) (i : Fin k)
    (w : EuclideanSpace ℝ (Fin r ⊕ Fin k))
    (hw : w ∈ Submodule.span ℝ (rowSpace (realShifts r k p) '' Set.Iio i)) :
    (complexPoly p).mahlerMeasure^2 ≤ ‖rowSpace (realShifts r k p) i + w‖^2 := by
  obtain ⟨q, hq, hcoef⟩ := prior_shift_span hr i hw
  let u : ℂ[X] := X^i.val + q
  have hu : u.natDegree ≤ i.val := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    simp [u, coeff_add, coeff_X_pow, hn.ne', hq n hn.le]
  have hmonic : u.Monic := by
    apply monic_of_natDegree_le_of_coeff_eq_one _ hu
    simp [u, coeff_add, hq]
  have hprod : (complexPoly p * u).natDegree < r+k := by
    have hp : (complexPoly p).natDegree ≤ r := natDegree_map_le.trans hr
    exact lt_of_le_of_lt natDegree_mul_le (by omega)
  refine (monic_multiple_lower (complexPoly p) u hmonic hprod).trans_eq ?_
  let f : ℕ → ℝ := fun a => ‖(complexPoly p * u).coeff a‖^2
  rw [EuclideanSpace.real_norm_sq_eq]
  change ∑ n ∈ Finset.range (r+k), f n = _
  rw [← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp finSumFinEquiv
    (fun n : Fin (r+k) => f n.val)]
  apply Finset.sum_congr rfl
  intro a _
  dsimp only [f, u]
  rw [mul_add, coeff_add, shift_coeff hr, hcoef, ← Complex.ofReal_add,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, PiLp.add_apply]

/-- The full Mahler volume lower bound for the shifted coefficient system. -/
theorem shifts_volume (hr : p.natDegree ≤ r) :
    ((complexPoly p).mahlerMeasure^2)^k ≤
      (realShifts r k p * (realShifts r k p)ᵀ).det :=
  gram_lower_of_span _ _ (shift_residual_lower hr)

end
end TwoStrips
