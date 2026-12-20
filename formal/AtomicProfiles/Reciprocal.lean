import AtomicProfiles.Remainder
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.Basic

/-! An auxiliary polynomial for the unit-modulus level set. -/

noncomputable section
namespace AtomicProfiles
open Polynomial

def level (R : ℂ[X]) : ℂ[X] :=
  R * R.reverse.map (starRingEnd ℂ) - X^R.natDegree

lemma reverse_degree {R : ℂ[X]} (h₀ : R.coeff 0 ≠ 0) :
    (R.reverse.map (starRingEnd ℂ)).natDegree = R.natDegree := by
  rw [natDegree_map_eq_of_injective (starRingEnd ℂ).injective]
  refine le_antisymm (reverse_natDegree_le R) (le_natDegree_of_ne_zero ?_)
  rwa [coeff_reverse, revAt_le le_rfl, Nat.sub_self]

lemma level_degree {R : ℂ[X]} (h₀ : R.coeff 0 ≠ 0) (hd : 0 < R.natDegree) :
    (level R).natDegree = 2 * R.natDegree := by
  have hr := reverse_degree h₀
  have hr₀ := ne_zero_of_natDegree_gt (hd.trans_eq hr.symm)
  have hm := natDegree_mul (ne_zero_of_natDegree_gt hd) hr₀
  rw [hr] at hm
  rw [level, natDegree_sub_eq_left_of_natDegree_lt, hm, two_mul]
  rw [hm, natDegree_X_pow]
  omega

lemma reciprocal_eval (R : ℂ[X]) {z : ℂ} (hz : ‖z‖ = 1) :
    (R.reverse.map (starRingEnd ℂ)).eval z =
      (starRingEnd ℂ) (R.eval z) * z^R.natDegree := by
  have hz' : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  letI := invertibleOfNonzero (inv_ne_zero hz')
  have h := eval₂_reverse_mul_pow (starRingEnd ℂ) (z⁻¹) R
  rw [invOf_eq_inv, inv_inv, ← eval_map, inv_pow, Complex.inv_eq_conj hz,
    eval₂_at_apply] at h
  rwa [← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ hz')] at h

theorem level_root {R : ℂ[X]} {z : ℂ} (hz : ‖z‖ = 1) (hr : ‖R.eval z‖ = 1) :
    (level R).eval z = 0 := by
  rw [level, eval_sub, eval_mul, reciprocal_eval R hz, ← mul_assoc,
    ← Complex.inv_eq_conj hr, mul_inv_cancel₀, one_mul, eval_pow, eval_X, sub_self]
  exact norm_ne_zero_iff.mp (by rw [hr]; exact one_ne_zero)

end AtomicProfiles
