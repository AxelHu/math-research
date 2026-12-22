import EntropySecondOrder.Rigidity

/-!
# An exact identity for the quadratic correction

At fixed total entropy the relevant breakpoint is the lesser of
the nominal breakpoint and the exponential of the total entropy.
-/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology

namespace EntropySecondOrder
open EntropyIncrements EntropyIncrements.Gauss

def corrected (T h : ℝ) := exp (2*h) + (max (T-exp h) 0)^2/(T-1)

theorem to_correction {c S x : ℝ} (hc : 1 < c) (hS : 1 < S) (hx : exp x ≤ S) :
    corrected (min S c) x = min S c +
      min S c / (min S c - 1) * splice c (exp x) := by
  let t := min S c
  have ht : 1 < t := lt_min hS hc
  have h₁ : 0 < t := zero_lt_one.trans ht
  have h₂ := sub_pos.mpr ht
  have he : splice c (exp x) = splice t (exp x) := by
    rcases le_total S c with h|h
    · simp only [t,min_eq_left h,splice_low hx,splice_low (hx.trans h)]
    rw [show t = c from min_eq_right h]
  change corrected t x = t + t / (t-1) * splice c (exp x)
  rw [he, corrected, two_mul, exp_add]
  rcases le_total (exp x) t with h|h
  · rw [splice_low h,max_eq_left (sub_nonneg.mpr h)]
    field_simp
    ring
  rw [splice_high h₁ h,max_eq_right (sub_nonpos.mpr h)]
  field_simp
  ring

variable {J : Type*} [Fintype J] {w L : J → ℝ} {H c : ℝ}

theorem adaptive_gap (hc : 1 < c) (hh : 0 < H) (hL : ∀ j, L j ≤ H) :
    let T := min (exp H) c
    (∑ j, w j * corrected T (L j)) - (exp (2*H) + T*((∑ j, w j)-1)) =
      T/(T-1) * (sumPower w L c - splice c (exp H)) := by
  intro T
  have h₀ := one_lt_exp_iff.mpr hh
  have he (j) := to_correction hc h₀ (exp_le_exp.mpr (hL j))
  have h₁ : exp (2*H) = T + T/(T-1)*splice c (exp H) := by
    have h := to_correction hc h₀ le_rfl
    rw [corrected,max_eq_right (sub_nonpos.mpr (min_le_left _ _)),zero_pow (by norm_num : 2 ≠ 0),
      zero_div,add_zero] at h
    exact h
  have hp : (∑ j, w j * corrected T (L j)) =
      (∑ j, w j)*T + T/(T-1)*sumPower w L c := by
    rw [sumPower, sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [show corrected T (L j) = T + T/(T-1)*splice c (exp (L j)) from he j]
    ring
  rw [hp,h₁]
  ring

theorem adaptive_bound (hc : 1 < c) (hh : 0 < H) (hL : ∀ j, L j ≤ H)
    (hb : sumPower w L c ≤ splice c (exp H)) :
    let T := min (exp H) c
    (∑ j, w j * corrected T (L j)) ≤ exp (2*H) + T*((∑ j, w j)-1) := by
  have ht := lt_min (one_lt_exp_iff.mpr hh) hc
  intro T
  rw [← sub_nonpos,adaptive_gap hc hh hL]
  exact mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (zero_lt_one.trans ht).le (sub_pos.mpr ht).le) (sub_nonpos.mpr hb)

theorem adaptive_strict (hc : 1 < c) (hh : 0 < H) (hL : ∀ j, L j ≤ H)
    (hb : sumPower w L c < splice c (exp H)) :
    let T := min (exp H) c
    (∑ j, w j * corrected T (L j)) < exp (2*H) + T*((∑ j, w j)-1) := by
  have ht := lt_min (one_lt_exp_iff.mpr hh) hc
  intro T
  rw [← sub_neg,adaptive_gap hc hh hL]
  exact mul_neg_of_pos_of_neg (div_pos (zero_lt_one.trans ht) (sub_pos.mpr ht))
    (sub_neg.mpr hb)

end EntropySecondOrder
