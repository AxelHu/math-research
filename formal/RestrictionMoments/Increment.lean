import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# From the conditional first moment to a bound at every real exponent
-/

namespace RestrictionMoments

noncomputable section
open Finset

variable {T v x y d : ℝ}

theorem increment (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ T) (hv : 1 ≤ v) :
    y^v ≤ x^v + v * T^(v-1) * (y-x) := by
  rcases (hx.trans hxy).eq_or_lt with h | h
  · have he := le_antisymm (hxy.trans h.ge) hx
    rw [← h, he, sub_self, mul_zero, add_zero]
  have hx' := div_nonneg hx h.le
  have hu := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ x / y - 1 by linarith) hv
  rw [add_sub_cancel, Real.div_rpow hx h.le, le_div_iff₀
      (Real.rpow_pos_of_pos h v)] at hu
  have hh := Real.rpow_le_rpow h.le hy (sub_nonneg.mpr hv)
  have hv' : 0 ≤ v := by linarith
  calc
    y^v = (1 + v*(x/y-1)) * y^v + v*y^(v-1)*(y-x) := by
      rw [Real.rpow_sub_one h.ne']
      field_simp
      ring
    _ ≤ _ := add_le_add hu
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hv') (sub_nonneg.mpr hxy))

theorem mean_rpow {I : Type*} [Fintype I] (y : I → ℝ) (hx : 0 ≤ x)
    (hd : 0 ≤ d) (hxy : ∀ i, x ≤ y i) (hy : ∀ i, y i ≤ T)
    (hs : (∑ i, y i) ≤ (Fintype.card I : ℝ)*(x+d)) (hv : 0 < v) :
    (∑ i, y i ^ v) ≤ (Fintype.card I : ℝ) *
      (x^v + if v ≤ 1 then d^v else v*T^(v-1)*d) := by
  by_cases hI : Nonempty I
  · letI := hI
    let n := (Fintype.card I : ℝ)
    have hn : 0 < n := by
      unfold n
      exact_mod_cast Fintype.card_pos
    by_cases h : v ≤ 1
    · rw [if_pos h]
      have hwt : (∑ _ : I, n⁻¹) = (1 : ℝ) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        exact mul_inv_cancel₀ hn.ne'
      have hj := (Real.concaveOn_rpow hv.le h).le_map_sum
        (fun i _ => inv_nonneg.mpr hn.le) hwt
        (show ∀ i ∈ (univ : Finset I), y i ∈ Set.Ici (0 : ℝ) from
          fun i _ => hx.trans (hxy i))
      simp only [smul_eq_mul, ← mul_sum] at hj
      apply (inv_mul_le_iff₀ hn).mp
      exact hj.trans ((Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hn.le)
        (sum_nonneg fun i _ => hx.trans (hxy i))) ((inv_mul_le_iff₀ hn).mpr hs) hv.le).trans
        (Real.rpow_add_le_add_rpow hx hd hv.le h))
    · rw [if_neg h]
      refine (sum_le_sum (fun i _ => increment hx (hxy i) (hy i) (le_of_not_ge h))).trans ?_
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, sum_sub_distrib,
        sum_const, card_univ, nsmul_eq_mul]
      have hT : 0 ≤ T := by
        obtain ⟨i⟩ := hI
        exact hx.trans ((hxy i).trans (hy i))
      have he : (∑ i, y i) - n*x ≤ n*d := by unfold n; linarith
      have hm := mul_le_mul_of_nonneg_left he (show 0 ≤ v*T^(v-1) by positivity)
      unfold n at *
      linarith
  · letI : IsEmpty I := not_nonempty_iff.mp hI
    simp

end
end RestrictionMoments
